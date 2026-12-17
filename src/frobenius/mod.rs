//! One transpose of the packed operand programs feeds all seven Frobenius rounds.
//! Retain the local profiles across the challenge draws so `finish` produces the
//! combined coefficients without another traversal of witness values.

pub(crate) mod algebra;
pub(crate) mod evaluate;
mod factored;
mod profile;

use crate::eq::{eq_range, eq_table, eq_table_scaled};
use crate::field::{F128, UnredAcc, apply_byte_table, build_byte_table, fill_byte_table};
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::WitnessView;
use crate::r1cs::circuit::CircuitLayout;
use algebra::{
    FrobTables, encode_omega, subset_sum_6b_pairs, switch_basis, tower_poly_mul, tower_poly_mul_adj,
};
use factored::prepare_factored_slice;
use profile::LaneContext;
use rayon::prelude::*;

#[derive(Clone, Debug)]
pub struct PublicFunctional {
    pub lane_weights: [F128; 64],
    pub pkt_point: Vec<F128>,
    pub port_point: Vec<F128>,
    pub beta: F128,
    pub gamma: F128,
    pub delta: F128,
}

/// Sparse contributions to a shared lane profile, indexed by packed word.
#[derive(Default)]
struct ChannelAccum {
    entries: Vec<(usize, F128)>,
}

impl ChannelAccum {
    #[inline]
    pub fn add(&mut self, m: usize, val: F128) {
        if val != F128::ZERO {
            self.entries.push((m, val));
        }
    }

    pub fn into_coalesced(mut self) -> Vec<(usize, F128)> {
        self.entries.sort_unstable_by_key(|&(m, _)| m);
        // dedup_by keeps the second argument. Wait until the whole run
        // is combined before discarding a weight that cancels to zero.
        self.entries.dedup_by(|next, kept| {
            if next.0 != kept.0 {
                return false;
            }
            kept.1 = kept.1.xor(next.1);
            true
        });
        self.entries.retain(|&(_, weight)| weight != F128::ZERO);
        self.entries
    }
}

thread_local! {
    static TLS_BYTE_TBL: std::cell::RefCell<Box<[[F128; 256]; 16]>> =
        std::cell::RefCell::new(Box::new([[F128::ZERO; 256]; 16]));
}

const NUM_SHARED_CHANNELS: usize = 42;

// Each width enumerates source groups first, then destination groups.
// There are 2 × 1 whole-word shapes, 4 × 2 half words and 8 × 4 quarters.
fn channel_profile(circuit: &CircuitLayout, weights: &[F128; 64], channel: usize) -> [F128; 128] {
    let [src, dst, len] = match channel {
        0..=1 => [64 * channel, 0, 64],
        2..=9 => [32 * ((channel - 2) / 2), 32 * ((channel - 2) % 2), 32],
        10..=41 => [16 * ((channel - 10) / 4), 16 * ((channel - 10) % 4), 16],
        _ => circuit.extra_copy_shapes[channel - NUM_SHARED_CHANNELS].map(usize::from),
    };
    let mut profile = [F128::ZERO; 128];
    profile[src..src + len].copy_from_slice(&weights[dst..dst + len]);
    profile
}

type Tile = (usize, [F128; 128]);
const EMPTY_TILE: Tile = (0, [F128::ZERO; 128]);

struct CopyDecomposition {
    pub channels: Vec<ChannelAccum>,
    pub d_pin0: F128,
    pub sparse_tiles: Vec<PhaseBuffer<Tile>>,
}

fn decompose_copy_ports(
    circuit: &CircuitLayout,
    func: &PublicFunctional,
    ctx: &LaneContext,
) -> CopyDecomposition {
    let weights = eq_table_scaled(&func.port_point, func.delta);
    let mut channels = Vec::new();
    channels.resize_with(
        NUM_SHARED_CHANNELS + circuit.extra_copy_shapes.len(),
        ChannelAccum::default,
    );
    for ch in &mut channels[..2] {
        ch.entries.reserve_exact(circuit.whole_ports * 2 + 1024);
    }
    // The zero index denotes an unseen word. Tile zero holds the public unit.
    const BLOCK: usize = 256;
    let mut index = PhaseBuffer::filled(circuit.num_words() / 2, 0u32);
    let mut sparse_tiles = vec![PhaseBuffer::filled(BLOCK, EMPTY_TILE)];
    let mut used = 1;
    let mut add_bit = |m: usize, src: usize, value| {
        if index[m] == 0 {
            if used % BLOCK == 0 {
                sparse_tiles.push(PhaseBuffer::filled(BLOCK, EMPTY_TILE));
            }
            index[m] = used as u32;
            sparse_tiles[used / BLOCK][used % BLOCK].0 = m;
            used += 1;
        }
        let i = index[m] as usize;
        let bit = &mut sparse_tiles[i / BLOCK][i % BLOCK].1[src];
        *bit = bit.xor(value);
    };
    let mut unit = UnredAcc::default();
    for (port, weight) in circuit.ports.iter().zip(weights) {
        if port.const_mask != 0 {
            unit.mac(weight, ctx.lane_sum(port.const_mask));
        }
        for &word in port.words {
            let w = word as usize;
            channels[w % 2].add(w / 2, weight);
        }
        for run in port.runs.iter() {
            let w = run.word as usize;
            let m = w / 2;
            if let Some(id) = run.shared_shape {
                channels[NUM_SHARED_CHANNELS + usize::from(id.get()) - 1].add(m, weight);
                continue;
            }
            let mut src = 64 * (w % 2) + run.src_bit as usize;
            let mut dst = run.dst_lane as usize;
            let end = dst + run.len as usize;
            while dst < end {
                // Use the widest aligned channel. A 48-bit run can use 32 and 16.
                let len = if end - dst == 64 {
                    channels[w % 2].add(m, weight);
                    64
                } else if end - dst >= 32 && (src | dst) % 32 == 0 {
                    channels[2 + 2 * (src / 32) + dst / 32].add(m, weight);
                    32
                } else if end - dst >= 16 && (src | dst) % 16 == 0 {
                    channels[10 + 4 * (src / 16) + dst / 16].add(m, weight);
                    16
                } else {
                    add_bit(m, src, weight.mul(func.lane_weights[dst]));
                    1
                };
                src += len;
                dst += len;
            }
        }
    }
    sparse_tiles
        .last_mut()
        .unwrap()
        .truncate((used - 1) % BLOCK + 1);
    CopyDecomposition {
        channels,
        d_pin0: unit.reduce(),
        sparse_tiles,
    }
}

struct FactoredGroupPrep {
    base_m: usize,
    stride_m: usize,
    alpha: Vec<F128>,
    active_p_hloc: PhaseBuffer<Tile>,
}

struct SharedChannelPrep {
    active_weights: Vec<(usize, F128)>,
    h_lane: [F128; 128],
}

/// Work retained by the prover between computing `U_k` (`prepare_frobenius`) and learning
/// the seven switching challenges. The retained profiles contain no witness values.
pub struct PreparedFrobenius {
    n128: usize,
    factored_groups: Vec<FactoredGroupPrep>,
    channels: Vec<SharedChannelPrep>,
    h_tiles: Vec<PhaseBuffer<Tile>>,
}

fn xor_columns(mut a: [F128; 128], b: [F128; 128]) -> [F128; 128] {
    for (x, y) in a.iter_mut().zip(b) {
        *x = x.xor(y);
    }
    a
}

/// Phase 1 of post-zerocheck Frobenius switching: computes the 128 Frobenius trace coordinates `U_k`
/// (`\sum_k \phi^k(U_k) = v`) and retains `PreparedFrobenius` before `rho` is sampled.
pub(crate) fn prepare_frobenius(
    circuit: &CircuitLayout,
    witness: WitnessView<'_>,
    func: &PublicFunctional,
) -> ([F128; 128], PreparedFrobenius) {
    let lane_ctx = LaneContext::new(func);
    let copy = decompose_copy_ports(circuit, func, &lane_ctx);
    let ft = FrobTables::global();
    let n128 = circuit.num_words() / 2;
    assert_eq!(func.pkt_point.len(), circuit.packet_log as usize);
    assert_eq!(func.port_point.len(), circuit.port_log as usize);
    let CopyDecomposition {
        channels: mut ch_accums,
        mut d_pin0,
        mut sparse_tiles,
    } = copy;

    let mut h_global = [F128::ZERO; 128];
    let mut factored_groups = Vec::new();
    let mut h_tiles = Vec::new();

    // Each group can transpose and consume its local operands independently.
    // The indexed collection preserves circuit order for the shared channels.
    const FACTORED_MIN: usize = 6;
    let groups: Vec<_> = circuit
        .groups
        .par_iter()
        .map(|g| {
            let chip = &circuit.defs[g.chip_idx];
            let base_m = g.word_base / 2;
            let stride_m = chip.word_stride() / 2;
            let m_invs = g.invocations;

            let cp_log = chip.packet_log as usize;
            let x_loc = eq_table(&func.pkt_point[..cp_log]);
            let high_base = g.packet_base >> cp_log;
            let alpha = eq_range(&func.pkt_point[cp_log..], high_base, m_invs);

            let (prof, frame) = lane_ctx.transpose(chip, &x_loc);
            let pair = |f: usize, p: usize| witness.values[base_m + f * stride_m + p];
            if m_invs >= FACTORED_MIN {
                let mut tiles = frame.into_active_words();
                let part = prepare_factored_slice(ft, pair, &alpha, &mut tiles);
                return (prof, alpha, part, tiles);
            }

            // Short groups retain one scaled tile per invocation.
            let active_words = frame.active_words();
            let mut tiles = PhaseBuffer::filled(active_words.len() * m_invs, EMPTY_TILE);
            let mut acc = [UnredAcc::default(); 128];
            for (i, &(p, ref lanes)) in active_words.iter().enumerate() {
                for (f, &a) in alpha.iter().enumerate() {
                    let tile = &mut tiles[i * m_invs + f];
                    let scaled = lanes.map(|v| if v == F128::ZERO { v } else { a.mul(v) });
                    *tile = (base_m + f * stride_m + p, ft.dual_bit_columns(&scaled));
                    let w = pair(f, p);
                    if w != F128::ZERO {
                        for (sum, &v) in acc.iter_mut().zip(&tile.1) {
                            sum.mac(w, v);
                        }
                    }
                }
            }
            (prof, alpha, acc.map(|a| a.reduce()), tiles)
        })
        .collect();
    for (g, (prof, alpha, part, tiles)) in circuit.groups.iter().zip(groups) {
        let chip = &circuit.defs[g.chip_idx];
        let m_invs = g.invocations;
        if prof.d_pin0 != F128::ZERO {
            let sum_a = alpha.iter().fold(F128::ZERO, |a, &x| a.xor(x));
            d_pin0 = d_pin0.xor(sum_a.mul(prof.d_pin0));
        }

        for (f, &af) in alpha.iter().enumerate() {
            let offset = g.word_base + f * chip.word_stride();
            for &(word, scale) in &prof.whole64_words {
                let w = offset + word;
                ch_accums[w & 1].add(w >> 1, af.mul(scale));
            }
            for &(word, scale) in &prof.lo32_words {
                let w = offset + word;
                ch_accums[2 + 4 * (w & 1)].add(w >> 1, af.mul(scale));
            }
        }
        if tiles.is_empty() {
            continue;
        }
        h_global = xor_columns(h_global, part);
        if m_invs >= FACTORED_MIN {
            factored_groups.push(FactoredGroupPrep {
                base_m: g.word_base / 2,
                stride_m: chip.word_stride() / 2,
                alpha,
                active_p_hloc: tiles,
            });
        } else {
            h_tiles.push(tiles);
        }
    }

    sparse_tiles[0][0].1[0] = d_pin0;

    let prepared: Vec<_> = ch_accums
        .into_par_iter()
        .enumerate()
        .filter_map(|(index, channel)| {
            let active_weights = channel.into_coalesced();
            if active_weights.is_empty() {
                return None;
            }
            let profile = channel_profile(circuit, &func.lane_weights, index);
            let h_lane = ft.dual_bit_columns(&profile);
            let sums = active_weights
                .par_chunks(4096)
                .map(|chunk| {
                    subset_sum_6b_pairs(chunk.iter().map(|&(m, wt)| (wt, witness.pair(m))))
                })
                .reduce_with(xor_columns)
                .expect("nonempty channel");
            Some((
                tower_poly_mul(&sums, &h_lane),
                SharedChannelPrep {
                    active_weights,
                    h_lane,
                },
            ))
        })
        .collect();
    let channels = prepared
        .into_iter()
        .map(|(prod, channel)| {
            h_global = xor_columns(h_global, prod);
            channel
        })
        .collect();

    // Convert each copy tile in place, then move it into the retained part.
    let transpose = |tiles: &mut [(usize, [F128; 128])]| {
        let mut acc = [UnredAcc::default(); 128];
        for (m, tile) in tiles {
            *tile = ft.dual_bit_columns(tile);
            let word = witness.pair(*m);
            if word != F128::ZERO {
                for (sum, &h) in acc.iter_mut().zip(tile.iter()) {
                    sum.mac(word, h);
                }
            }
        }
        acc.map(|a| a.reduce())
    };
    let sparse = sparse_tiles
        .par_iter_mut()
        .map(|block| transpose(block))
        .reduce_with(xor_columns);
    if let Some(sums) = sparse {
        h_global = xor_columns(h_global, sums);
    }
    h_tiles.extend(sparse_tiles);
    (
        trace_coordinates(&h_global),
        PreparedFrobenius {
            n128,
            factored_groups,
            channels,
            h_tiles,
        },
    )
}

fn trace_coordinates(h_global: &[F128; 128]) -> [F128; 128] {
    let ft = FrobTables::global();
    let mut u_k = [F128::ZERO; 128];
    for k in 0..128 {
        let mut acc = UnredAcc::default();
        for b in 0..128 {
            acc.mac(ft.frob_inv_e[k][b], h_global[b]);
        }
        u_k[k] = acc.reduce();
    }

    u_k
}

impl FactoredGroupPrep {
    /// A local word shares one switch table across all invocations.
    fn column(
        &self,
        h: &[F128; 128],
        omega: &algebra::EncodedOmega,
        mut emit: impl FnMut(usize, F128),
    ) {
        let basis = tower_poly_mul_adj(h, omega);
        TLS_BYTE_TBL.with(|cell| {
            let mut table = cell.borrow_mut();
            fill_byte_table(&basis, &mut table);
            for (f, &a) in self.alpha.iter().enumerate() {
                emit(f, apply_byte_table(&table, a));
            }
        });
    }

    fn add_to(self, output: &mut [F128], omega: &algebra::EncodedOmega) {
        let n = self.alpha.len();
        let stride = self.stride_m;
        let tiles = &self.active_p_hloc;
        let dst = &mut output[self.base_m..];
        // Direct accumulation needs no workspace. It also handles layouts
        // in which a local word extends past the invocation's stride.
        let width = tiles.iter().map(|(p, _)| p + 1).max().unwrap_or(0);
        if rayon::current_num_threads() == 1 || tiles.len() < 8 || width > stride {
            for (p, h) in tiles.iter() {
                self.column(h, omega, |f, value| {
                    let slot = &mut dst[f * stride + p];
                    *slot = slot.xor(value);
                });
            }
            return;
        }

        let mut columns = PhaseBuffer::zeroed_field(tiles.len() * n);
        columns
            .par_chunks_exact_mut(n)
            .zip(tiles.par_iter())
            .for_each(|(column, (_, h))| {
                self.column(h, omega, |f, value| column[f] = value);
            });

        // Only the used words of the last invocation need to fit.
        dst[..(n - 1) * stride + width]
            .par_chunks_mut(stride)
            .with_min_len(64)
            .enumerate()
            .for_each(|(f, frame)| {
                for (col, &(p, _)) in tiles.iter().enumerate() {
                    frame[p] = frame[p].xor(columns[col * n + f]);
                }
            });
    }
}

impl PreparedFrobenius {
    /// Phase 2 of post-zerocheck Frobenius switching: once the 7 Frobenius challenges `rho` are
    /// sampled, produce the switched per-word functional `q[0..N_128]` (`q_m = \sum_j \tau_j L_\rho(D_{m,j})`).
    pub(crate) fn finish(mut self, rho: &[F128; 7]) -> PhaseBuffer<F128> {
        let ft = FrobTables::global();
        let omega = switch_basis(ft, rho);
        let enc_omega = encode_omega(&omega);

        let parallel = rayon::current_num_threads() > 1;
        let mut q_out = PhaseBuffer::zeroed_field(self.n128);

        // Reduce retained tiles first, while the output is still demand-zero.
        // Release them before allocating the factored groups' workspace.
        // Tiles from distinct profiles may contribute to the same word.
        let eval = |(m, tile): &Tile| {
            let mut sum = UnredAcc::default();
            for (&v, &w) in tile.iter().zip(&omega) {
                sum.mac(v, w);
            }
            (*m, sum.reduce())
        };
        let add = |(m, v): (usize, F128)| q_out[m] = q_out[m].xor(v);
        if parallel {
            let parts: Vec<_> = self
                .h_tiles
                .par_iter()
                .flat_map(|slab| slab.par_iter().map(eval))
                .collect();
            drop(self.h_tiles);
            parts.into_iter().for_each(add);
        } else {
            self.h_tiles
                .iter()
                .flat_map(|slab| slab.iter().map(eval))
                .for_each(add);
            drop(self.h_tiles);
        }

        // Repeated frame profiles. Allocate only the current group's
        // columns and release them before processing the next group.
        for group in self.factored_groups {
            group.add_to(&mut q_out, &enc_omega);
        }

        // Shared-profile channels own the weights until this last use.
        // Replace each weight with its coefficient, then add contributions
        // in order because different channels may target the same word.
        self.channels.par_iter_mut().for_each(|ch| {
            let table = build_byte_table(&tower_poly_mul_adj(&ch.h_lane, &enc_omega));
            ch.active_weights
                .par_iter_mut()
                .with_min_len(1024)
                .for_each(|(_, weight)| {
                    *weight = apply_byte_table(&table, *weight);
                });
        });
        for ch in self.channels {
            for (m, value) in ch.active_weights {
                q_out[m] = q_out[m].xor(value);
            }
        }

        q_out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coalescing_handles_cancellation_within_a_run() {
        let mut channel = ChannelAccum::default();
        for (word, bit) in [(5, 1), (3, 0), (5, 1), (3, 0), (5, 2), (2, 3)] {
            channel.add(word, F128::basis(bit));
        }
        assert_eq!(
            channel.into_coalesced(),
            [(2, F128::basis(3)), (5, F128::basis(2))]
        );
    }

    #[test]
    fn repeated_frames_use_only_live_words_of_the_last_stride() {
        let value = |i: usize| {
            F128::new(
                i as u64 + 1,
                (i as u64 + 3).wrapping_mul(0x517cc1b727220a95),
            )
        };
        let omega = encode_omega(&std::array::from_fn(value));
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .unwrap();
        // Eight local words, including a partial final stride and a layout
        // where adjacent invocations contribute to some of the same words.
        for stride in [16, 4] {
            let group = FactoredGroupPrep {
                base_m: 1,
                stride_m: stride,
                alpha: (0..129).map(value).collect(),
                active_p_hloc: (0..8)
                    .map(|p| (p, std::array::from_fn(|i| value(128 * p + i))))
                    .collect::<Vec<_>>()
                    .into(),
            };
            let mut expected = vec![F128::ONE; 1 + 128 * stride + 8];
            let mut actual = expected.clone();
            for (p, h) in group.active_p_hloc.iter() {
                let table = build_byte_table(&tower_poly_mul_adj(h, &omega));
                for (f, &a) in group.alpha.iter().enumerate() {
                    let slot = &mut expected[1 + f * stride + p];
                    *slot = slot.xor(apply_byte_table(&table, a));
                }
            }
            pool.install(|| group.add_to(&mut actual, &omega));
            assert_eq!(actual, expected);
        }
    }
}
