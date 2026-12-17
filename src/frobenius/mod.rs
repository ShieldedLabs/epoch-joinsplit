//! One transpose of the packed operand programs feeds all seven Frobenius rounds.
//! Retain the local profiles across the challenge draws so `finish` produces the
//! combined coefficients without another traversal of witness values.

pub(crate) mod algebra;
pub(crate) mod evaluate;
mod profile;

use crate::eq::{eq_range, eq_table, eq_table_scaled};
use crate::field::{F128, UnredAcc, apply_byte_table, build_byte_table, dot, fill_byte_table};
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::WitnessView;
use crate::r1cs::circuit::CircuitLayout;
use algebra::{
    FrobTables, bit_sums, encode_omega, switch_basis, tower_poly_mul, tower_poly_mul_adj,
};
use profile::LaneContext;
use rayon::prelude::*;
use std::collections::BTreeMap;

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

type Tile = (usize, [F128; 128]);
const EMPTY_TILE: Tile = (0, [F128::ZERO; 128]);

/// A run copies consecutive bits of a packed witness word to packet lanes.
/// Keep the actual mapping as the key, including for whole and half words.
type Shape = [usize; 3]; // source bit, destination lane, length

struct CopyProfiles {
    aligned: BTreeMap<Shape, ChannelAccum>,
    repeated: Vec<ChannelAccum>,
    direct: PhaseBuffer<Tile>,
}

fn copy_profiles(
    circuit: &CircuitLayout,
    func: &PublicFunctional,
    ctx: &LaneContext,
) -> CopyProfiles {
    let weights = eq_table_scaled(&func.port_point, func.delta);
    let mut aligned = BTreeMap::<Shape, ChannelAccum>::new();
    let mut repeated: Vec<_> = circuit
        .extra_copy_shapes
        .iter()
        .map(|_| ChannelAccum::default())
        .collect();
    let mut sparse = Vec::new();
    let mut unit = UnredAcc::default();
    for (port, weight) in circuit.ports.iter().zip(weights) {
        if port.const_mask != 0 {
            unit.mac(weight, ctx.lane_sum(port.const_mask));
        }
        for &word in port.words {
            let w = word as usize;
            aligned
                .entry([64 * (w % 2), 0, 64])
                .or_default()
                .add(w / 2, weight);
        }
        for run in port.runs.iter() {
            let w = run.word as usize;
            if let Some(id) = run.shared_shape {
                repeated[usize::from(id.get()) - 1].add(w / 2, weight);
                continue;
            }
            let src = 64 * (w % 2) + run.src_bit as usize;
            let dst = run.dst_lane as usize;
            let len = run.len as usize;
            let shape = [src, dst, len];
            if matches!(len, 16 | 32 | 64) && (src | dst) % len == 0 {
                aligned.entry(shape).or_default().add(w / 2, weight);
            } else {
                sparse.push((w / 2, shape, weight));
            }
        }
    }

    // Rare shapes share a tile by word instead of a table by shape. Sorting
    // lets us allocate exactly one tile per distinct word, plus the unit.
    sparse.sort_unstable_by_key(|&(m, ..)| m);
    let runs = || sparse.chunk_by(|a, b| a.0 == b.0);
    let mut direct = PhaseBuffer::filled(1 + runs().count(), EMPTY_TILE);
    direct[0].1[0] = unit.reduce();
    for ((m, tile), group) in direct[1..].iter_mut().zip(runs()) {
        *m = group[0].0;
        for &(_, [src, dst, len], weight) in group {
            for i in 0..len {
                tile[src + i] = tile[src + i].xor(weight.mul(func.lane_weights[dst + i]));
            }
        }
    }
    CopyProfiles {
        aligned,
        repeated,
        direct,
    }
}

struct RepeatedGroup {
    base_m: usize,
    stride_m: usize,
    alpha: Vec<F128>,
    tiles: PhaseBuffer<Tile>,
}

struct SharedProfile {
    active_weights: Vec<(usize, F128)>,
    h_lane: [F128; 128],
}

/// Work retained by the prover between computing `U_k` (`prepare_frobenius`) and learning
/// the seven switching challenges. The retained profiles contain no witness values.
pub struct PreparedFrobenius {
    n128: usize,
    repeated_groups: Vec<RepeatedGroup>,
    channels: Vec<SharedProfile>,
    direct_tiles: Vec<PhaseBuffer<Tile>>,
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
    assert_eq!(func.pkt_point.len(), circuit.packet_log as usize);
    assert_eq!(func.port_point.len(), circuit.port_log as usize);
    let lane_ctx = LaneContext::new(func);
    let ft = FrobTables::global();
    let CopyProfiles {
        mut aligned,
        repeated,
        mut direct,
    } = copy_profiles(circuit, func, &lane_ctx);
    let mut h_global = [F128::ZERO; 128];
    let mut repeated_groups = Vec::new();
    let mut direct_tiles = Vec::new();

    // Each group consumes its local operands independently. Keep the
    // indexed collection in circuit order when merging shared profiles.
    let groups: Vec<_> = circuit
        .groups
        .par_iter()
        .map(|g| {
            let chip = &circuit.defs[g.chip_idx];
            let cp = chip.packet_log as usize;
            let local = eq_table(&func.pkt_point[..cp]);
            let alpha = eq_range(&func.pkt_point[cp..], g.packet_base >> cp, g.invocations);
            let (prof, frame) = lane_ctx.transpose(chip, &local);
            let mut group = RepeatedGroup {
                base_m: g.word_base / 2,
                stride_m: chip.word_stride() / 2,
                alpha,
                tiles: frame.into_active_words(),
            };
            // Short groups cost less as explicit tiles than as a polynomial
            // product and a switch table for each distinct local word.
            let contribution = (g.invocations >= 6).then(|| group.prepare(witness));
            (prof, group, contribution)
        })
        .collect();
    for (g, (prof, group, contribution)) in circuit.groups.iter().zip(groups) {
        let stride = circuit.defs[g.chip_idx].word_stride();
        let scale = group.alpha.iter().copied().fold(F128::ZERO, F128::xor);
        direct[0].1[0] = direct[0].1[0].xor(scale.mul(prof.d_pin0));
        for (words, len) in [(prof.whole64_words, 64), (prof.lo32_words, 32)] {
            for (word, scale) in words {
                for (f, &a) in group.alpha.iter().enumerate() {
                    let w = g.word_base + f * stride + word;
                    aligned
                        .entry([64 * (w % 2), 0, len])
                        .or_default()
                        .add(w / 2, a.mul(scale));
                }
            }
        }
        if group.tiles.is_empty() || group.alpha.is_empty() {
            continue;
        }
        if let Some(part) = contribution {
            h_global = xor_columns(h_global, part);
            repeated_groups.push(group);
        } else {
            direct_tiles.push(group.expand());
        }
    }

    let shapes = circuit
        .extra_copy_shapes
        .iter()
        .map(|shape| shape.map(usize::from));
    let profiles: Vec<_> = aligned.into_iter().chain(shapes.zip(repeated)).collect();
    let prepared: Vec<_> = profiles
        .into_par_iter()
        .filter_map(|([src, dst, len], channel)| {
            let active_weights = channel.into_coalesced();
            if active_weights.is_empty() {
                return None;
            }
            let mut profile = [F128::ZERO; 128];
            profile[src..src + len].copy_from_slice(&func.lane_weights[dst..dst + len]);
            let h_lane = ft.dual_bit_columns(&profile);
            let sums = active_weights
                .par_chunks(4096)
                .map(|chunk| bit_sums(chunk.iter().map(|&(m, wt)| (wt, [witness.pair(m)])))[0])
                .reduce_with(xor_columns)
                .expect("nonempty channel");
            Some((
                tower_poly_mul(&sums, &h_lane),
                SharedProfile {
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

    // Sparse copies and short groups are both explicit word profiles.
    direct_tiles.push(direct);
    let transpose = |tiles: &mut [Tile]| {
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
    let sums = direct_tiles
        .par_iter_mut()
        .flat_map(|tiles| tiles.par_chunks_mut(128).map(transpose))
        .reduce_with(xor_columns)
        .expect("at least the public unit");
    h_global = xor_columns(h_global, sums);
    let trace = std::array::from_fn(|k| dot(&ft.frob_inv_e[k], &h_global));
    (
        trace,
        PreparedFrobenius {
            n128: circuit.num_words() / 2,
            repeated_groups,
            channels,
            direct_tiles,
        },
    )
}

impl RepeatedGroup {
    fn expand(self) -> PhaseBuffer<Tile> {
        let n = self.alpha.len();
        let mut expanded = PhaseBuffer::filled(self.tiles.len() * n, EMPTY_TILE);
        for ((p, lanes), words) in self.tiles.iter().zip(expanded.chunks_exact_mut(n)) {
            for (f, &a) in self.alpha.iter().enumerate() {
                let scaled = lanes.map(|v| if v == F128::ZERO { v } else { a.mul(v) });
                words[f] = (self.base_m + f * self.stride_m + p, scaled);
            }
        }
        expanded
    }

    /// Combine four local words at a time under the same invocation scales.
    /// Retain only their dual basis columns for the switch after sampling rho.
    fn prepare(&mut self, witness: WitnessView<'_>) -> [F128; 128] {
        let ft = FrobTables::global();
        let mut part = [F128::ZERO; 128];
        for batch in self.tiles.chunks_mut(4) {
            let sums = bit_sums(self.alpha.iter().enumerate().map(|(f, &a)| {
                let base = self.base_m + f * self.stride_m;
                let words: [F128; 4] = std::array::from_fn(|i| {
                    batch
                        .get(i)
                        .map_or(F128::ZERO, |(p, _)| witness.values[base + p])
                });
                (a, words)
            }));
            for ((_, tile), sum) in batch.iter_mut().zip(&sums) {
                *tile = ft.dual_bit_columns(tile);
                part = xor_columns(part, tower_poly_mul(sum, tile));
            }
        }
        part
    }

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
        let tiles = &self.tiles;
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

        let mut q_out = PhaseBuffer::zeroed_field(self.n128);

        // Reduce retained tiles first, while the output is still demand-zero.
        // Release them before allocating the factored groups' workspace.
        // Tiles from distinct profiles may contribute to the same word.
        let parts: Vec<_> = self
            .direct_tiles
            .par_iter()
            .flat_map(|slab| slab.par_iter().map(|(m, tile)| (*m, dot(tile, &omega))))
            .collect();
        drop(self.direct_tiles);
        for (m, value) in parts {
            q_out[m] = q_out[m].xor(value);
        }

        // Repeated frame profiles. Allocate only the current group's
        // columns and release them before processing the next group.
        for group in self.repeated_groups {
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
            let group = RepeatedGroup {
                base_m: 1,
                stride_m: stride,
                alpha: (0..129).map(value).collect(),
                tiles: (0..8)
                    .map(|p| (p, std::array::from_fn(|i| value(128 * p + i))))
                    .collect::<Vec<_>>()
                    .into(),
            };
            let mut expected = vec![F128::ONE; 1 + 128 * stride + 8];
            let mut actual = expected.clone();
            for (p, h) in group.tiles.iter() {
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
