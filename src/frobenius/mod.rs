//! One transpose of the packed operand programs feeds all seven Frobenius rounds.
//! Retain the local profiles across the challenge draws so `finish` produces the
//! combined coefficients without another traversal of witness values.

pub(crate) mod algebra;
pub(crate) mod evaluate;
mod factored;
mod profile;

use crate::eq::{eq_range, eq_table, eq_table_scaled};
use crate::field::{F128, UnredAcc, apply_byte_table, fill_byte_table};
use crate::phase_buffer::PhaseBuffer;
use crate::r1cs::WitnessView;
use crate::r1cs::circuit::{CircuitLayout, Port};
use algebra::{
    FrobTables, encode_omega, slice_6bit, subset_sum_6b_pairs, switch_basis, tower_poly_mul,
    tower_poly_mul_adj,
};
use factored::prepare_factored_slice;
use profile::{LaneContext, with_tile_scratch};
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

/// Compact `(m, weight)` accumulator avoiding multi-MiB dense zero-page allocations on `4 MiB` domains.
#[derive(Default)]
struct ChannelAccum {
    entries: Vec<(u32, F128)>,
}

impl ChannelAccum {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn add(&mut self, m: usize, val: F128) {
        if val != F128::ZERO {
            self.entries.push((m as u32, val));
        }
    }

    pub fn into_coalesced(mut self) -> Vec<(usize, F128)> {
        if self.entries.is_empty() {
            return Vec::new();
        }
        self.entries.sort_unstable_by_key(|&(m, _)| m);
        let mut out: Vec<(usize, F128)> = Vec::with_capacity(self.entries.len());
        let mut cur_m = self.entries[0].0 as usize;
        let mut cur_v = F128::ZERO;
        for (m, v) in self.entries {
            let mu = m as usize;
            if mu == cur_m {
                cur_v = cur_v.xor(v);
            } else {
                if cur_v != F128::ZERO {
                    out.push((cur_m, cur_v));
                }
                cur_m = mu;
                cur_v = v;
            }
        }
        if cur_v != F128::ZERO {
            out.push((cur_m, cur_v));
        }
        out
    }
}

thread_local! {
    static TLS_BYTE_TBL: std::cell::RefCell<Box<[[F128; 256]; 16]>> =
        std::cell::RefCell::new(Box::new([[F128::ZERO; 256]; 16]));
}

const NUM_SHARED_CHANNELS: usize = 42;

/// Build the 128-bit lane profile for shared Copy channel `ch_idx` (`0..42`):
/// - `0`: bits `0..64`   <- `lw_a[0..64]` (`lo64`)
/// - `1`: bits `64..128` <- `lw_a[0..64]` (`hi64`)
/// - `2 + 2*q + d` (`q in 0..4`, `d in 0..2`): bits `32*q .. 32*(q+1)` <- `lw_a[32*d .. 32*(d+1)]`
/// - `10 + 4*q8 + d4` (`q8 in 0..8`, `d4 in 0..4`): bits `16*q8 .. 16*(q8+1)` <- `lw_a[16*d4 .. 16*(d4+1)]`
fn shared_channel_profile(lw_a: &[F128; 64], ch_idx: usize) -> [F128; 128] {
    let mut prof = [F128::ZERO; 128];
    match ch_idx {
        0 => prof[0..64].copy_from_slice(lw_a),
        1 => prof[64..128].copy_from_slice(lw_a),
        2..=9 => {
            let rem = ch_idx - 2;
            let q = rem >> 1;
            let d = rem & 1;
            prof[32 * q..32 * (q + 1)].copy_from_slice(&lw_a[32 * d..32 * (d + 1)]);
        }
        _ => {
            let rem = ch_idx - 10;
            let q8 = rem >> 2;
            let d4 = rem & 3;
            prof[16 * q8..16 * (q8 + 1)].copy_from_slice(&lw_a[16 * d4..16 * (d4 + 1)]);
        }
    }
    prof
}

fn channel_profile(circuit: &CircuitLayout, weights: &[F128; 64], channel: usize) -> [F128; 128] {
    if channel < NUM_SHARED_CHANNELS {
        return shared_channel_profile(weights, channel);
    }
    let [src, dst, len] = circuit.extra_copy_shapes[channel - NUM_SHARED_CHANNELS].map(usize::from);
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

fn decompose_copy_ports(circuit: &CircuitLayout, func: &PublicFunctional) -> CopyDecomposition {
    let weights = eq_table_scaled(&func.port_point, func.delta);
    let ports = circuit.ports.iter();
    let mut channels = empty_channels(circuit, circuit.whole_ports * 2 + 1024);
    // Coalesce sparse bit copies by destination as we walk the ports.
    // Zero in the index means unseen. Tile zero is the public unit.
    const BLOCK: usize = 256;
    let mut index = PhaseBuffer::filled(circuit.num_words() / 2, 0u32);
    let mut sparse_tiles = vec![PhaseBuffer::filled(BLOCK, EMPTY_TILE)];
    let mut used = 1;
    let d_pin0 = visit_copy_terms(ports, &weights, func, |m, profile, weight| match profile {
        CopyProfile::Channel(c) => channels[c].add(m, weight),
        CopyProfile::Bit(bit) => {
            if index[m] == 0 {
                if used % BLOCK == 0 {
                    sparse_tiles.push(PhaseBuffer::filled(BLOCK, EMPTY_TILE));
                }
                index[m] = used as u32;
                sparse_tiles[used / BLOCK][used % BLOCK].0 = m;
                used += 1;
            }
            let i = index[m] as usize;
            let dst = &mut sparse_tiles[i / BLOCK][i % BLOCK].1[bit];
            *dst = dst.xor(weight);
        }
    });
    sparse_tiles
        .last_mut()
        .unwrap()
        .truncate((used - 1) % BLOCK + 1);

    CopyDecomposition {
        channels,
        d_pin0,
        sparse_tiles,
    }
}

enum CopyProfile {
    Channel(usize),
    Bit(usize),
}

fn visit_copy_terms<'a>(
    ports: impl Iterator<Item = Port<'a>>,
    weights: &[F128],
    func: &PublicFunctional,
    mut emit: impl FnMut(usize, CopyProfile, F128),
) -> F128 {
    let mut const_lane_acc = [F128::ZERO; 64];

    for (port, &wp) in ports.zip(weights) {
        if port.const_mask != 0 {
            let mut m = port.const_mask;
            while m != 0 {
                let k = m.trailing_zeros() as usize;
                const_lane_acc[k] = const_lane_acc[k].xor(wp);
                m &= m - 1;
            }
        }
        for &w in port.words {
            let wu = w as usize;
            emit(wu >> 1, CopyProfile::Channel(wu & 1), wp);
        }
        for r in port.runs.iter() {
            let wu = r.word as usize;
            if let Some(id) = r.shared_shape {
                emit(
                    wu >> 1,
                    CopyProfile::Channel(NUM_SHARED_CHANNELS + usize::from(id.get()) - 1),
                    wp,
                );
                continue;
            }
            let mut src = r.src_bit as usize;
            let mut dst = r.dst_lane as usize;
            let mut remaining = r.len as usize;
            while remaining > 0 {
                // A long copy can cross several of the existing shared channels.
                // A 48-bit aligned copy uses one 32-bit and one 16-bit channel.
                let aligned = src | dst;
                let (len, channel) = if remaining == 64 {
                    (64, wu & 1)
                } else if remaining >= 32 && aligned & 31 == 0 {
                    (32, 2 + 2 * (((wu & 1) << 1) + src / 32) + dst / 32)
                } else if remaining >= 16 && aligned & 15 == 0 {
                    (16, 10 + 4 * (((wu & 1) << 2) + src / 16) + dst / 16)
                } else {
                    let w_bit = wp.mul(func.lane_weights[dst]);
                    emit(wu >> 1, CopyProfile::Bit(((wu & 1) << 6) + src), w_bit);
                    src += 1;
                    dst += 1;
                    remaining -= 1;
                    continue;
                };
                emit(wu >> 1, CopyProfile::Channel(channel), wp);
                src += len;
                dst += len;
                remaining -= len;
            }
        }
    }

    let mut d_pin0 = F128::ZERO;
    for k in 0..64 {
        if const_lane_acc[k] != F128::ZERO {
            d_pin0 = d_pin0.xor(const_lane_acc[k].mul(func.lane_weights[k]));
        }
    }

    d_pin0
}

fn empty_channels(circuit: &CircuitLayout, whole_capacity: usize) -> Vec<ChannelAccum> {
    (0..NUM_SHARED_CHANNELS + circuit.extra_copy_shapes.len())
        .map(|idx| {
            if idx < 2 {
                ChannelAccum::with_capacity(whole_capacity)
            } else {
                ChannelAccum::default()
            }
        })
        .collect()
}

// ============================================================================
// Two-Phase `PreparedFrobenius` State & Kernels
// ============================================================================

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

/// Phase 1 of post-zerocheck Frobenius switching: computes the 128 Frobenius trace coordinates `U_k`
/// (`\sum_k \phi^k(U_k) = v`) and retains `PreparedFrobenius` before `rho` is sampled.
pub(crate) fn prepare_frobenius(
    circuit: &CircuitLayout,
    witness: WitnessView<'_>,
    func: &PublicFunctional,
    parallel: bool,
) -> ([F128; 128], PreparedFrobenius) {
    let copy = decompose_copy_ports(circuit, func);
    let lane_ctx = LaneContext::new(func);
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

    with_tile_scratch(circuit, |scratch| {
        for g in &circuit.groups {
            let chip = &circuit.defs[g.chip_idx];
            let base_m = g.word_base / 2;
            let stride_m = chip.word_stride() / 2;
            let m_invs = g.invocations;

            let cp_log = chip.packet_log as usize;
            let x_loc = eq_table(&func.pkt_point[..cp_log]);
            let high_base = g.packet_base >> cp_log;
            let alpha = eq_range(&func.pkt_point[cp_log..], high_base, m_invs);

            let prof = lane_ctx.transpose(chip, &x_loc, scratch);
            if prof.d_pin0 != F128::ZERO {
                let sum_a = alpha.iter().fold(F128::ZERO, |a, &x| a.xor(x));
                d_pin0 = d_pin0.xor(sum_a.mul(prof.d_pin0));
            }

            if !prof.whole64_words.is_empty() {
                for f in 0..m_invs {
                    let af = alpha[f];
                    let w_off = g.word_base + f * chip.word_stride();
                    for &(lw, w_sc) in &prof.whole64_words {
                        let gw = w_off + lw;
                        ch_accums[gw & 1].add(gw >> 1, af.mul(w_sc));
                    }
                }
            }

            if !prof.lo32_words.is_empty() {
                for f in 0..m_invs {
                    let af = alpha[f];
                    let w_off = g.word_base + f * chip.word_stride();
                    for &(lw, w_sc) in &prof.lo32_words {
                        let gw = w_off + lw;
                        let q = (gw & 1) << 1;
                        ch_accums[2 + 2 * q].add(gw >> 1, af.mul(w_sc));
                    }
                }
            }

            let active_words = scratch.active_words();
            if active_words.is_empty() {
                continue;
            }

            // A repeated profile retains one local tile. For very short
            // groups it is cheaper to apply the scales here and retain one
            // tile per invocation. Both write straight into phase storage.
            let factored = m_invs >= 6;
            let width = if factored { 1 } else { m_invs };
            let mut tiles = PhaseBuffer::filled(active_words.len() * width, EMPTY_TILE);
            let alpha_6b: Vec<_> = if m_invs >= 24 {
                alpha.iter().copied().map(slice_6bit).collect()
            } else {
                Vec::new()
            };
            let pair = |f: usize, p: usize| witness.values[base_m + f * stride_m + p];
            let prepare = |(words, out): (&[Tile], &mut [Tile])| {
                if factored {
                    return prepare_factored_slice(ft, pair, &alpha, &alpha_6b, words, out);
                }
                let mut acc = [UnredAcc::default(); 128];
                for (&(p, ref lanes), dest) in words.iter().zip(out.chunks_exact_mut(width)) {
                    for (f, (&a, tile)) in alpha.iter().zip(dest).enumerate() {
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
                acc.map(|a| a.reduce())
            };
            let mut merge = |part: [F128; 128]| {
                for (sum, x) in h_global.iter_mut().zip(part) {
                    *sum = sum.xor(x);
                }
            };
            if parallel && active_words.len() >= 8 {
                let chunk = active_words.len().div_ceil(8).max(4);
                let parts: Vec<_> = active_words
                    .par_chunks(chunk)
                    .zip(tiles.par_chunks_mut(chunk * width))
                    .map(prepare)
                    .collect();
                parts.into_iter().for_each(merge);
            } else {
                merge(prepare((active_words, &mut tiles)));
            }
            if factored {
                factored_groups.push(FactoredGroupPrep {
                    base_m,
                    stride_m,
                    alpha,
                    active_p_hloc: tiles,
                });
            } else {
                h_tiles.push(tiles);
            }
        }
    });

    sparse_tiles[0][0].1[0] = d_pin0;

    let non_empty_chs: Vec<(usize, ChannelAccum)> = ch_accums
        .into_iter()
        .enumerate()
        .filter(|(_, acc)| !acc.is_empty())
        .collect();
    let prep_one_ch =
        |(ch_idx, acc_ch): (usize, ChannelAccum)| -> Option<([F128; 128], SharedChannelPrep)> {
            let coalesced = acc_ch.into_coalesced();
            if coalesced.is_empty() {
                return None;
            }
            let prof_arr = channel_profile(circuit, &func.lane_weights, ch_idx);
            let h_lane = ft.dual_bit_columns(&prof_arr);
            let s_u = if parallel && coalesced.len() >= 8192 && rayon::current_num_threads() > 1 {
                coalesced
                    .par_chunks(4096)
                    .map(|chunk| {
                        subset_sum_6b_pairs(chunk.iter().map(|&(m, wt)| (wt, witness.pair(m))))
                    })
                    .reduce(
                        || [F128::ZERO; 128],
                        |mut a, b| {
                            for i in 0..128 {
                                a[i] = a[i].xor(b[i]);
                            }
                            a
                        },
                    )
            } else {
                subset_sum_6b_pairs(coalesced.iter().map(|&(m, wt)| (wt, witness.pair(m))))
            };
            let prod = tower_poly_mul(&s_u, &h_lane);
            Some((
                prod,
                SharedChannelPrep {
                    active_weights: coalesced,
                    h_lane,
                },
            ))
        };

    let ch_results: Vec<Option<([F128; 128], SharedChannelPrep)>> =
        if parallel && non_empty_chs.len() > 1 && rayon::current_num_threads() > 1 {
            non_empty_chs.into_par_iter().map(prep_one_ch).collect()
        } else {
            non_empty_chs.into_iter().map(prep_one_ch).collect()
        };

    let mut channels = Vec::with_capacity(ch_results.len());
    for res in ch_results.into_iter().flatten() {
        let (prod, ch_prep) = res;
        for b in 0..128 {
            h_global[b] = h_global[b].xor(prod[b]);
        }
        channels.push(ch_prep);
    }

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
    let mut merge = |h: [F128; 128]| {
        for (a, b) in h_global.iter_mut().zip(h) {
            *a = a.xor(b);
        }
    };
    if parallel {
        let sums: Vec<_> = sparse_tiles
            .par_iter_mut()
            .map(|block| transpose(block))
            .collect();
        sums.into_iter().for_each(merge);
    } else {
        for block in &mut sparse_tiles {
            merge(transpose(block));
        }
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

impl PreparedFrobenius {
    /// Phase 2 of post-zerocheck Frobenius switching: once the 7 Frobenius challenges `rho` are
    /// sampled, produce the switched per-word functional `q[0..N_128]` (`q_m = \sum_j \tau_j L_\rho(D_{m,j})`).
    pub(crate) fn finish(self, rho: &[F128; 7], parallel: bool) -> PhaseBuffer<F128> {
        let ft = FrobTables::global();
        let omega = switch_basis(ft, rho);
        let enc_omega = encode_omega(&omega);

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

        // Repeated frame profiles.
        let mut col_buf = PhaseBuffer::default();
        for fg in self.factored_groups {
            let m_invs = fg.alpha.len();
            let active_len = fg.active_p_hloc.len();
            if parallel && rayon::current_num_threads() > 1 && active_len >= 8 {
                let total_cols = active_len * m_invs;
                if col_buf.len() < total_cols {
                    col_buf.resize(total_cols, F128::ZERO);
                }
                let cols_slice = &mut col_buf[..total_cols];
                cols_slice
                    .par_chunks_exact_mut(m_invs)
                    .zip(fg.active_p_hloc.par_iter())
                    .for_each(|(col_out, &(_p, ref h_loc))| {
                        let b_pa = tower_poly_mul_adj(h_loc, &enc_omega);
                        TLS_BYTE_TBL.with(|cell| {
                            let mut tbl = cell.borrow_mut();
                            fill_byte_table(&b_pa, &mut tbl);
                            for (dst, &af) in col_out.iter_mut().zip(&fg.alpha) {
                                *dst = apply_byte_table(&tbl, af);
                            }
                        });
                    });

                let group_end = fg.base_m
                    + (m_invs - 1) * fg.stride_m
                    + fg.active_p_hloc
                        .iter()
                        .map(|&(p, _)| p + 1)
                        .max()
                        .unwrap_or(0);
                if m_invs >= 128 && group_end <= fg.base_m + m_invs * fg.stride_m {
                    let group_q = &mut q_out[fg.base_m..fg.base_m + m_invs * fg.stride_m];
                    let inv_chunk = 64usize;
                    group_q
                        .par_chunks_mut(inv_chunk * fg.stride_m)
                        .enumerate()
                        .for_each(|(c_idx, q_sub)| {
                            let f_start = c_idx * inv_chunk;
                            let f_cnt = q_sub.len() / fg.stride_m;
                            for (col_idx, &(p, _)) in fg.active_p_hloc.iter().enumerate() {
                                let col_src = &cols_slice[col_idx * m_invs + f_start..][..f_cnt];
                                for (f_loc, &qv) in col_src.iter().enumerate() {
                                    let dst = &mut q_sub[f_loc * fg.stride_m + p];
                                    *dst = dst.xor(qv);
                                }
                            }
                        });
                } else {
                    for (col_idx, &(p, _)) in fg.active_p_hloc.iter().enumerate() {
                        let col_src = &cols_slice[col_idx * m_invs..(col_idx + 1) * m_invs];
                        for (f, &qv) in col_src.iter().enumerate() {
                            let dst = &mut q_out[fg.base_m + f * fg.stride_m + p];
                            *dst = dst.xor(qv);
                        }
                    }
                }
            } else {
                TLS_BYTE_TBL.with(|cell| {
                    let mut tbl = cell.borrow_mut();
                    for &(p, ref h_loc) in fg.active_p_hloc.iter() {
                        let b_pa = tower_poly_mul_adj(h_loc, &enc_omega);
                        fill_byte_table(&b_pa, &mut tbl);
                        for (f, &af) in fg.alpha.iter().enumerate() {
                            let dst = &mut q_out[fg.base_m + f * fg.stride_m + p];
                            *dst = dst.xor(apply_byte_table(&tbl, af));
                        }
                    }
                });
            }
        }

        drop(col_buf);

        // Shared-profile channels (`copy_lo64`, `copy_hi64`, `copy_lo32`, `copy_hi32`):
        if parallel && rayon::current_num_threads() > 1 && !self.channels.is_empty() {
            let ch_evals: Vec<Vec<F128>> = self
                .channels
                .par_iter()
                .map(|ch| {
                    let b_lane = tower_poly_mul_adj(&ch.h_lane, &enc_omega);
                    if ch.active_weights.len() >= 4096 {
                        let mut local_tbl = Box::new([[F128::ZERO; 256]; 16]);
                        fill_byte_table(&b_lane, &mut local_tbl);
                        ch.active_weights
                            .par_iter()
                            .with_min_len(1024)
                            .map(|&(_, wt)| apply_byte_table(&local_tbl, wt))
                            .collect()
                    } else {
                        TLS_BYTE_TBL.with(|cell| {
                            let mut tbl = cell.borrow_mut();
                            fill_byte_table(&b_lane, &mut tbl);
                            ch.active_weights
                                .iter()
                                .map(|&(_, wt)| apply_byte_table(&tbl, wt))
                                .collect()
                        })
                    }
                })
                .collect();
            for (ch, vals) in self.channels.iter().zip(ch_evals) {
                for (&(m, _), qv) in ch.active_weights.iter().zip(vals) {
                    q_out[m] = q_out[m].xor(qv);
                }
            }
        } else {
            TLS_BYTE_TBL.with(|cell| {
                let mut tbl = cell.borrow_mut();
                for ch in &self.channels {
                    let b_lane = tower_poly_mul_adj(&ch.h_lane, &enc_omega);
                    fill_byte_table(&b_lane, &mut tbl);
                    for &(m, wt) in &ch.active_weights {
                        q_out[m] = q_out[m].xor(apply_byte_table(&tbl, wt));
                    }
                }
            });
        }

        q_out
    }
}
