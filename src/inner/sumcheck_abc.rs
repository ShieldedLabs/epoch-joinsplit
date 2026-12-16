//! In-place equality-weighted sumcheck over stored A, B and C.
//!
//! - Round zero reads bit-packed columns using a byte lookup table. Its challenge
//!   folds each pair of u64s into the same storage as one F128. Later rounds
//!   fold disjoint blocks in parallel and compact their surviving halves.
//! - The final claim determines the weighted C evaluation, so only A and B are sent.

use rayon::prelude::*;

use crate::eq::{eq_bit, split_eq_0inf};
use crate::field::{F128, PrecompR, UnredAcc, apply_u64_byte_table, build_u64_byte_table};
use crate::inner::skip::SKIP_LANES;
use crate::sumcheck::{RoundEvalSums, RoundPoly, fold_pair};

use super::packets::PacketColumns;

pub(super) struct AbcSumcheckOut {
    pub x_sum: Vec<F128>,
    pub s_final_honest: F128,
    pub e_m: F128,
    pub m_a: F128,
    pub m_b: F128,
}

/// Each round multiplies the previous claim by EQ(y_i, x_i). Walking backwards
/// gives the coefficient of the initial claim and both coefficients per message.
pub(super) fn sumcheck_suffix_weights(y: &[F128], x: &[F128]) -> (F128, Vec<(F128, F128)>) {
    assert_eq!(y.len(), x.len());
    let n = y.len();
    let mut weights = Vec::with_capacity(n);
    let mut k = 0usize;
    while k < n {
        weights.push((F128::ZERO, F128::ZERO));
        k += 1;
    }
    let mut suffix = F128::ONE;
    let mut i = n;
    while i > 0 {
        i -= 1;
        suffix = suffix.mul(eq_bit(y[i], x[i]));
        weights[i] = (suffix.mul(y[i].xor(x[i])), suffix.mul(y[i].xor(x[i].sq())));
    }
    (suffix, weights)
}

/// Consume the columns so their pages are released before Frobenius switching.
pub(super) fn prove_sumcheck_abc(
    mut packets: PacketColumns,
    lane_weights: &[F128; SKIP_LANES],
    y_pkt: &[F128],
    mut claim: F128,
    parallel: bool,
    mut round_io: impl FnMut(usize, RoundPoly, F128) -> F128,
) -> AbcSumcheckOut {
    let table = build_u64_byte_table(lane_weights);
    let mut x_sum = Vec::with_capacity(y_pkt.len());
    let mut prefix_eq = F128::ONE;
    for (i, &y) in y_pkt.iter().enumerate() {
        let rest = &y_pkt[i + 1..];
        let sums = match i {
            0 => compute_round0_abc_u64(packets.words(), &table, y, rest, packets.live, parallel),
            // The first fold reinterprets pairs of packed words as field elements.
            1 => fold_packed_and_sum(
                packets.columns.each_mut().map(|v| &mut v[..]),
                &table,
                x_sum[0],
                y,
                rest,
                packets.live,
                parallel,
            ),
            // Later folds compact the active prefix in place.
            _ => fold_and_sum_abc_f128(
                packets
                    .columns
                    .each_mut()
                    .map(|v| &mut v[..4 << rest.len()]),
                x_sum[i - 1],
                y,
                rest,
                parallel,
            ),
        };
        let poly = RoundPoly::from_sums(sums, prefix_eq, y, claim);
        let x = round_io(i, poly, y);
        claim = poly.eval_weighted(claim, y, x);
        prefix_eq = prefix_eq.mul(eq_bit(y, x));
        x_sum.push(x);
    }

    let last = PrecompR::new(*x_sum.last().unwrap());
    let [m_a, m_b, m_c] = packets
        .columns
        .each_ref()
        .map(|v| fold_pair(v[0], v[1], &last));
    debug_assert_eq!(prefix_eq.mul(m_a.mul(m_b).xor(m_c)), claim);
    AbcSumcheckOut {
        x_sum,
        s_final_honest: claim,
        e_m: prefix_eq,
        m_a,
        m_b,
    }
}

fn compute_round0_abc_u64(
    [a_words, b_words, c_words]: [&[u64]; 3],
    tbl: &[[F128; 256]; 8],
    y0: F128,
    y_rest: &[F128],
    live: usize,
    parallel: bool,
) -> RoundEvalSums {
    let at_one = y0 != F128::ONE;
    let (lo_bits, eq_lo, eq_hi) = split_eq_0inf(y_rest);
    let blk_elems = 2usize << lo_bits;

    let hi_end = live.div_ceil(blk_elems).min(eq_hi.len());
    let active_hi = 0..hi_end;

    let eval_hi = |hi_idx: usize| -> (F128, F128) {
        let base = hi_idx * blk_elems;
        let a_blk = &a_words[base..base + blk_elems];
        let b_blk = &b_words[base..base + blk_elems];
        let c_blk = &c_words[base..base + blk_elems];
        let mut acc_v = UnredAcc::default();
        let mut acc_g2 = UnredAcc::default();
        for (k, &e) in eq_lo.iter().enumerate() {
            let aw0 = a_blk[2 * k];
            let aw1 = a_blk[2 * k + 1];
            let bw0 = b_blk[2 * k];
            let bw1 = b_blk[2 * k + 1];
            let cw_sel = if at_one {
                c_blk[2 * k + 1]
            } else {
                c_blk[2 * k]
            };

            if ((aw0 ^ aw1) != 0) && ((bw0 ^ bw1) != 0) {
                let da = apply_u64_byte_table(tbl, aw0 ^ aw1);
                let db = apply_u64_byte_table(tbl, bw0 ^ bw1);
                acc_g2.mac(e, da.mul(db));
            }

            let prod = if at_one {
                if aw1 != 0 && bw1 != 0 {
                    apply_u64_byte_table(tbl, aw1).mul(apply_u64_byte_table(tbl, bw1))
                } else {
                    F128::ZERO
                }
            } else if aw0 != 0 && bw0 != 0 {
                apply_u64_byte_table(tbl, aw0).mul(apply_u64_byte_table(tbl, bw0))
            } else {
                F128::ZERO
            };
            let c_val = if cw_sel != 0 {
                apply_u64_byte_table(tbl, cw_sel)
            } else {
                F128::ZERO
            };
            let v_term = prod.xor(c_val);
            if v_term != F128::ZERO {
                acc_v.mac(e, v_term);
            }
        }
        let w_hi = eq_hi[hi_idx];
        (w_hi.mul(acc_v.reduce()), w_hi.mul(acc_g2.reduce()))
    };

    let n_threads = rayon::current_num_threads();
    let n_blks = active_hi.len();
    if parallel && n_threads > 1 && n_blks * blk_elems >= 8_192 && n_blks >= 4 {
        let min_len = (n_blks / (2 * n_threads)).max(1);
        let (v_eval, g2) = active_hi
            .into_par_iter()
            .with_min_len(min_len)
            .map(eval_hi)
            .reduce(
                || (F128::ZERO, F128::ZERO),
                |(a0, a1), (b0, b1)| (a0.xor(b0), a1.xor(b1)),
            );
        RoundEvalSums {
            v_eval,
            g2,
            evaluated_at_one: at_one,
        }
    } else {
        let mut v_eval = F128::ZERO;
        let mut g2 = F128::ZERO;
        for hi_idx in active_hi {
            let (pv, pg2) = eval_hi(hi_idx);
            v_eval = v_eval.xor(pv);
            g2 = g2.xor(pg2);
        }
        RoundEvalSums {
            v_eval,
            g2,
            evaluated_at_one: at_one,
        }
    }
}

#[inline(always)]
fn fold_u64_pair(tbl: &[[F128; 256]; 8], w0: u64, w1: u64, pre_r: &PrecompR) -> F128 {
    if (w0 | w1) == 0 {
        return F128::ZERO;
    }
    let v0 = if w0 == 0 {
        F128::ZERO
    } else {
        apply_u64_byte_table(tbl, w0)
    };
    let d = w0 ^ w1;
    if d == 0 {
        v0
    } else {
        v0.xor(pre_r.mul(apply_u64_byte_table(tbl, d)))
    }
}

fn fold_packed_and_sum(
    [a_out, b_out, c_out]: [&mut [F128]; 3],
    tbl: &[[F128; 256]; 8],
    r0: F128,
    y1: F128,
    y_rest: &[F128],
    live: usize,
    parallel: bool,
) -> RoundEvalSums {
    let pre_r0 = PrecompR::new(r0);
    let at_one = y1 != F128::ONE;
    let (lo_bits, eq_lo, eq_hi) = split_eq_0inf(y_rest);
    let out_blk = 2usize << lo_bits;
    let in_blk = 4usize << lo_bits;

    let hi_end = live.div_ceil(in_blk).min(eq_hi.len());
    let run_blk =
        |hi_idx: usize, ao: &mut [F128], bo: &mut [F128], co: &mut [F128]| -> (F128, F128) {
            let mut acc_v = UnredAcc::default();
            let mut acc_g2 = UnredAcc::default();
            for (k, &e) in eq_lo.iter().enumerate() {
                let a0 = fold_u64_pair(tbl, ao[2 * k].lo(), ao[2 * k].hi(), &pre_r0);
                let a1 = fold_u64_pair(tbl, ao[2 * k + 1].lo(), ao[2 * k + 1].hi(), &pre_r0);
                let b0 = fold_u64_pair(tbl, bo[2 * k].lo(), bo[2 * k].hi(), &pre_r0);
                let b1 = fold_u64_pair(tbl, bo[2 * k + 1].lo(), bo[2 * k + 1].hi(), &pre_r0);
                let c0 = fold_u64_pair(tbl, co[2 * k].lo(), co[2 * k].hi(), &pre_r0);
                let c1 = fold_u64_pair(tbl, co[2 * k + 1].lo(), co[2 * k + 1].hi(), &pre_r0);
                ao[2 * k] = a0;
                ao[2 * k + 1] = a1;
                bo[2 * k] = b0;
                bo[2 * k + 1] = b1;
                co[2 * k] = c0;
                co[2 * k + 1] = c1;

                acc_g2.mac(e, a0.xor(a1).mul(b0.xor(b1)));
                let v_term = if at_one {
                    a1.mul(b1).xor(c1)
                } else {
                    a0.mul(b0).xor(c0)
                };
                acc_v.mac(e, v_term);
            }
            let w_hi = eq_hi[hi_idx];
            (w_hi.mul(acc_v.reduce()), w_hi.mul(acc_g2.reduce()))
        };

    let active_a = &mut a_out[..hi_end * out_blk];
    let active_b = &mut b_out[..hi_end * out_blk];
    let active_c = &mut c_out[..hi_end * out_blk];

    let n_threads = rayon::current_num_threads();
    let n_blks = hi_end;
    if parallel && n_threads > 1 && n_blks * in_blk >= 8_192 && n_blks >= 4 {
        let min_len = (n_blks / (2 * n_threads)).max(1);
        let (v_eval, g2) = active_a
            .par_chunks_exact_mut(out_blk)
            .zip(active_b.par_chunks_exact_mut(out_blk))
            .zip(active_c.par_chunks_exact_mut(out_blk))
            .enumerate()
            .with_min_len(min_len)
            .map(|(off, ((ao, bo), co))| run_blk(off, ao, bo, co))
            .reduce(
                || (F128::ZERO, F128::ZERO),
                |(a0, a1), (b0, b1)| (a0.xor(b0), a1.xor(b1)),
            );
        RoundEvalSums {
            v_eval,
            g2,
            evaluated_at_one: at_one,
        }
    } else {
        let mut v_eval = F128::ZERO;
        let mut g2 = F128::ZERO;
        for (off, ((ao, bo), co)) in active_a
            .chunks_exact_mut(out_blk)
            .zip(active_b.chunks_exact_mut(out_blk))
            .zip(active_c.chunks_exact_mut(out_blk))
            .enumerate()
        {
            let (pv, pg2) = run_blk(off, ao, bo, co);
            v_eval = v_eval.xor(pv);
            g2 = g2.xor(pg2);
        }
        RoundEvalSums {
            v_eval,
            g2,
            evaluated_at_one: at_one,
        }
    }
}

fn fold_and_sum_abc_f128(
    [a_out, b_out, c_out]: [&mut [F128]; 3],
    r_prev: F128,
    y_cur: F128,
    y_rest: &[F128],
    parallel: bool,
) -> RoundEvalSums {
    let pre_r = PrecompR::new(r_prev);
    let at_one = y_cur != F128::ONE;
    let (lo_bits, eq_lo, eq_hi) = split_eq_0inf(y_rest);
    let in_blk = 4usize << lo_bits;
    let out_blk = 2usize << lo_bits;

    let run_blk_unscaled = |ao: &mut [F128], bo: &mut [F128], co: &mut [F128]| -> (F128, F128) {
        let mut acc_v = UnredAcc::default();
        let mut acc_g2 = UnredAcc::default();
        for (k, &e) in eq_lo[..ao.len() / 4].iter().enumerate() {
            let a0 = fold_pair(ao[4 * k], ao[4 * k + 1], &pre_r);
            let a1 = fold_pair(ao[4 * k + 2], ao[4 * k + 3], &pre_r);
            let b0 = fold_pair(bo[4 * k], bo[4 * k + 1], &pre_r);
            let b1 = fold_pair(bo[4 * k + 2], bo[4 * k + 3], &pre_r);
            let c0 = fold_pair(co[4 * k], co[4 * k + 1], &pre_r);
            let c1 = fold_pair(co[4 * k + 2], co[4 * k + 3], &pre_r);
            ao[2 * k] = a0;
            ao[2 * k + 1] = a1;
            bo[2 * k] = b0;
            bo[2 * k + 1] = b1;
            co[2 * k] = c0;
            co[2 * k + 1] = c1;

            acc_g2.mac(e, a0.xor(a1).mul(b0.xor(b1)));
            let v_term = if at_one {
                a1.mul(b1).xor(c1)
            } else {
                a0.mul(b0).xor(c0)
            };
            acc_v.mac(e, v_term);
        }
        (acc_v.reduce(), acc_g2.reduce())
    };

    let n_threads = rayon::current_num_threads();
    let sums = if parallel && n_threads > 1 && a_out.len() >= 8_192 && eq_hi.len() >= 4 {
        let min_len = (eq_hi.len() / (2 * n_threads)).max(1);
        let (v_eval, g2) = a_out
            .par_chunks_mut(in_blk)
            .zip(b_out.par_chunks_mut(in_blk))
            .zip(c_out.par_chunks_mut(in_blk))
            .enumerate()
            .with_min_len(min_len)
            .map(|(hi_idx, ((ao, bo), co))| {
                let (v_loc, g2_loc) = run_blk_unscaled(ao, bo, co);
                let w_hi = eq_hi[hi_idx];
                (w_hi.mul(v_loc), w_hi.mul(g2_loc))
            })
            .reduce(
                || (F128::ZERO, F128::ZERO),
                |(a0, a1), (b0, b1)| (a0.xor(b0), a1.xor(b1)),
            );
        RoundEvalSums {
            v_eval,
            g2,
            evaluated_at_one: at_one,
        }
    } else {
        let mut tot_v = UnredAcc::default();
        let mut tot_g2 = UnredAcc::default();
        for (hi_idx, ((ao, bo), co)) in a_out
            .chunks_mut(in_blk)
            .zip(b_out.chunks_mut(in_blk))
            .zip(c_out.chunks_mut(in_blk))
            .enumerate()
        {
            let (v_loc, g2_loc) = run_blk_unscaled(ao, bo, co);
            let w_hi = eq_hi[hi_idx];
            tot_v.mac(w_hi, v_loc);
            tot_g2.mac(w_hi, g2_loc);
        }
        RoundEvalSums {
            v_eval: tot_v.reduce(),
            g2: tot_g2.reduce(),
            evaluated_at_one: at_one,
        }
    };
    // Each worker folded disjoint blocks into their first halves. Pack the
    // surviving halves in order for the next round, after all readers finish.
    for column in [a_out, b_out, c_out] {
        for block in 1..column.len().div_ceil(in_blk) {
            let src = block * in_blk;
            let survivors = (column.len() - src).min(in_blk) / 2;
            column.copy_within(src..src + survivors, block * out_blk);
        }
    }
    sums
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eq::eq_table;
    use crate::phase_buffer::PhaseBuffer;

    #[test]
    fn packed_rounds_match_dense_multilinear_folds() {
        // Cross tile and parallel thresholds, leave a partial tile and full
        // padding tiles, and hit both endpoints of the equality polynomial.
        let n = 1usize << 14;
        let live = n - 1357;
        let y: Vec<_> = (0..14)
            .map(|i| match i {
                0 | 2 => F128::ONE,
                1 => F128::ZERO,
                _ => F128::new(31 * i, 17 + i),
            })
            .collect();
        let x: Vec<_> = (0..14).map(|i| F128::new(i + 3, 11 * i)).collect();
        let lanes = std::array::from_fn(|i| F128::basis(i));
        let mut columns = std::array::from_fn(|_| PhaseBuffer::zeroed_field(n / 2));
        for (j, col) in columns.iter_mut().enumerate() {
            for (i, word) in F128::words_mut(col)[..live].iter_mut().enumerate() {
                *word = (3 * i as u64 + j as u64).wrapping_mul(0x9e3779b97f4a7c15);
            }
        }
        let packets = PacketColumns { columns, live };
        let [mut a, mut b, mut c] = packets
            .words()
            .map(|words| words.iter().map(|&w| F128::new(w, 0)).collect::<Vec<_>>());
        let initial = eq_table(&y)
            .into_iter()
            .enumerate()
            .fold(F128::ZERO, |v, (i, e)| {
                v.xor(e.mul(a[i].mul(b[i]).xor(c[i])))
            });
        let mut prefix = F128::ONE;
        let mut rounds = Vec::new();
        for (i, &r) in x.iter().enumerate() {
            let mut g1 = F128::ZERO;
            let mut g2 = F128::ZERO;
            for (k, e) in eq_table(&y[i + 1..]).into_iter().enumerate() {
                let j = 2 * k;
                let da = a[j].xor(a[j + 1]);
                let db = b[j].xor(b[j + 1]);
                let dc = c[j].xor(c[j + 1]);
                g1 = g1.xor(e.mul(a[j].mul(db).xor(b[j].mul(da)).xor(dc)));
                g2 = g2.xor(e.mul(da.mul(db)));
            }
            rounds.push(RoundPoly {
                g1: g1.mul(prefix),
                g2: g2.mul(prefix),
            });
            for col in [&mut a, &mut b, &mut c] {
                *col = col
                    .chunks_exact(2)
                    .map(|v| v[0].xor(r.mul(v[0].xor(v[1]))))
                    .collect();
            }
            prefix = prefix.mul(eq_bit(y[i], r));
        }
        let expected = prefix.mul(a[0].mul(b[0]).xor(c[0]));
        let (e, weights) = sumcheck_suffix_weights(&y, &x);
        assert_eq!(e, prefix);
        let replay = rounds
            .iter()
            .zip(weights)
            .fold(e.mul(initial), |v, (p, (u, w))| {
                v.xor(u.mul(p.g1)).xor(w.mul(p.g2))
            });
        assert_eq!(replay, expected);
        for workers in [1, 4] {
            let input = PacketColumns {
                columns: packets.columns.clone(),
                live,
            };
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap();
            let result = pool.install(|| {
                prove_sumcheck_abc(input, &lanes, &y, initial, workers > 1, |i, poly, yi| {
                    assert_eq!(yi, y[i]);
                    assert_eq!(poly, rounds[i], "round {i}");
                    x[i]
                })
            });
            assert_eq!(
                (result.m_a, result.m_b, result.e_m, result.s_final_honest),
                (a[0], b[0], prefix, expected)
            );
        }
    }
}
