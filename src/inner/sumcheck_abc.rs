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
use crate::sumcheck::{RoundEvalSums, RoundPoly, compact_halves};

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
    mut round_io: impl FnMut(usize, RoundPoly, F128) -> F128,
) -> AbcSumcheckOut {
    let table = build_u64_byte_table(lane_weights);
    let mut x_sum = Vec::with_capacity(y_pkt.len());
    let mut prefix_eq = F128::ONE;
    for (i, &y) in y_pkt.iter().enumerate() {
        let rest = &y_pkt[i + 1..];
        let sums = if i == 0 {
            // Each F128 still holds two packed words. Evaluate only the endpoint
            // and the difference, without expanding the columns.
            let eval = |w| apply_u64_byte_table(&table, w);
            let product = |a, b| {
                if a == 0 || b == 0 {
                    F128::ZERO
                } else {
                    eval(a).mul(eval(b))
                }
            };
            round_sums(&mut packets, y, rest, 1, |[a, b, c], k, endpoint| {
                let select = |w: F128| if endpoint == 1 { w.hi() } else { w.lo() };
                let diff = |w: F128| w.lo() ^ w.hi();
                let v = product(select(a[k]), select(b[k])).xor(eval(select(c[k])));
                (v, product(diff(a[k]), diff(b[k])))
            })
        } else {
            let r = PrecompR::new(x_sum[i - 1]);
            if i == 1 {
                // Two u64s become one field element in the same storage.
                fold_and_sum(&mut packets, y, rest, |[packed]| {
                    let a = packed.lo();
                    let diff = a ^ packed.hi();
                    let lo = if a == 0 {
                        F128::ZERO
                    } else {
                        apply_u64_byte_table(&table, a)
                    };
                    if diff == 0 {
                        lo
                    } else {
                        lo.xor(r.mul(apply_u64_byte_table(&table, diff)))
                    }
                })
            } else {
                fold_and_sum(&mut packets, y, rest, |[a, b]| r.fold(a, b))
            }
        };
        let poly = RoundPoly::from_sums(sums, prefix_eq, y, claim);
        let x = round_io(i, poly, y);
        claim = poly.eval_weighted(claim, y, x);
        prefix_eq = prefix_eq.mul(eq_bit(y, x));
        x_sum.push(x);
    }

    let last = PrecompR::new(*x_sum.last().unwrap());
    let [m_a, m_b, m_c] = packets.columns.each_ref().map(|v| last.fold(v[0], v[1]));
    debug_assert_eq!(prefix_eq.mul(m_a.mul(m_b).xor(m_c)), claim);
    AbcSumcheckOut {
        x_sum,
        s_final_honest: claim,
        e_m: prefix_eq,
        m_a,
        m_b,
    }
}

/// Fold at the preceding challenge, then evaluate the two terms for this round.
/// Read a pair before overwriting it. Only the first fold preserves the tile size.
fn fold_and_sum<const N: usize>(
    packets: &mut PacketColumns,
    y: F128,
    rest: &[F128],
    fold: impl Fn([F128; N]) -> F128 + Sync,
) -> RoundEvalSums {
    round_sums(packets, y, rest, 2 * N, |columns, k, endpoint| {
        let [a, b, c] = columns.map(|col| {
            let src = col.as_chunks::<N>().0;
            let pair = [fold(src[2 * k]), fold(src[2 * k + 1])];
            col[2 * k..2 * k + 2].copy_from_slice(&pair);
            pair
        });
        let value = a[endpoint].mul(b[endpoint]).xor(c[endpoint]);
        let quadratic = a[0].xor(a[1]).mul(b[0].xor(b[1]));
        (value, quadratic)
    })
}

/// The high EQ coordinate selects a disjoint tile. Each low coordinate
/// consumes 1 packed pair, 2 packed pairs, or 4 field elements respectively.
/// Accumulate both terms unreduced inside a tile and scale once at the end.
fn round_sums(
    packets: &mut PacketColumns,
    y: F128,
    rest: &[F128],
    inputs: usize,
    terms: impl Fn([&mut [F128]; 3], usize, usize) -> (F128, F128) + Sync,
) -> RoundEvalSums {
    let (_, low, high) = split_eq_0inf(rest);
    let size = inputs * low.len();
    let at_one = y != F128::ONE;
    // Padding is zero until the first compacting fold. From then on read
    // exactly the prefix produced by the previous round.
    let blocks = if inputs == 4 {
        high.len()
    } else {
        packets.live.div_ceil(2 * size)
    };
    let [a, b, c] = packets
        .columns
        .each_mut()
        .map(|col| &mut col[..blocks * size]);
    let min_tiles = (blocks / (2 * rayon::current_num_threads())).max(4096usize.div_ceil(size));
    let (v_eval, g2) = (
        a.par_chunks_exact_mut(size),
        b.par_chunks_exact_mut(size),
        c.par_chunks_exact_mut(size),
        high[..blocks].par_iter(),
    )
        .into_par_iter()
        .with_min_len(min_tiles)
        .map(|(a, b, c, &scale)| {
            let mut v = UnredAcc::default();
            let mut g2 = UnredAcc::default();
            for (k, &e) in low.iter().enumerate() {
                let (value, quadratic) = terms([a, b, c], k, usize::from(at_one));
                v.mac(e, value);
                g2.mac(e, quadratic);
            }
            (scale.mul(v.reduce()), scale.mul(g2.reduce()))
        })
        .reduce(
            || (F128::ZERO, F128::ZERO),
            |(a, b), (x, y)| (a.xor(x), b.xor(y)),
        );
    if inputs == 4 {
        for column in [a, b, c] {
            compact_halves(column, size);
        }
    }
    RoundEvalSums {
        v_eval,
        g2,
        evaluated_at_one: at_one,
    }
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
                prove_sumcheck_abc(input, &lanes, &y, initial, |i, poly, yi| {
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
