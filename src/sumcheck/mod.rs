//! Pair folding and compressed quadratic messages shared by the proof layers.
//! The packed equality-weighted prover lives in the inner reduction.

mod kernel;

use crate::eq::eq_bit;
use crate::field::{F128, PrecompR};
pub use kernel::{
    RoundEvalSums, fold_layer_in_place, fold_layer_into, fold_layer_prefix, sum_linear_pairs,
};

/// Fold a single pair `(v0, v1)` at challenge `r`: `(1 + r) * v0 + r * v1 = v0 ^ (r * (v0 ^ v1))`.
#[inline(always)]
pub fn fold_pair(v0: F128, v1: F128, pre_r: &PrecompR) -> F128 {
    pre_r.fold(v0, v1)
}

/// g(0)+g(1)=target determines the omitted linear term.
pub(crate) fn evaluate_linear_round(
    target: F128,
    constant: F128,
    quadratic: F128,
    r: F128,
) -> F128 {
    constant.xor(r.mul(target.xor(quadratic).xor(r.mul(quadratic))))
}

/// Degree-2 `EQ`-factored round polynomial `\tilde{G}_i(t) = g_0 + g_1 * t + g_2 * t^2`
/// with constant term `g_0` omitted (`S_i(0) + S_i(1) = g_0 + y_i * (g_1 + g_2) = current_claim`
/// determines `g_0` linearly in characteristic 2 because the outer `EQ(y_i, t)` factor has degree 1!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundPoly {
    pub g1: F128,
    pub g2: F128,
}

impl RoundPoly {
    /// Recover `g_0 = current_claim ^ (y_i * (g_1 ^ g_2))` and return
    /// `S_i(r_i) = EQ(y_i, r_i) * (g_0 ^ (g_1 * r_i) ^ (g_2 * r_i^2))`.
    #[inline]
    pub fn eval_weighted(self, current_claim: F128, y_i: F128, r_i: F128) -> F128 {
        let g0 = current_claim.xor(y_i.mul(self.g1.xor(self.g2)));
        let g_at_r = g0.xor(self.g1.mul(r_i)).xor(self.g2.mul(r_i.sq()));
        eq_bit(y_i, r_i).mul(g_at_r)
    }

    /// Reconstruct `RoundPoly { g1, g2 }` from raw `(v_eval, g2_raw)` sums, `prefix_eq`, `y_i`,
    /// and `current_claim`.
    #[inline]
    pub fn from_sums(sums: RoundEvalSums, prefix_eq: F128, y_i: F128, current_claim: F128) -> Self {
        let g2 = prefix_eq.mul(sums.g2);
        if sums.evaluated_at_one {
            let g_at_1 = prefix_eq.mul(sums.v_eval);
            let inv_one_plus_y = F128::ONE.xor(y_i).inv().expect("y_i != 1");
            let g_at_0 = current_claim.xor(y_i.mul(g_at_1)).mul(inv_one_plus_y);
            Self {
                g1: g_at_0.xor(g_at_1).xor(g2),
                g2,
            }
        } else {
            let g_at_0 = prefix_eq.mul(sums.v_eval);
            let g_at_1 = current_claim;
            Self {
                g1: g_at_0.xor(g_at_1).xor(g2),
                g2,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prng_u64(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn prng_f128(s: &mut u64) -> F128 {
        F128::new(prng_u64(s), prng_u64(s))
    }

    #[test]
    fn precomputed_products_cover_both_limbs() {
        for i in 0..128 {
            let r = F128::basis(i);
            let pre = PrecompR::new(r);
            for j in 0..128 {
                let x = F128::basis(j);
                assert_eq!(pre.mul(x), r.mul(x), "basis product {i}, {j}");
            }
        }
    }

    #[test]
    fn folding_matches_interpolation_across_tile_boundaries() {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap();
        let mut rng = 0x91d7_bcb8_0352_5ba1;
        let values: Vec<_> = (0..16391).map(|_| prng_f128(&mut rng)).collect();
        for r in [F128::ZERO, F128::ONE, F128::basis(127), prng_f128(&mut rng)] {
            let complement = F128::ONE.xor(r);
            for n in [0, 1, 2, 8190, 8192, 8193, 8194, 16384, values.len()] {
                let input = &values[..n];
                let expected: Vec<_> = input
                    .chunks_exact(2)
                    .map(|v| complement.mul(v[0]).xor(r.mul(v[1])))
                    .collect();
                for parallel in [false, true] {
                    pool.install(|| {
                        let mut dst = vec![F128::ONE; n / 2];
                        fold_layer_into(&input[..2 * dst.len()], &mut dst, r, parallel);
                        assert_eq!(dst, expected);

                        let mut buf = input.to_vec();
                        fold_layer_prefix(&mut buf, r, parallel);
                        assert_eq!(&buf[..n / 2], expected);
                        if !parallel {
                            assert_eq!(&buf[n / 2..], &input[n / 2..]);
                        }
                        let mut v = input.to_vec();
                        fold_layer_in_place(&mut v, r, parallel);
                        assert_eq!(v, expected);
                    });
                }
            }
        }
    }

    #[test]
    fn compressed_linear_round_matches_folded_dot_product() {
        let mut rng = 0xA5A5_5A5A_DEAD_BEEFu64;
        for m in [1usize, 2, 5, 12, 15] {
            let n = 1usize << m;
            let a: Vec<F128> = (0..n).map(|_| prng_f128(&mut rng)).collect();
            let b: Vec<F128> = (0..n).map(|_| prng_f128(&mut rng)).collect();
            let [p0, p1, p2] = sum_linear_pairs(&a, &b, true);
            let claim_lin = a
                .iter()
                .zip(&b)
                .fold(F128::ZERO, |acc, (&x, &y)| acc.xor(x.mul(y)));
            assert_eq!(p1.xor(p2), claim_lin);

            let r = prng_f128(&mut rng);
            let mut a_f = vec![F128::ZERO; n >> 1];
            let mut b_f = vec![F128::ZERO; n >> 1];
            fold_layer_into(&a, &mut a_f, r, true);
            fold_layer_into(&b, &mut b_f, r, true);
            let next_dot = a_f
                .iter()
                .zip(&b_f)
                .fold(F128::ZERO, |acc, (&x, &y)| acc.xor(x.mul(y)));
            assert_eq!(evaluate_linear_round(claim_lin, p0, p2, r), next_dot);
        }
    }
}
