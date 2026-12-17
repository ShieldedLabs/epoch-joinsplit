//! Accumulate repeated frame instances in six-bit buckets and retain the
//! transposed local profiles for the final word coefficients.
use super::Tile;
#[cfg(not(target_arch = "aarch64"))]
use super::algebra::subset_sum_6b_pairs;
use super::algebra::{FrobTables, tower_poly_mul};
use crate::field::F128;
#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;

#[cfg(target_arch = "aarch64")]
struct FactoredBucketsNeon {
    b6: Box<[[[uint64x2_t; 4]; 64]; 21]>,
    b2: [[uint64x2_t; 4]; 4],
}

#[cfg(target_arch = "aarch64")]
impl FactoredBucketsNeon {
    fn new() -> Self {
        let zero = unsafe { vdupq_n_u64(0) };
        Self {
            b6: Box::new([[[zero; 4]; 64]; 21]),
            b2: [[zero; 4]; 4],
        }
    }
}

#[cfg(target_arch = "aarch64")]
thread_local! {
    static TLS_FACTORED_BUCKETS: std::cell::RefCell<FactoredBucketsNeon> =
        std::cell::RefCell::new(FactoredBucketsNeon::new());
}

/// Prepare shared profiles for repeated frame instances.
pub(super) fn prepare_factored_slice(
    ft: &FrobTables,
    pair: impl Fn(usize, usize) -> F128,
    alpha: &[F128],
    chunk: &[Tile],
    out: &mut [Tile],
) -> [F128; 128] {
    let m_invs = alpha.len();
    debug_assert_eq!(chunk.len(), out.len());
    #[cfg(target_arch = "aarch64")]
    let len = chunk.len();
    let mut h_part = [F128::ZERO; 128];

    if m_invs < 24 {
        for (&(p, ref d_p), tile) in chunk.iter().zip(out) {
            let mut s_pa = [F128::ZERO; 128];
            for f in 0..m_invs {
                let w = pair(f, p);
                if w == F128::ZERO {
                    continue;
                }
                let af = alpha[f];
                let mut lo = af.lo();
                while lo != 0 {
                    let b = lo.trailing_zeros() as usize;
                    s_pa[b] = s_pa[b].xor(w);
                    lo &= lo - 1;
                }
                let mut hi = af.hi();
                while hi != 0 {
                    let b = hi.trailing_zeros() as usize;
                    s_pa[64 + b] = s_pa[64 + b].xor(w);
                    hi &= hi - 1;
                }
            }
            let h_loc = ft.dual_bit_columns(d_p);
            let prod = tower_poly_mul(&s_pa, &h_loc);
            for b in 0..128 {
                h_part[b] = h_part[b].xor(prod[b]);
            }
            *tile = (p, h_loc);
        }
        return h_part;
    }

    #[cfg(target_arch = "aarch64")]
    {
        let alpha_6b: Vec<_> = alpha
            .iter()
            .copied()
            .map(super::algebra::slice_6bit)
            .collect();
        TLS_FACTORED_BUCKETS.with(|cell| {
            let mut fb = cell.borrow_mut();
            let zero = unsafe { vdupq_n_u64(0) };
            let mut idx = 0usize;
            while idx < len {
                let cnt = (len - idx).min(4);
                unsafe {
                    let FactoredBucketsNeon { b6, b2 } = &mut *fb;
                    match cnt {
                        4 => {
                            let p0 = chunk[idx].0;
                            let p1 = chunk[idx + 1].0;
                            let p2 = chunk[idx + 2].0;
                            let p3 = chunk[idx + 3].0;
                            for (f, sl) in alpha_6b.iter().enumerate() {
                                let w0 = pair(f, p0).0;
                                let w1 = pair(f, p1).0;
                                let w2 = pair(f, p2).0;
                                let w3 = pair(f, p3).0;
                                for c in 0..21 {
                                    let e =
                                        b6.get_unchecked_mut(c).get_unchecked_mut(sl[c] as usize);
                                    e[0] = veorq_u64(e[0], w0);
                                    e[1] = veorq_u64(e[1], w1);
                                    e[2] = veorq_u64(e[2], w2);
                                    e[3] = veorq_u64(e[3], w3);
                                }
                                let e21 = b2.get_unchecked_mut((sl[21] & 3) as usize);
                                e21[0] = veorq_u64(e21[0], w0);
                                e21[1] = veorq_u64(e21[1], w1);
                                e21[2] = veorq_u64(e21[2], w2);
                                e21[3] = veorq_u64(e21[3], w3);
                            }
                        }
                        _ => {
                            for (f, sl) in alpha_6b.iter().enumerate() {
                                for sub in 0..cnt {
                                    let w = pair(f, chunk[idx + sub].0).0;
                                    for c in 0..21 {
                                        let e = b6
                                            .get_unchecked_mut(c)
                                            .get_unchecked_mut(sl[c] as usize);
                                        e[sub] = veorq_u64(e[sub], w);
                                    }
                                    let e21 = b2.get_unchecked_mut((sl[21] & 3) as usize);
                                    e21[sub] = veorq_u64(e21[sub], w);
                                }
                            }
                        }
                    }

                    // Fused single-pass read+clear into L1/register `low32` buffer + SOS butterfly:
                    let mut s_all = [[F128::ZERO; 128]; 4];
                    let mut low32 = [[zero; 4]; 32];
                    for (c, sl_b) in b6.iter_mut().enumerate() {
                        let mut s5 = [zero; 4];
                        for v in 0..32 {
                            let lo = sl_b[v];
                            let hi = sl_b[32 + v];
                            sl_b[v] = [zero; 4];
                            sl_b[32 + v] = [zero; 4];
                            for u in 0..4 {
                                s5[u] = veorq_u64(s5[u], hi[u]);
                                low32[v][u] = veorq_u64(lo[u], hi[u]);
                            }
                        }
                        let mut s4 = [zero; 4];
                        for v in 0..16 {
                            let hi = low32[16 + v];
                            for u in 0..4 {
                                s4[u] = veorq_u64(s4[u], hi[u]);
                                low32[v][u] = veorq_u64(low32[v][u], hi[u]);
                            }
                        }
                        let mut s3 = [zero; 4];
                        for v in 0..8 {
                            let hi = low32[8 + v];
                            for u in 0..4 {
                                s3[u] = veorq_u64(s3[u], hi[u]);
                                low32[v][u] = veorq_u64(low32[v][u], hi[u]);
                            }
                        }
                        let mut s2 = [zero; 4];
                        for v in 0..4 {
                            let hi = low32[4 + v];
                            for u in 0..4 {
                                s2[u] = veorq_u64(s2[u], hi[u]);
                                low32[v][u] = veorq_u64(low32[v][u], hi[u]);
                            }
                        }
                        let v1 = low32[1];
                        let v2 = low32[2];
                        let v3 = low32[3];

                        let base_bit = 6 * c;
                        for u in 0..cnt {
                            s_all[u][base_bit] = F128(veorq_u64(v1[u], v3[u]));
                            s_all[u][base_bit + 1] = F128(veorq_u64(v2[u], v3[u]));
                            s_all[u][base_bit + 2] = F128(s2[u]);
                            s_all[u][base_bit + 3] = F128(s3[u]);
                            s_all[u][base_bit + 4] = F128(s4[u]);
                            s_all[u][base_bit + 5] = F128(s5[u]);
                        }
                    }

                    let t1 = b2[1];
                    let t2 = b2[2];
                    let t3 = b2[3];
                    *b2 = [[zero; 4]; 4];
                    for u in 0..cnt {
                        s_all[u][126] = F128(veorq_u64(t1[u], t3[u]));
                        s_all[u][127] = F128(veorq_u64(t2[u], t3[u]));
                    }

                    for sub in 0..cnt {
                        let (p, ref d_p) = chunk[idx + sub];
                        let h_loc = ft.dual_bit_columns(d_p);
                        let prod = tower_poly_mul(&s_all[sub], &h_loc);
                        for b in 0..128 {
                            h_part[b] = h_part[b].xor(prod[b]);
                        }
                        out[idx + sub] = (p, h_loc);
                    }
                }
                idx += cnt;
            }
        });
    }

    #[cfg(not(target_arch = "aarch64"))]
    {
        for (&(p, ref d_p), tile) in chunk.iter().zip(out) {
            let s_pa = subset_sum_6b_pairs((0..m_invs).map(|f| (alpha[f], pair(f, p))));
            let h_loc = ft.dual_bit_columns(d_p);
            let prod = tower_poly_mul(&s_pa, &h_loc);
            for b in 0..128 {
                h_part[b] = h_part[b].xor(prod[b]);
            }
            *tile = (p, h_loc);
        }
    }

    h_part
}
