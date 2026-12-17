//! Accumulate repeated frame instances in six-bit buckets and retain the
//! transposed local profiles for the final word coefficients.
use super::Tile;
use super::algebra::{FrobTables, subset_sum_6b_pairs, tower_poly_mul};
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
    chunk: &mut [Tile],
) -> [F128; 128] {
    let mut h_part = [F128::ZERO; 128];
    // Only the transposed columns are needed after this point. Keep them
    // in the original tile until the switching challenges are available.
    let mut accumulate = |tile: &mut Tile, sums: &[F128; 128]| {
        tile.1 = ft.dual_bit_columns(&tile.1);
        h_part = super::xor_columns(h_part, tower_poly_mul(sums, &tile.1));
    };

    #[cfg(target_arch = "aarch64")]
    if alpha.len() >= 24 {
        let len = chunk.len();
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
                        accumulate(&mut chunk[idx + sub], &s_all[sub]);
                    }
                }
                idx += cnt;
            }
        });
        return h_part;
    }

    for tile in chunk {
        let p = tile.0;
        let sums = subset_sum_6b_pairs(alpha.iter().enumerate().map(|(f, &a)| (a, pair(f, p))));
        accumulate(tile, &sums);
    }
    h_part
}
