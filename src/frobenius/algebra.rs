//! R1CS-agnostic 7-round Frobenius switching algebra, Karatsuba `K[U, V]` polynomial
//! convolution (`tower_poly_mul`, `tower_poly_mul_adj`), and 6-bit M4R subset sums.

use crate::field::{F128, GaloisTables, UnredAcc};

pub type FrobTables = GaloisTables;

/// Apply the 7-round public Frobenius switching map `L_rho(x)` (`m = 64, 32, 16, 8, 4, 2, 1`).
pub fn apply_switch_map(ft: &GaloisTables, rho: &[F128; 7], mut s: F128) -> F128 {
    for (idx, &m) in [64usize, 32, 16, 8, 4, 2, 1].iter().enumerate() {
        let conj = ft.frob_inv(s, m);
        s = s.xor(rho[idx].mul(conj));
    }
    s
}

/// Images of the word basis under the seven-round switch.
pub fn switch_basis(ft: &GaloisTables, rho: &[F128; 7]) -> [F128; 128] {
    std::array::from_fn(|b| apply_switch_map(ft, rho, F128::basis(b)))
}

#[inline(always)]
fn times4_unred(a: &[F128], b: &[F128], out: &mut [UnredAcc]) {
    for x in out.iter_mut().take(8) {
        *x = UnredAcc::default();
    }
    for i in 0..4 {
        let ai = a[i];
        for j in 0..4 {
            out[i + j].mac(ai, b[j]);
        }
    }
}

macro_rules! karatsuba_unred {
    ($name:ident, $h:literal, $sub:ident) => {
        fn $name(a: &[F128], b: &[F128], out: &mut [UnredAcc]) {
            const H: usize = $h;
            let xa: [F128; H] = std::array::from_fn(|i| a[i].xor(a[H + i]));
            let xb: [F128; H] = std::array::from_fn(|i| b[i].xor(b[H + i]));
            let mut mid = [UnredAcc::default(); 2 * H];
            $sub(&xa, &xb, &mut mid);
            $sub(&a[..H], &b[..H], &mut out[..2 * H]);
            $sub(&a[H..], &b[H..], &mut out[2 * H..]);
            for i in 0..2 * H {
                mid[i] = mid[i].add(out[i].add(out[2 * H + i]));
            }
            for i in 0..2 * H {
                out[H + i] = out[H + i].add(mid[i]);
            }
        }
    };
}

karatsuba_unred!(times8_unred, 4, times4_unred);
karatsuba_unred!(times16_unred, 8, times8_unred);
karatsuba_unred!(times32_unred, 16, times16_unred);
karatsuba_unred!(times64_unred, 32, times32_unred);

#[inline]
pub fn poly64_mul(a: &[F128; 64], b: &[F128; 64]) -> [F128; 64] {
    let mut wide = [UnredAcc::default(); 128];
    times64_unred(a, b, &mut wide);
    let mut red: [F128; 128] = std::array::from_fn(|i| wide[i].reduce());
    for i in (64..127).rev() {
        let v = red[i];
        red[i - 64] = red[i - 64].xor(v);
        red[i - 64 + 1] = red[i - 64 + 1].xor(v);
        red[i - 64 + 3] = red[i - 64 + 3].xor(v);
        red[i - 64 + 4] = red[i - 64 + 4].xor(v);
    }
    red[..64].try_into().unwrap()
}

#[inline]
fn poly64_mul_u(a: &[F128; 64]) -> [F128; 64] {
    let mut out = [F128::ZERO; 64];
    out[1..64].copy_from_slice(&a[0..63]);
    let top = a[63];
    out[0] = out[0].xor(top);
    out[1] = out[1].xor(top);
    out[3] = out[3].xor(top);
    out[4] = out[4].xor(top);
    out
}

#[inline]
pub fn tower_poly_mul(a: &[F128; 128], b: &[F128; 128]) -> [F128; 128] {
    {
        let a0: &[F128; 64] = a[0..64].try_into().unwrap();
        let a1: &[F128; 64] = a[64..128].try_into().unwrap();
        let b0: &[F128; 64] = b[0..64].try_into().unwrap();
        let b1: &[F128; 64] = b[64..128].try_into().unwrap();
        let a01: [F128; 64] = std::array::from_fn(|i| a0[i].xor(a1[i]));
        let b01: [F128; 64] = std::array::from_fn(|i| b0[i].xor(b1[i]));
        let p00 = poly64_mul(a0, b0);
        let p11 = poly64_mul(a1, b1);
        let pmid = poly64_mul(&a01, &b01);
        let up11 = poly64_mul_u(&p11);
        let mut out = [F128::ZERO; 128];
        for i in 0..64 {
            out[i] = p00[i].xor(p11[i]);
            out[64 + i] = pmid[i].xor(p00[i]).xor(p11[i]).xor(up11[i]);
        }
        out
    }
}

pub struct EncodedOmega {
    e0: [F128; 64],
    e1: [F128; 64],
    e01: [F128; 64],
}

#[inline]
pub fn encode64(r: &[F128; 64]) -> [F128; 64] {
    let mut b = *r;
    b.reverse();
    for k in [1usize, 3, 4] {
        for i in 0..k {
            b[k - 1 - i] = b[k - 1 - i].xor(r[i]);
        }
    }
    b
}

#[inline]
fn decode64(b: [F128; 64]) -> [F128; 64] {
    let mut r = b;
    r.reverse();
    for k in [1usize, 3, 4] {
        for i in 0..k {
            r[64 - k + i] = r[64 - k + i].xor(b[63 - i]);
        }
    }
    r
}

#[inline]
pub fn encode_omega(omega: &[F128; 128]) -> EncodedOmega {
    {
        let e0 = encode64(omega[0..64].try_into().unwrap());
        let e1 = encode64(omega[64..128].try_into().unwrap());
        let e01: [F128; 64] = std::array::from_fn(|i| e0[i].xor(e1[i]));
        EncodedOmega { e0, e1, e01 }
    }
}

#[inline]
pub fn tower_poly_mul_adj(h: &[F128; 128], enc: &EncodedOmega) -> [F128; 128] {
    {
        let h0: &[F128; 64] = h[0..64].try_into().unwrap();
        let h1: &[F128; 64] = h[64..128].try_into().unwrap();
        let h01: [F128; 64] = std::array::from_fn(|i| h0[i].xor(h1[i]));
        let q00 = decode64(poly64_mul(h0, &enc.e0));
        let q11 = decode64(poly64_mul(h1, &enc.e1));
        let qmid_raw = decode64(poly64_mul(&h01, &enc.e01));
        let mut out = [F128::ZERO; 128];
        for u in 0..64 {
            out[u] = q00[u].xor(q11[u]);
            let qmid = qmid_raw[u].xor(q00[u]).xor(q11[u]);
            let shift_q11 = if u < 63 {
                q11[u + 1]
            } else {
                q11[0].xor(q11[1]).xor(q11[3]).xor(q11[4])
            };
            out[64 + u] = qmid.xor(shift_q11);
        }
        out
    }
}

/// For each bit b, sum the words whose scale has bit b set. A batch
/// shares its scale across N words (four adjacent profiles, or one channel).
pub(super) fn bit_sums<const N: usize>(
    pairs: impl ExactSizeIterator<Item = (F128, [F128; N])>,
) -> [[F128; 128]; N] {
    let mut sums = [[F128::ZERO; 128]; N];
    let bits = |a: F128| u128::from(a.lo()) | (u128::from(a.hi()) << 64);
    if pairs.len() < 24 {
        for (scale, words) in pairs {
            let mut mask = bits(scale);
            while mask != 0 {
                let b = mask.trailing_zeros() as usize;
                for i in 0..N {
                    sums[i][b] = sums[i][b].xor(words[i]);
                }
                mask &= mask - 1;
            }
        }
        return sums;
    }

    // Index each group of six bits once. The last group uses only two.
    let mut buckets = [[[F128::ZERO; N]; 64]; 128usize.div_ceil(6)];
    for (scale, words) in pairs {
        let mut mask = bits(scale);
        for group in &mut buckets {
            let slot = &mut group[(mask & 63) as usize];
            for i in 0..N {
                slot[i] = slot[i].xor(words[i]);
            }
            mask >>= 6;
        }
    }

    // The upper half sums to the result for the highest remaining bit.
    // Fold it into the lower half to discard that bit and repeat.
    for (group, slots) in buckets.iter_mut().enumerate() {
        let start = 6 * group;
        for bit in (0..6.min(128 - start)).rev() {
            let half = 1 << bit;
            let mut total = [F128::ZERO; N];
            for j in 0..half {
                let upper = slots[half + j];
                for i in 0..N {
                    total[i] = total[i].xor(upper[i]);
                    slots[j][i] = slots[j][i].xor(upper[i]);
                }
            }
            for i in 0..N {
                sums[i][start + bit] = total[i];
            }
        }
    }
    sums
}

// ============================================================================
// 7-Round Carried-Slot-`(s - 1)` Frobenius Switch
// ============================================================================

/// Pure `OnceLock`-free inverse Frobenius power `\phi^{-k}(v) = v^{2^{(128 - k) \bmod 128}}`.
#[inline]
pub fn frob_inv_direct(v: F128, k: usize) -> F128 {
    let steps = (128 - (k & 127)) & 127;
    (0..steps).fold(v, |x, _| x.sq())
}

/// Compute the 7 quadratic offset weights `b_i(rho)` (`i = 0..7`, `s_i = 64 >> i`)
/// satisfying `v_final = v_bit ^ \sum_{i=0}^6 (rho[i] * t[i] ^ b[i] * t[i]^2)`.
#[inline]
pub fn frobenius_sq_weights(rho: &[F128; 7]) -> [F128; 7] {
    let mut b = [F128::ZERO; 7];
    b[6] = F128::ONE;
    for i in (1..7).rev() {
        let s_i = 64usize >> i;
        // `\phi^{-s_i}(rho[i])^2 == \phi^{-(s_i - 1)}(rho[i])`:
        b[i - 1] = b[i].mul(frob_inv_direct(rho[i], s_i - 1));
    }
    b
}

/// Closed-form degree-2 exit target scalar `v_final(v_bit, rho, t)` after 7 Frobenius rounds.
#[inline]
pub fn replay_frobenius_target(
    v_bit: F128,
    rho: &[F128; 7],
    t_msgs: &[F128; 7],
) -> (F128, [F128; 7]) {
    let b = frobenius_sq_weights(rho);
    let mut out = v_bit;
    for i in 0..7 {
        out = out.xor(rho[i].mul(t_msgs[i])).xor(b[i].mul(t_msgs[i].sq()));
    }
    (out, b)
}

/// Run the 7-round carried-slot-`(s - 1)` Frobenius prover loop on `u_init[0..128]` and `v_bit`.
///
/// Calls `round_io(round_idx, t_honest)` (`round_idx in 0..7`, `s = 64 >> round_idx`) to emit
/// `t_honest` (or `t_honest ^ pad` when OTP-masked!) and receive `rho[round_idx]`, while updating
/// the prover's internal `(u_cur, c_cur)` along `t_honest`.
/// Returns the challenges and unmasked final target.
pub fn prove_frobenius_rounds(
    ft: &GaloisTables,
    u_init: &[F128; 128],
    v_bit: F128,
    mut round_io: impl FnMut(usize, F128) -> F128,
) -> ([F128; 7], F128) {
    let mut u_cur = *u_init;
    let mut c_cur = [F128::ZERO; 128];
    c_cur[0] = v_bit;

    let mut t_msgs = [F128::ZERO; 7];
    let mut rho = [F128::ZERO; 7];

    for i in 0..7usize {
        let s = 64usize >> i;
        let mut t_i = F128::ZERO;
        for j in 0..s {
            t_i = t_i.xor(ft.frob(u_cur[s + j].xor(c_cur[s + j]), j));
        }
        t_msgs[i] = t_i;
        let rho_i = round_io(i, t_i);
        rho[i] = rho_i;

        for j in 0..s {
            let r_conj = ft.frob_inv(rho_i, j);
            u_cur[j] = u_cur[j].xor(r_conj.mul(u_cur[s + j]));
            c_cur[j] = c_cur[j].xor(r_conj.mul(c_cur[s + j]));
        }
        c_cur[0] = c_cur[0].xor(rho_i.mul(t_i));
        c_cur[s - 1] = c_cur[s - 1].xor(t_i.sq());
    }

    debug_assert_eq!(u_cur[0], c_cur[0]);
    debug_assert_eq!(c_cur[0], replay_frobenius_target(v_bit, &rho, &t_msgs).0);
    (rho, c_cur[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bit_sums_match_direct_selection() {
        for n in [0, 1, 23, 24, 129] {
            let pairs = (0..n).map(|i| {
                let a = (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15);
                (
                    F128::new(a, a.rotate_left(17)),
                    std::array::from_fn::<_, 4, _>(|j| F128::basis((i + j) % 128)),
                )
            });
            let sums = bit_sums(pairs.clone());
            for bit in 0..128 {
                let mut expected = [F128::ZERO; 4];
                for (a, words) in pairs.clone() {
                    let limb = if bit < 64 { a.lo() } else { a.hi() };
                    if limb >> (bit % 64) & 1 == 1 {
                        for j in 0..4 {
                            expected[j] = expected[j].xor(words[j]);
                        }
                    }
                }
                assert_eq!(sums.each_ref().map(|s| s[bit]), expected);
            }
        }
    }

    #[test]
    fn frob_inv_direct_matches_galois_tables() {
        let gt = GaloisTables::global();
        for s in 0..8u64 {
            let v = F128::new(
                (s + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                (s + 5).wrapping_mul(0xbf58_476d_1ce4_e5b9),
            );
            for k in 0..=128 {
                assert_eq!(frob_inv_direct(v, k), gt.frob_inv(v, k));
            }
        }
    }
}
