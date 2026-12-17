//! R1CS-agnostic 7-round Frobenius switching algebra, Karatsuba `K[U, V]` polynomial
//! convolution (`tower_poly_mul`, `tower_poly_mul_adj`), and 6-bit M4R subset sums.

use crate::field::{F128, GaloisTables, UnredAcc, apply_byte_table, fill_byte_table};

pub type FrobTables = GaloisTables;

/// Apply the 7-round public Frobenius switching map `L_rho(x)` (`m = 64, 32, 16, 8, 4, 2, 1`).
#[cfg(test)]
pub fn apply_switch_map(ft: &GaloisTables, rho: &[F128; 7], mut s: F128) -> F128 {
    for (idx, &m) in [64usize, 32, 16, 8, 4, 2, 1].iter().enumerate() {
        let conj = ft.frob_inv(s, m);
        s = s.xor(rho[idx].mul(conj));
    }
    s
}

/// Images of the word basis under the seven-round switch.
pub fn switch_basis(ft: &GaloisTables, rho: &[F128; 7]) -> [F128; 128] {
    // All 128 inputs use the same inverse Frobenius at each round.
    // Build its byte table once and reuse the scratch for the next round.
    let mut image = ft.frob_e[0];
    let mut table = Box::new([[F128::ZERO; 256]; 16]);
    let mut round = 0;
    while round < 7 {
        let width = 1usize << (6 - round);
        fill_byte_table(&ft.frob_inv_e[width], &mut table);
        let r = rho[round];
        let mut j = 0;
        while j < 128 {
            let x = image[j];
            image[j] = x.xor(r.mul(apply_byte_table(&table, x)));
            j += 1;
        }
        round += 1;
    }
    image
}

#[inline(always)]
fn times4_unred(a: &[F128], b: &[F128], out: &mut [UnredAcc]) {
    // Every product starts with a zeroed output buffer.
    let mut i = 0;
    while i < 4 {
        let ai = a[i];
        let mut j = 0;
        while j < 4 {
            out[i + j].mac(ai, b[j]);
            j += 1;
        }
        i += 1;
    }
}

#[inline(always)]
fn halves<const H: usize>(a: &[F128]) -> [F128; H] {
    std::array::from_fn(|i| a[i].xor(a[H + i]))
}

// Recover the cross term before overwriting the overlapping middle.
#[inline(always)]
fn combine<const N: usize>(mid: &mut [UnredAcc; N], out: &mut [UnredAcc]) {
    let mut i = 0;
    while i < N {
        mid[i] = mid[i].add(out[i].add(out[N + i]));
        i += 1;
    }
    i = 0;
    while i < N {
        out[N / 2 + i] = out[N / 2 + i].add(mid[i]);
        i += 1;
    }
}

macro_rules! karatsuba_unred {
    ($name:ident, $h:literal, $sub:ident) => {
        fn $name(a: &[F128], b: &[F128], out: &mut [UnredAcc]) {
            const H: usize = $h;
            let mut mid = [UnredAcc::default(); 2 * H];
            $sub(&halves::<H>(a), &halves::<H>(b), &mut mid);
            $sub(&a[..H], &b[..H], &mut out[..2 * H]);
            $sub(&a[H..], &b[H..], &mut out[2 * H..]);
            combine(&mut mid, out);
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
    let mut i = 127;
    while i > 64 {
        i -= 1;
        let v = red[i];
        red[i - 64] = red[i - 64].xor(v);
        red[i - 64 + 1] = red[i - 64 + 1].xor(v);
        red[i - 64 + 3] = red[i - 64 + 3].xor(v);
        red[i - 64 + 4] = red[i - 64 + 4].xor(v);
    }
    std::array::from_fn(|j| red[j])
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
    // The three nonconstant low terms of X^64 + X^4 + X^3 + X + 1.
    b[0] = b[0].xor(r[0]).xor(r[2]).xor(r[3]);
    b[1] = b[1].xor(r[1]).xor(r[2]);
    b[2] = b[2].xor(r[0]).xor(r[1]);
    b[3] = b[3].xor(r[0]);
    b
}

#[inline]
fn decode64(mut b: [F128; 64]) -> [F128; 64] {
    b.reverse();
    b[60] = b[60].xor(b[0]);
    b[61] = b[61].xor(b[0]).xor(b[1]);
    b[62] = b[62].xor(b[1]).xor(b[2]);
    b[63] = b[63].xor(b[0]).xor(b[2]).xor(b[3]);
    b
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
        let mut u = 0;
        while u < 64 {
            out[u] = q00[u].xor(q11[u]);
            let qmid = qmid_raw[u].xor(q00[u]).xor(q11[u]);
            let shift_q11 = if u < 63 {
                q11[u + 1]
            } else {
                q11[0].xor(q11[1]).xor(q11[3]).xor(q11[4])
            };
            out[64 + u] = qmid.xor(shift_q11);
            u += 1;
        }
        out
    }
}

#[inline(always)]
pub fn slice_6bit(a: F128) -> [u8; 22] {
    let bits = (a.lo() as u128) | ((a.hi() as u128) << 64);
    std::array::from_fn(|c| ((bits >> (6 * c)) & 0x3f) as u8)
}

/// In-place butterfly SOS reduction of 64 6-bit M4R buckets into `[s_0, s_1, s_2, s_3, s_4, s_5]`
/// (`60` bucket loads + `122` XORs instead of `192` loads + `186` XORs).
#[inline(always)]
pub fn reduce_6bit_buckets(b: &mut [F128; 64]) -> [F128; 6] {
    let mut s5 = F128::ZERO;
    for v in 0..32 {
        let hi = b[32 + v];
        s5 = s5.xor(hi);
        b[v] = b[v].xor(hi);
    }
    let mut s4 = F128::ZERO;
    for v in 0..16 {
        let hi = b[16 + v];
        s4 = s4.xor(hi);
        b[v] = b[v].xor(hi);
    }
    let mut s3 = F128::ZERO;
    for v in 0..8 {
        let hi = b[8 + v];
        s3 = s3.xor(hi);
        b[v] = b[v].xor(hi);
    }
    let mut s2 = F128::ZERO;
    for v in 0..4 {
        let hi = b[4 + v];
        s2 = s2.xor(hi);
        b[v] = b[v].xor(hi);
    }
    let s1 = b[2].xor(b[3]);
    let s0 = b[1].xor(b[3]);
    [s0, s1, s2, s3, s4, s5]
}

/// Zero-allocation 6-bit M4R subset sum over an exact-size `(weight, word)` iterator.
pub fn subset_sum_6b_pairs<I>(pairs: I) -> [F128; 128]
where
    I: ExactSizeIterator<Item = (F128, F128)>,
{
    let small = pairs.len() < 24;
    subset_sum_pairs(pairs, small)
}

pub(crate) fn subset_sum_pairs(
    pairs: impl Iterator<Item = (F128, F128)>,
    small: bool,
) -> [F128; 128] {
    let mut s_b = [F128::ZERO; 128];
    if small {
        for (wt, wd) in pairs {
            if wd == F128::ZERO {
                continue;
            }
            let mut lo = wt.lo();
            while lo != 0 {
                let b = lo.trailing_zeros() as usize;
                s_b[b] = s_b[b].xor(wd);
                lo &= lo - 1;
            }
            let mut hi = wt.hi();
            while hi != 0 {
                let b = hi.trailing_zeros() as usize;
                s_b[64 + b] = s_b[64 + b].xor(wd);
                hi &= hi - 1;
            }
        }
        return s_b;
    }

    let mut buckets = [[F128::ZERO; 64]; 21];
    let mut top2 = [F128::ZERO; 4];
    for (wt, wd) in pairs {
        if wd == F128::ZERO {
            continue;
        }
        let sl = slice_6bit(wt);
        for c in 0..21 {
            let v = sl[c] as usize;
            buckets[c][v] = buckets[c][v].xor(wd);
        }
        top2[(sl[21] & 3) as usize] = top2[(sl[21] & 3) as usize].xor(wd);
    }
    for (c, b_slice) in buckets.iter_mut().enumerate() {
        let bits = reduce_6bit_buckets(b_slice);
        s_b[6 * c..6 * c + 6].copy_from_slice(&bits);
    }
    s_b[126] = top2[1].xor(top2[3]);
    s_b[127] = top2[2].xor(top2[3]);
    s_b
}

// ============================================================================
// 7-Round Carried-Slot-`(s - 1)` Frobenius Switch
// ============================================================================

/// Pure `OnceLock`-free inverse Frobenius power `\phi^{-k}(v) = v^{2^{(128 - k) \bmod 128}}`.
#[inline]
pub fn frob_inv_direct(v: F128, k: usize) -> F128 {
    let steps = (128 - (k & 127)) & 127;
    let mut x = v;
    let mut i = 0usize;
    while i < steps {
        x = x.sq();
        i += 1;
    }
    x
}

/// Compute the 7 quadratic offset weights `b_i(rho)` (`i = 0..7`, `s_i = 64 >> i`)
/// satisfying `v_final = v_bit ^ \sum_{i=0}^6 (rho[i] * t[i] ^ b[i] * t[i]^2)`.
#[inline]
pub fn frobenius_sq_weights(rho: &[F128; 7]) -> [F128; 7] {
    let mut b = [F128::ZERO; 7];
    b[6] = F128::ONE;
    let mut i = 6usize;
    while i > 0 {
        let s_i = 64usize >> i;
        // `\phi^{-s_i}(rho[i])^2 == \phi^{-(s_i - 1)}(rho[i])`:
        b[i - 1] = b[i].mul(frob_inv_direct(rho[i], s_i - 1));
        i -= 1;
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
    let mut i = 0usize;
    while i < 7 {
        out = out.xor(rho[i].mul(t_msgs[i])).xor(b[i].mul(t_msgs[i].sq()));
        i += 1;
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
