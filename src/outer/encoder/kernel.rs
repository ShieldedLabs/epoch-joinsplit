//! Fused subfield butterflies for Reed–Solomon.
use crate::field::{F128, Gf64Reducer, PrecompGf64};

#[inline(always)]
pub(super) fn butterfly_step(u: F128, v: F128, pt: PrecompGf64, red: Gf64Reducer) -> (F128, F128) {
    let nu = red.xor_reduce(u, pt.mul_unred(v));
    (nu, v.xor(nu))
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(super) fn radix4_step(
    x0: F128,
    x1: F128,
    x2: F128,
    x3: F128,
    tp: PrecompGf64,
    ta: PrecompGf64,
    tb: PrecompGf64,
    red: Gf64Reducer,
) -> (F128, F128, F128, F128) {
    let u1 = red.xor_reduce(x1, tp.mul_unred(x3));
    let u3 = u1.xor(x3);

    let prod2 = tp.mul_unred(x2);

    let o0 = red.xor_reduce(x0, prod2.add(ta.mul_unred(u1)));
    let o1 = o0.xor(u1);

    let o2 = red.xor_reduce(x0.xor(x2), prod2.add(tb.mul_unred(u3)));
    let o3 = o2.xor(u3);
    (o0, o1, o2, o3)
}

/// Fast slice XOR `dst[i] ^= src[i]`.
#[inline]
pub fn xor_slice_into(dst: &mut [F128], src: &[F128]) {
    assert_eq!(dst.len(), src.len());
    let (d_chunks, d_rem) = dst.as_chunks_mut::<4>();
    let (s_chunks, s_rem) = src.as_chunks::<4>();
    for (dc, sc) in d_chunks.iter_mut().zip(s_chunks) {
        dc[0] = dc[0].xor(sc[0]);
        dc[1] = dc[1].xor(sc[1]);
        dc[2] = dc[2].xor(sc[2]);
        dc[3] = dc[3].xor(sc[3]);
    }
    for (d, &s) in d_rem.iter_mut().zip(s_rem) {
        *d = d.xor(s);
    }
}

/// Single-layer butterfly: `top[i] ^= twiddle * bottom[i]; bottom[i] ^= top[i];` (`twiddle in GF(2^64)`).
#[inline]
pub fn butterfly(top: &mut [F128], bottom: &mut [F128], twiddle: u64) {
    assert_eq!(top.len(), bottom.len());
    if twiddle == 0 {
        xor_slice_into(bottom, top);
        return;
    }
    let pt = PrecompGf64::new(twiddle);
    let red = Gf64Reducer::new();
    let (t_chunks, t_rem) = top.as_chunks_mut::<4>();
    let (b_chunks, b_rem) = bottom.as_chunks_mut::<4>();
    for (tc, bc) in t_chunks.iter_mut().zip(b_chunks) {
        let (nt0, nb0) = butterfly_step(tc[0], bc[0], pt, red);
        let (nt1, nb1) = butterfly_step(tc[1], bc[1], pt, red);
        let (nt2, nb2) = butterfly_step(tc[2], bc[2], pt, red);
        let (nt3, nb3) = butterfly_step(tc[3], bc[3], pt, red);
        *tc = [nt0, nt1, nt2, nt3];
        *bc = [nb0, nb1, nb2, nb3];
    }
    for (t, b) in t_rem.iter_mut().zip(b_rem) {
        let (nt, nb) = butterfly_step(*t, *b, pt, red);
        *t = nt;
        *b = nb;
    }
}

/// Fused in-place 2-layer (Radix-4) butterfly on `(r0, r1, r2, r3)` with `GF(2^64)` twiddles `(tp, ta, tb)`.
#[inline]
pub fn two_layers_butterfly(
    r0: &mut [F128],
    r1: &mut [F128],
    r2: &mut [F128],
    r3: &mut [F128],
    tp: u64,
    ta: u64,
    tb: u64,
) {
    let len = r0.len();
    assert_eq!(r1.len(), len);
    assert_eq!(r2.len(), len);
    assert_eq!(r3.len(), len);

    let red = Gf64Reducer::new();
    let ta_v = PrecompGf64::new(ta);
    let tb_v = PrecompGf64::new(tb);

    if tp == 0 {
        for i in 0..len {
            let x0 = r0[i];
            let x1 = r1[i];
            let u2 = x0.xor(r2[i]);
            let u3 = x1.xor(r3[i]);
            let (o0, o1) = if ta == 0 {
                (x0, x0.xor(x1))
            } else {
                butterfly_step(x0, x1, ta_v, red)
            };
            let (o2, o3) = butterfly_step(u2, u3, tb_v, red);
            r0[i] = o0;
            r1[i] = o1;
            r2[i] = o2;
            r3[i] = o3;
        }
        return;
    }

    let tp_v = PrecompGf64::new(tp);
    let (c0, rem0) = r0.as_chunks_mut::<2>();
    let (c1, rem1) = r1.as_chunks_mut::<2>();
    let (c2, rem2) = r2.as_chunks_mut::<2>();
    let (c3, rem3) = r3.as_chunks_mut::<2>();

    for (((q0, q1), q2), q3) in c0.iter_mut().zip(c1).zip(c2).zip(c3) {
        let (o0a, o1a, o2a, o3a) = radix4_step(q0[0], q1[0], q2[0], q3[0], tp_v, ta_v, tb_v, red);
        let (o0b, o1b, o2b, o3b) = radix4_step(q0[1], q1[1], q2[1], q3[1], tp_v, ta_v, tb_v, red);
        *q0 = [o0a, o0b];
        *q1 = [o1a, o1b];
        *q2 = [o2a, o2b];
        *q3 = [o3a, o3b];
    }
    for i in 0..rem0.len() {
        let (o0, o1, o2, o3) =
            radix4_step(rem0[i], rem1[i], rem2[i], rem3[i], tp_v, ta_v, tb_v, red);
        rem0[i] = o0;
        rem1[i] = o1;
        rem2[i] = o2;
        rem3[i] = o3;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fused_matches_two_layers_including_zero_twiddles_and_tails() {
        let scalars = [0, 1, 1 << 63, 0xd6e8_feb8_6659_fd93];
        for len in 0..=9 {
            let input: [Vec<F128>; 4] = std::array::from_fn(|j| {
                (0..len)
                    .map(|i| {
                        let n = (4 * i + j + 1) as u64;
                        F128::new(n.wrapping_mul(0x94d0_49bb_1331_11eb), !n.rotate_left(37))
                    })
                    .collect()
            });
            for p in scalars {
                for a in scalars {
                    for b in scalars {
                        let mut want = input.clone();
                        let [x, y, z, w] = &mut want;
                        butterfly(x, z, p);
                        butterfly(y, w, p);
                        butterfly(x, y, a);
                        butterfly(z, w, b);
                        let mut got = input.clone();
                        let [x, y, z, w] = &mut got;
                        two_layers_butterfly(x, y, z, w, p, a, b);
                        assert_eq!(got, want, "len={len} p={p} a={a} b={b}");
                    }
                }
            }
        }
    }
}
