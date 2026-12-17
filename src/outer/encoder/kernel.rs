//! Fused subfield butterflies for Reed–Solomon.
use crate::field::{F128, Gf64Reducer, PrecompGf64};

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
    let pt = PrecompGf64::new(twiddle);
    let red = Gf64Reducer::new();
    for (x, y) in top.iter_mut().zip(bottom) {
        *x = red.xor_reduce(*x, pt.mul_unred(*y));
        *y = y.xor(*x);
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
    let [p, a, b] = [tp, ta, tb].map(PrecompGf64::new);
    // Share p*x2 across both outputs, reducing once for each sum.
    let step = |x0: F128, x1: F128, x2: F128, x3: F128| {
        let u1 = red.xor_reduce(x1, p.mul_unred(x3));
        let u3 = u1.xor(x3);
        let prod2 = p.mul_unred(x2);
        let o0 = red.xor_reduce(x0, prod2.add(a.mul_unred(u1)));
        let o2 = red.xor_reduce(x0.xor(x2), prod2.add(b.mul_unred(u3)));
        (o0, o0.xor(u1), o2, o2.xor(u3))
    };

    // Keep two independent butterflies in flight.
    let [(c0, rem0), (c1, rem1), (c2, rem2), (c3, rem3)] =
        [r0, r1, r2, r3].map(|r| r.as_chunks_mut::<2>());
    for (((q0, q1), q2), q3) in c0.iter_mut().zip(c1).zip(c2).zip(c3) {
        for i in 0..2 {
            (q0[i], q1[i], q2[i], q3[i]) = step(q0[i], q1[i], q2[i], q3[i]);
        }
    }
    for i in 0..rem0.len() {
        (rem0[i], rem1[i], rem2[i], rem3[i]) = step(rem0[i], rem1[i], rem2[i], rem3[i]);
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
