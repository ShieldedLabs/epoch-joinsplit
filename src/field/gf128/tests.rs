use super::*;

#[test]
fn carryless_products_and_reduction() {
    for i in 0..64 {
        for j in 0..64 {
            let (a, b) = (1u64 << i, 1u64 << j);
            assert_eq!(clmul64(a, b), clmul64_portable(a, b));
            assert_eq!(clmul64(a, b), 1u128 << (i + j));
        }
    }

    // Long division also covers bit 127, unreachable in a single product.
    for input in (0..128).map(|i| 1u128 << i).chain([u128::MAX]) {
        assert_eq!(reduce_monbijou_u128(input), long_division(input));
    }
}

fn long_division(mut r: u128) -> u64 {
    for i in (64..128).rev() {
        if r & (1u128 << i) != 0 {
            r ^= ((1u128 << 64) | 0x1b) << (i - 64);
        }
    }
    r as u64
}

#[cfg(target_arch = "aarch64")]
#[test]
fn parallel_reduction_all_spill_pairs() {
    let red = Gf64Reducer::new();
    let base = F128::new(0x5a5a_1234_8765_9abc, 0x0fed_bc98_7654_3210);
    for i in 0..16u128 {
        for j in 0..16u128 {
            let x = (i << 124) | 0x0fed_cba9_8765_4321_1234_5678_9abc_def0;
            let y = (j << 124) | 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
            let prod = UnredGf64 {
                pair: unsafe { [vreinterpretq_p64_p128(x), vreinterpretq_p64_p128(y)] },
            };
            let expected = F128::new(long_division(x), long_division(y));
            assert_eq!(red.reduce(prod), expected);
            assert_eq!(red.xor_reduce(base, prod), base.xor(expected));
        }
    }
}

#[test]
fn deferred_subfield_products() {
    let red = Gf64Reducer::new();
    let mut sum = PrecompGf64::new(0).mul_unred(F128::ONE);
    let mut expected = F128::ZERO;
    for i in 0..64 {
        let t = 1u64 << i;
        let pt = PrecompGf64::new(t);
        for j in 0..64 {
            let x = F128::new(1 << j, 1 << (63 - j));
            let product = F128::new(
                long_division(clmul64_portable(t, x.lo())),
                long_division(clmul64_portable(t, x.hi())),
            );
            assert_eq!(x.mul_gf64(t), product);
            sum = sum.add(pt.mul_unred(x));
            expected = expected.xor(product);
            assert_eq!(red.reduce(sum), expected);
            assert_eq!(red.xor_reduce(x, sum), x.xor(expected));
        }
    }
}

#[test]
fn tower_basis_products_and_sums() {
    let mul = |x, y| long_division(clmul64_portable(x, y));
    for i in 0..128 {
        for j in 0..128 {
            let x = F128::basis(i);
            let y = F128::basis(j);
            let (a, b, c, d) = (x.lo(), x.hi(), y.lo(), y.hi());
            let bd = mul(b, d);
            let expected = F128::new(mul(a, c) ^ bd, mul(a, d) ^ mul(b, c) ^ mul(bd, 2));
            assert_eq!(x.mul(y), expected, "basis product {i}, {j}");
            assert_eq!(x.xor(y), F128::new(a ^ c, b ^ d));
        }
    }
}

#[test]
fn deferred_dot_and_partitioned_updates() {
    // The first pair sets bit 126 of the high product. Shifting that bit
    // into bit 127 is part of the final tower reduction.
    let mut x = vec![F128::new(u64::MAX, 1 << 63)];
    let mut y = vec![F128::new(1, 1 << 63)];
    let mut seed = 0x3141_5926_5358_9793u64;
    for _ in 1..257 {
        x.push(crate::test_rng::prng_f128(&mut seed));
        y.push(crate::test_rng::prng_f128(&mut seed));
    }
    for n in [0, 1, 2, 7, 32, 63, 64, 257] {
        let (x, y) = (&x[..n], &y[..n]);
        let mut reference = F128::ZERO;
        for (&a, &b) in x.iter().zip(y) {
            reference = reference.xor(a.mul(b));
        }
        assert_eq!(dot(x, y), reference);
        for cut in [0, n / 2, n] {
            let mut left = UnredAcc::default();
            let mut right = UnredAcc::default();
            for i in 0..cut {
                left.mac(x[i], y[i]);
            }
            for i in cut..n {
                let (lo, hi) = (x[i].lo(), x[i].hi());
                right.mac_fixed(lo, hi, lo ^ hi, y[i].lo(), y[i].hi());
            }
            assert_eq!(left.add(right).reduce(), reference);
            assert_eq!(right.add(left).reduce(), reference);
            assert_eq!(left.add(left).reduce(), F128::ZERO);
        }
    }
}

#[test]
#[should_panic]
fn dot_rejects_unequal_lengths() {
    dot(&[F128::ONE], &[]);
}

#[test]
fn native_inverse_and_limb_order() {
    assert_eq!(gf64_inv(0), None);
    assert_eq!(F128::ZERO.inv(), None);
    let words = [0, 1, 2, 1 << 63, u64::MAX, 0x0123_4567_89ab_cdef];
    for a in words {
        if a != 0 {
            assert_eq!(gf64_mul(a, gf64_inv(a).unwrap()), 1);
        }
        for b in words {
            assert_eq!(clmul64(a, b), clmul64_portable(a, b));
            let x = F128::new(a, b);
            assert_eq!((x.lo(), x.hi()), (a, b));
            if a | b != 0 {
                assert_eq!(x.mul(x.inv().unwrap()), F128::ONE);
            }
        }
    }
}

#[test]
fn inversion_and_subfield_products_on_mixed_limbs() {
    let red = Gf64Reducer::new();
    for i in 1..32u64 {
        let x = F128::new(
            i.wrapping_mul(0x94d0_49bb_1331_11eb),
            i.wrapping_mul(0x2545_f491_4f6c_dd1d),
        );
        let inv_x = x.inv().unwrap();
        assert_eq!(x.mul(inv_x), F128::ONE);
        let t = i.wrapping_mul(0xd6e8_feb8_6659_fd93) ^ 0x55;
        assert_eq!(x.mul_gf64(t), x.mul(F128::from_gf64(t)));
        let pt = PrecompGf64::new(t);
        let y = F128::new(t ^ 0x1234, i ^ 0x9999);
        assert_eq!(red.xor_reduce(y, pt.mul_unred(x)), y.xor(x.mul_gf64(t)));
    }
}
