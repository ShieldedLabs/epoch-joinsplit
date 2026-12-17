//! Check the actual 63-message skip against direct evaluation on each packet.
use super::*;
use crate::eq::eq_table;

fn prng_u64(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn prng_f128(state: &mut u64) -> F128 {
    let lo = prng_u64(state);
    let hi = prng_u64(state);
    F128::new(lo, hi)
}

// Independent interpolation by the defining product, including coset hits.
fn direct_lanes(st: &SkipTables, z: F128) -> [F128; SKIP_LANES] {
    std::array::from_fn(|i| {
        let mut numerator = F128::ONE;
        let mut denominator = F128::ONE;
        for (j, &p) in st.pts_u7[..SKIP_LANES].iter().enumerate() {
            if i != j {
                numerator = numerator.mul(z.xor(p));
                denominator = denominator.mul(st.pts_u7[i].xor(p));
            }
        }
        numerator.mul(denominator.inv().unwrap())
    })
}

#[test]
fn test_tower_embedding_and_friendly_eq_alignment() {
    use crate::field::gf8::gf8_mul;
    use crate::field::gf64_mul;

    let st = SkipTables::global();

    // 1. Canonical root `alpha_8` satisfies `T^8 + T^4 + T^3 + T + 1 = 0` in `GF(2^64)`:
    let r = st.phi8[0x02];
    let r2 = gf64_mul(r, r);
    let r3 = gf64_mul(r2, r);
    let r4 = gf64_mul(r2, r2);
    let r8 = gf64_mul(r4, r4);
    assert_eq!(r8 ^ r4 ^ r3 ^ r ^ 1, 0);

    // 2. `phi_8 : GF(2^8) -> GF(2^64)` is an exact ring homomorphism:
    for a in 0..=255u8 {
        for b in (0..=255u8).step_by(7) {
            assert_eq!(
                st.phi8[gf8_mul(a, b) as usize],
                gf64_mul(st.phi8[a as usize], st.phi8[b as usize])
            );
        }
        assert_eq!(st.phi8[a as usize], st.conv64[0][a as usize]);
    }

    // 3. `EQ(y_friendly, inner) == d_friendly * alpha_8^a * X^b * Y^t` for all 128 inner indices:
    let eq_fr = eq_table(&friendly_eq_coords());
    assert_eq!(eq_fr.len(), BLOCK_PACKETS);
    for inner in 0..BLOCK_PACKETS {
        let a = inner & 7;
        let b = (inner >> 3) & 7;
        let t = inner >> 6;
        let gf64_part = st.conv64[b][1usize << a];
        let basis_elem = if t == 0 {
            F128::new(gf64_part, 0)
        } else {
            F128::new(0, gf64_part)
        };
        assert_eq!(eq_fr[inner], st.d_friendly.mul(basis_elem));
    }
}

#[test]
fn packed_skip_matches_direct_abc_evaluation() {
    let st = SkipTables::global();
    let mut rng = 0xCAFE_BABE_9876_5432u64;
    for bits in [0, 1, 4] {
        let blocks = 1 << bits;
        let n = blocks * BLOCK_PACKETS;
        let a: Vec<_> = (0..n).map(|_| prng_u64(&mut rng)).collect();
        let b: Vec<_> = (0..n)
            .map(|i| {
                let word = prng_u64(&mut rng);
                if bits == 1 { word & !a[i] } else { word }
            })
            .collect();
        let c: Vec<_> = (0..n).map(|i| a[i] & b[i]).collect();
        let y: Vec<_> = (0..bits).map(|_| prng_f128(&mut rng)).collect();
        let weights = scaled_outer_eq_table(&y);
        let coset = eval_abc_coset_blocks([&a, &b, &c], &weights, false);
        assert_eq!(coset, eval_abc_coset_blocks([&a, &b, &c], &weights, true));
        assert_eq!(
            coset.iter().copied().fold(F128::ZERO, F128::xor),
            F128::ZERO
        );
        let (ab, c_s) = kernel::run_abc_blocks_portable(&a, &b, &c, &weights, 0..blocks);
        let lifted = st.lde_s_to_coset_f128(&c_s);
        assert_eq!(coset, std::array::from_fn(|i| ab[i].xor(lifted[i])));

        let eq = eq_table(&full_packet_point(&y));
        for &z in &st.pts_u7[..SKIP_LANES] {
            assert!(is_in_skip_domain_s(z));
        }
        for z in [
            st.pts_u7[64],
            st.pts_u7[81],
            prng_f128(&mut rng),
            prng_f128(&mut rng),
        ] {
            assert!(!is_in_skip_domain_s(z));
            let (beta, _) = coset63_weights_and_lanes(z);
            let actual = beta
                .iter()
                .zip(&coset[1..])
                .fold(F128::ZERO, |v, (&w, &m)| v.xor(w.mul(m)));
            let lanes = direct_lanes(st, z);
            let eval = |mut word: u64| {
                let mut value = F128::ZERO;
                while word != 0 {
                    value = value.xor(lanes[word.trailing_zeros() as usize]);
                    word &= word - 1;
                }
                value
            };
            let expected = (0..n).fold(F128::ZERO, |v, i| {
                v.xor(eq[i].mul(eval(a[i]).mul(eval(b[i])).xor(eval(c[i]))))
            });
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn test_coset63_weights_match_lean_lane_skip_spec() {
    let st = SkipTables::global();

    // 1. Verify LSB bit-decomposition of `S[k] = pts_u7[k]` and `\Lambda[u] = pts_u7[65 + u]`:
    let alpha8_pows: [u64; 7] = std::array::from_fn(|j| st.phi8[1usize << j]);
    for k in 0..SKIP_LANES {
        let mut s_lsb = 0u64;
        for j in 0..SKIP_BITS {
            if ((k >> j) & 1) != 0 {
                s_lsb ^= alpha8_pows[j];
            }
        }
        assert_eq!(st.pts_u7[k], F128::new(s_lsb, 0));
    }
    let lambda_pts: [F128; SKIP_LANES - 1] = std::array::from_fn(|u| {
        let k = u + 1;
        let mut elem = alpha8_pows[6];
        for j in 0..SKIP_BITS {
            if ((k >> j) & 1) != 0 {
                elem ^= alpha8_pows[j];
            }
        }
        let pt = F128::new(elem, 0);
        assert_eq!(pt, st.pts_u7[SKIP_LANES + 1 + u]);
        pt
    });

    // Direct `LaneSkip.lean` textbook definition of `cosetBaryWeight(z, u)`:
    // `Z_S(z) * Z_S(\Lambda_u)^{-1} * \prod_{v != u} (z + \Lambda_v) * (\Lambda_u + \Lambda_v)^{-1}`.
    let vanish_s = |z: F128| -> F128 {
        (0..SKIP_LANES).fold(F128::ONE, |acc, k| acc.mul(z.xor(st.pts_u7[k])))
    };
    let direct_coset_weights = |z: F128| -> [F128; SKIP_LANES - 1] {
        let zs_z = vanish_s(z);
        std::array::from_fn(|u| {
            let lu = lambda_pts[u];
            let zs_lu_inv = vanish_s(lu).inv().unwrap();
            let mut num = F128::ONE;
            let mut den = F128::ONE;
            for (v, &lv) in lambda_pts.iter().enumerate() {
                if v != u {
                    num = num.mul(z.xor(lv));
                    den = den.mul(lu.xor(lv));
                }
            }
            zs_z.mul(zs_lu_inv).mul(num).mul(den.inv().unwrap())
        })
    };

    // 2. Audit random challenges `z \notin U_7`:
    let mut rng = 0x5A17_C0DE_1234_5678u64;
    for _ in 0..8 {
        let z = prng_f128(&mut rng);
        let (fast_beta, fast_lanes) = coset63_weights_and_lanes(z);
        assert_eq!(fast_beta, direct_coset_weights(z));
        assert_eq!(fast_lanes, direct_lanes(st, z));
    }

    // 3. Audit every point of `\Lambda` (`u = 0..63`) and the omitted coset origin `pts_u7[64]`:
    let (beta_origin, _) = coset63_weights_and_lanes(st.pts_u7[SKIP_LANES]);
    assert_eq!(beta_origin, [F128::ONE; SKIP_LANES - 1]);
    assert_eq!(beta_origin, direct_coset_weights(st.pts_u7[SKIP_LANES]));

    for (u, &lu) in lambda_pts.iter().enumerate() {
        let (beta_u, lanes) = coset63_weights_and_lanes(lu);
        assert_eq!(lanes, direct_lanes(st, lu));
        let expected: [F128; SKIP_LANES - 1] =
            std::array::from_fn(|v| if v == u { F128::ONE } else { F128::ZERO });
        assert_eq!(beta_u, expected);
        assert_eq!(beta_u, direct_coset_weights(lu));
    }
}
