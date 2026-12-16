//! Algebra, streaming commitments and the packed binary constraint system for Epoch JoinSplit.

pub mod blinding;
mod codec;
pub mod commitment;
pub mod composition;
mod compression;
pub mod eq;
pub mod field;
mod frobenius;
pub mod inner;
pub mod outer;
mod phase_buffer;
pub mod r1cs;
pub mod sumcheck;
pub mod transcript;

pub use field::F128;

#[cfg(test)]
mod tests {
    use crate::eq::{
        accumulate_monomial_weights, eq_table, monomial_weights_scaled, split_eq_0inf,
    };
    use crate::field::{F128, GaloisTables, Gf64Reducer, PrecompGf64};

    #[test]
    fn test_field_galois_and_0inf_eq_identities() {
        let gt = GaloisTables::global();
        for j in 0..128 {
            for l in 0..128 {
                let tr = gt.tau[j].mul(F128::basis(l)).trace();
                assert_eq!(tr, if j == l { 1 } else { 0 });
            }
        }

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

        // Verify `(0, \infty)` `split_eq_0inf` matches Boolean `eq_table` bit-for-bit:
        let y_pt: Vec<F128> = (0..11)
            .map(|k| {
                F128::new(
                    (k as u64 + 3).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                    (k as u64 + 7).wrapping_mul(0xbf58_476d_1ce4_e5b9),
                )
            })
            .collect();
        let want_eq = eq_table(&y_pt);
        let (lo_bits, eq_lo, eq_hi) = split_eq_0inf(&y_pt);
        let lo_mask = (1usize << lo_bits) - 1;
        for (idx, &want) in want_eq.iter().enumerate() {
            assert_eq!(eq_hi[idx >> lo_bits].mul(eq_lo[idx & lo_mask]), want);
        }

        // Verify L1-tiled `accumulate_monomial_weights`:
        let w = F128::new(0x1234_5678, 0x9abc_def0);
        let mut dst = vec![F128::ZERO; 1 << y_pt.len()];
        accumulate_monomial_weights(&mut dst, &y_pt, w, false);
        assert_eq!(dst, monomial_weights_scaled(&y_pt, w));
    }

    #[test]
    fn test_gf8_tower_homomorphism() {
        use crate::field::gf8::{Gf8Tower, gf8_inv, gf8_mul};
        use crate::field::gf64_mul;

        let t8 = Gf8Tower::global();
        for a in 0..=255u8 {
            if a != 0 {
                assert_eq!(gf8_mul(a, gf8_inv(a)), 1);
            }
            for b in [0u8, 1, 2, 7, 63, 64, 129, 255] {
                assert_eq!(
                    t8.phi8[gf8_mul(a, b) as usize],
                    gf64_mul(t8.phi8[a as usize], t8.phi8[b as usize])
                );
            }
        }
    }
}
pub mod recovery;
