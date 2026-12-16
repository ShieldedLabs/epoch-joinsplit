//! Eight nonces at a time. Only the high tag words have to leave the vector state.

use super::{FLAGS_FS_SQUEEZE, check_pow_words, compress_xof};
use crate::compression::{IV, arm::rounds8};
use std::arch::aarch64::*;

/// Scan `[start_nonce, start_nonce + count)` in 8-way interleaved NEON batches, returning
/// the smallest `nonce` passing `check_pow_words`.
#[inline(never)]
pub unsafe fn scan_pow_neon(
    cv: &[u32; 8],
    base_words: &[u32; 16],
    start_nonce: u64,
    count: u64,
    pow_bits: u32,
) -> Option<u64> {
    unsafe {
        let cv_v: [uint32x4_t; 8] = std::array::from_fn(|i| vdupq_n_u32(cv[i]));
        let iv0 = vdupq_n_u32(IV[0]);
        let iv1 = vdupq_n_u32(IV[1]);
        let iv2 = vdupq_n_u32(IV[2]);
        let iv3 = vdupq_n_u32(IV[3]);
        let z0 = vdupq_n_u32(0);
        let bl = vdupq_n_u32(64);
        let fl = vdupq_n_u32(FLAGS_FS_SQUEEZE);

        let mut ma: [uint32x4_t; 16] = std::array::from_fn(|i| vdupq_n_u32(base_words[i]));
        let mut mb = ma;

        let fast_hi_mask: u32 = if pow_bits <= 32 {
            !0u32 << (32 - pow_bits)
        } else {
            !0u32
        };
        let mask_v = vdupq_n_u32(fast_hi_mask);

        let mut off = 0u64;
        while off + 8 <= count {
            let base = start_nonce + off;
            let na_lo = [
                base as u32,
                (base + 1) as u32,
                (base + 2) as u32,
                (base + 3) as u32,
            ];
            let na_hi = [
                (base >> 32) as u32,
                ((base + 1) >> 32) as u32,
                ((base + 2) >> 32) as u32,
                ((base + 3) >> 32) as u32,
            ];
            let nb_lo = [
                (base + 4) as u32,
                (base + 5) as u32,
                (base + 6) as u32,
                (base + 7) as u32,
            ];
            let nb_hi = [
                ((base + 4) >> 32) as u32,
                ((base + 5) >> 32) as u32,
                ((base + 6) >> 32) as u32,
                ((base + 7) >> 32) as u32,
            ];
            ma[14] = vld1q_u32(na_lo.as_ptr());
            ma[15] = vld1q_u32(na_hi.as_ptr());
            mb[14] = vld1q_u32(nb_lo.as_ptr());
            mb[15] = vld1q_u32(nb_hi.as_ptr());

            let mut sa = [
                cv_v[0], cv_v[1], cv_v[2], cv_v[3], cv_v[4], cv_v[5], cv_v[6], cv_v[7], iv0, iv1,
                iv2, iv3, z0, z0, bl, fl,
            ];
            let mut sb = sa;

            rounds8(&mut sa, &mut sb, |i| ma[i], |i| mb[i]);

            let w15a = veorq_u32(sa[15], cv_v[7]);
            let w15b = veorq_u32(sb[15], cv_v[7]);
            let hita = vceqq_u32(vandq_u32(w15a, mask_v), z0);
            let hitb = vceqq_u32(vandq_u32(w15b, mask_v), z0);

            if vmaxvq_u32(vorrq_u32(hita, hitb)) != 0 {
                let w14a = veorq_u32(sa[14], cv_v[6]);
                let w14b = veorq_u32(sb[14], cv_v[6]);
                let mut arr14a = [0u32; 4];
                let mut arr15a = [0u32; 4];
                let mut arr14b = [0u32; 4];
                let mut arr15b = [0u32; 4];
                vst1q_u32(arr14a.as_mut_ptr(), w14a);
                vst1q_u32(arr15a.as_mut_ptr(), w15a);
                vst1q_u32(arr14b.as_mut_ptr(), w14b);
                vst1q_u32(arr15b.as_mut_ptr(), w15b);
                for lane in 0..4 {
                    if check_pow_words(arr14a[lane], arr15a[lane], pow_bits) {
                        return Some(base + lane as u64);
                    }
                }
                for lane in 0..4 {
                    if check_pow_words(arr14b[lane], arr15b[lane], pow_bits) {
                        return Some(base + 4 + lane as u64);
                    }
                }
            }
            off += 8;
        }

        let mut m = *base_words;
        while off < count {
            let n = start_nonce + off;
            m[14] = n as u32;
            m[15] = (n >> 32) as u32;
            let out = compress_xof(cv, &m, 0, 64, FLAGS_FS_SQUEEZE);
            if check_pow_words(out[14], out[15], pow_bits) {
                return Some(n);
            }
            off += 1;
        }
        None
    }
}
