//! Eight consecutive nonces per batch. The caller handles a partial batch.
use super::{FLAGS_FS_SQUEEZE, check_pow_words};
use crate::compression::arm::{counters, rounds8, state};
use std::arch::aarch64::*;

#[inline(never)]
pub(super) fn scan_pow_neon(
    cv: &[u32; 8],
    base_words: &[u32; 16],
    start_nonce: u64,
    count: u64,
    pow_bits: u32,
) -> Option<u64> {
    unsafe {
        let zero = vdupq_n_u32(0);
        let cv = cv.map(|x| vdupq_n_u32(x));
        let initial = state(cv, [zero; 2], FLAGS_FS_SQUEEZE);
        let mut ma = base_words.map(|x| vdupq_n_u32(x));
        let mut mb = ma;
        let mask = vdupq_n_u32(u32::MAX << 32u32.saturating_sub(pow_bits));
        let hit = |word| vceqq_u32(vandq_u32(word, mask), zero);

        for batch in 0..count / 8 {
            let base = start_nonce + batch * 8;
            [ma[14], ma[15]] = counters(base, 0);
            [mb[14], mb[15]] = counters(base + 4, 0);
            let (mut a, mut b) = (initial, initial);
            rounds8(&mut a, &mut b, |i| ma[i], |i| mb[i]);

            let hi_a = veorq_u32(a[15], cv[7]);
            let hi_b = veorq_u32(b[15], cv[7]);
            if vmaxvq_u32(vorrq_u32(hit(hi_a), hit(hi_b))) != 0 {
                for (first, lo, hi) in [(base, a[14], hi_a), (base + 4, b[14], hi_b)] {
                    let mut lower = [0; 4];
                    let mut upper = [0; 4];
                    vst1q_u32(lower.as_mut_ptr(), veorq_u32(lo, cv[6]));
                    vst1q_u32(upper.as_mut_ptr(), hi);
                    for i in 0..4 {
                        if check_pow_words(lower[i], upper[i], pow_bits) {
                            return Some(first + i as u64);
                        }
                    }
                }
            }
        }
        None
    }
}
