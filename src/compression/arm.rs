//! The same seven rounds on one or two independent four-lane NEON states.
//! Each block supplies transposed message words. Grinding broadcasts
//! fixed input words and varies the nonce, while Merkle hashes stream blocks.

use super::{COLUMNS, DIAGONALS, IV};
use std::arch::aarch64::*;

pub(crate) type Lane = uint32x4_t;
pub(crate) type Cv = [Lane; 8];
pub(crate) type Block = [Lane; 16];

#[inline(always)]
pub(crate) unsafe fn state(cv: Cv, counter: [Lane; 2], flags: u32) -> Block {
    unsafe {
        let mut s = [vdupq_n_u32(0); 16];
        s[..8].copy_from_slice(&cv);
        s[8..12].copy_from_slice(&IV.map(|x| vdupq_n_u32(x))[..4]);
        s[12..14].copy_from_slice(&counter);
        s[14] = vdupq_n_u32(64);
        s[15] = vdupq_n_u32(flags);
        s
    }
}

#[inline(always)]
pub(crate) unsafe fn counters(first: u64, prefix: u64) -> [Lane; 2] {
    let c: [u64; 4] = std::array::from_fn(|i| prefix | (first + i as u64));
    unsafe {
        [
            vld1q_u32(c.map(|x| x as u32).as_ptr()),
            vld1q_u32(c.map(|x| (x >> 32) as u32).as_ptr()),
        ]
    }
}

const ROT8_BYTES: [u8; 16] = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];

#[inline(always)]
unsafe fn rotr16(x: uint32x4_t) -> uint32x4_t {
    unsafe { vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x))) }
}

#[inline(always)]
unsafe fn rotr8(x: uint32x4_t, r8: uint8x16_t) -> uint32x4_t {
    unsafe { vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(x), r8)) }
}

#[inline(always)]
unsafe fn rotr12(x: uint32x4_t) -> uint32x4_t {
    unsafe { vsriq_n_u32::<12>(vshlq_n_u32::<20>(x), x) }
}

#[inline(always)]
unsafe fn rotr7(x: uint32x4_t) -> uint32x4_t {
    unsafe { vsriq_n_u32::<7>(vshlq_n_u32::<25>(x), x) }
}

/// Interleave each operation of G across the independent groups. An entire
/// group at once serializes dependent instructions on the target processor.
#[inline(always)]
unsafe fn half<const N: usize>(
    states: &mut [Block; N],
    messages: &[Block; N],
    lanes: [[usize; 4]; 4],
    p: &[usize],
) {
    unsafe {
        let r8 = vld1q_u8(ROT8_BYTES.as_ptr());
        macro_rules! each {
            ($s:ident, $m:pat, $pins:pat => $op:expr) => {
                for i in 0..N {
                    let $s = &mut states[i];
                    let $m = &messages[i];
                    super::groups(lanes, |$pins| $op);
                }
            };
        }
        each!(s, m, [a, b, _, _] => s[a] = vaddq_u32(vaddq_u32(s[a], m[p[2 * a]]), s[b]));
        each!(s, _, [a, _, _, d] => s[d] = rotr16(veorq_u32(s[d], s[a])));
        each!(s, _, [_, _, c, d] => s[c] = vaddq_u32(s[c], s[d]));
        each!(s, _, [_, b, c, _] => s[b] = rotr12(veorq_u32(s[b], s[c])));
        each!(s, m, [a, b, _, _] => s[a] = vaddq_u32(vaddq_u32(s[a], m[p[2 * a + 1]]), s[b]));
        each!(s, _, [a, _, _, d] => s[d] = rotr8(veorq_u32(s[d], s[a]), r8));
        each!(s, _, [_, _, c, d] => s[c] = vaddq_u32(s[c], s[d]));
        each!(s, _, [_, b, c, _] => s[b] = rotr7(veorq_u32(s[b], s[c])));
    }
}

#[inline(always)]
pub(crate) unsafe fn rounds<const N: usize>(
    mut states: [Block; N],
    messages: &[Block; N],
) -> [Block; N] {
    unsafe {
        super::schedule(
            #[inline(always)]
            |p| {
                half(&mut states, messages, COLUMNS, &p[..8]);
                half(&mut states, messages, DIAGONALS, &p[8..]);
            },
        );
        states
    }
}

/// Check all 16 intermediate words, including those discarded by the callers.
#[test]
fn vector_rounds_match_scalar_lane_by_lane() {
    // A distinct input per lane catches swapped lanes and accidental broadcasts.
    let batch = |offset: u32| -> [uint32x4_t; 16] {
        std::array::from_fn(|i| {
            let words: [u32; 4] =
                std::array::from_fn(|j| (offset + (4 * i + j) as u32).wrapping_mul(0x9e3779b9));
            unsafe { vld1q_u32(words.as_ptr()) }
        })
    };
    let lane = |state: &[uint32x4_t; 16], j: usize| -> [u32; 16] {
        state.map(|v| {
            let mut words = [0; 4];
            unsafe { vst1q_u32(words.as_mut_ptr(), v) };
            words[j]
        })
    };
    let (a, b, ma, mb) = (batch(0), batch(64), batch(128), batch(192));
    let [single] = unsafe { rounds([a], &[ma]) };
    let [left, right] = unsafe { rounds([a, b], &[ma, mb]) };
    for (input, message, output) in [(&a, &ma, &single), (&a, &ma, &left), (&b, &mb, &right)] {
        for j in 0..4 {
            let mut expected = lane(input, j);
            for schedule in &super::MSG_SCHEDULE {
                super::round_scalar(&mut expected, &lane(message, j), schedule);
            }
            assert_eq!(lane(output, j), expected);
        }
    }
}
