//! The same seven rounds on one or two independent four-lane NEON states.
//! Each load function supplies a transposed message word. Grinding broadcasts
//! fixed input words and varies the nonce, while Merkle hashes stream blocks.

use super::{IV, MSG_SCHEDULE};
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

// Expand a line of four parallel G functions for every active batch before
// starting the next line. The two batches have independent dependency chains.
macro_rules! half_round {
    ([$(($s:ident, $m:ident)),+], $r8:ident, $perm:ident, $base:literal,
     [$b0:literal,$b1:literal,$b2:literal,$b3:literal],
     [$c0:literal,$c1:literal,$c2:literal,$c3:literal],
     [$d0:literal,$d1:literal,$d2:literal,$d3:literal]) => {{
        $(
            $s[0] = vaddq_u32(vaddq_u32($s[0], $m($perm[$base])), $s[$b0]);
            $s[1] = vaddq_u32(vaddq_u32($s[1], $m($perm[$base + 2])), $s[$b1]);
            $s[2] = vaddq_u32(vaddq_u32($s[2], $m($perm[$base + 4])), $s[$b2]);
            $s[3] = vaddq_u32(vaddq_u32($s[3], $m($perm[$base + 6])), $s[$b3]);
        )+
        $(
            $s[$d0] = rotr16(veorq_u32($s[$d0], $s[0]));
            $s[$d1] = rotr16(veorq_u32($s[$d1], $s[1]));
            $s[$d2] = rotr16(veorq_u32($s[$d2], $s[2]));
            $s[$d3] = rotr16(veorq_u32($s[$d3], $s[3]));
        )+
        $(
            $s[$c0] = vaddq_u32($s[$c0], $s[$d0]);
            $s[$c1] = vaddq_u32($s[$c1], $s[$d1]);
            $s[$c2] = vaddq_u32($s[$c2], $s[$d2]);
            $s[$c3] = vaddq_u32($s[$c3], $s[$d3]);
        )+
        $(
            $s[$b0] = rotr12(veorq_u32($s[$b0], $s[$c0]));
            $s[$b1] = rotr12(veorq_u32($s[$b1], $s[$c1]));
            $s[$b2] = rotr12(veorq_u32($s[$b2], $s[$c2]));
            $s[$b3] = rotr12(veorq_u32($s[$b3], $s[$c3]));
        )+
        $(
            $s[0] = vaddq_u32(vaddq_u32($s[0], $m($perm[$base + 1])), $s[$b0]);
            $s[1] = vaddq_u32(vaddq_u32($s[1], $m($perm[$base + 3])), $s[$b1]);
            $s[2] = vaddq_u32(vaddq_u32($s[2], $m($perm[$base + 5])), $s[$b2]);
            $s[3] = vaddq_u32(vaddq_u32($s[3], $m($perm[$base + 7])), $s[$b3]);
        )+
        $(
            $s[$d0] = rotr8(veorq_u32($s[$d0], $s[0]), $r8);
            $s[$d1] = rotr8(veorq_u32($s[$d1], $s[1]), $r8);
            $s[$d2] = rotr8(veorq_u32($s[$d2], $s[2]), $r8);
            $s[$d3] = rotr8(veorq_u32($s[$d3], $s[3]), $r8);
        )+
        $(
            $s[$c0] = vaddq_u32($s[$c0], $s[$d0]);
            $s[$c1] = vaddq_u32($s[$c1], $s[$d1]);
            $s[$c2] = vaddq_u32($s[$c2], $s[$d2]);
            $s[$c3] = vaddq_u32($s[$c3], $s[$d3]);
        )+
        $(
            $s[$b0] = rotr7(veorq_u32($s[$b0], $s[$c0]));
            $s[$b1] = rotr7(veorq_u32($s[$b1], $s[$c1]));
            $s[$b2] = rotr7(veorq_u32($s[$b2], $s[$c2]));
            $s[$b3] = rotr7(veorq_u32($s[$b3], $s[$c3]));
        )+

    }};
}

// Unroll both columns and diagonals so that every load index is constant.
macro_rules! rounds {
    ($states:tt, $($round:literal),+) => {{
        let r8 = vld1q_u8(ROT8_BYTES.as_ptr());
        $(
            let perm = MSG_SCHEDULE[$round];
            half_round!($states, r8, perm, 0, [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]);
            half_round!($states, r8, perm, 8, [5, 6, 7, 4], [10, 11, 8, 9], [15, 12, 13, 14]);
        )+
    }};
}

#[inline(always)]
pub(crate) unsafe fn rounds4(s: &mut [uint32x4_t; 16], m: impl Fn(usize) -> uint32x4_t) {
    unsafe { rounds!([(s, m)], 0, 1, 2, 3, 4, 5, 6) }
}

#[inline(always)]
pub(crate) unsafe fn rounds8(
    sa: &mut [uint32x4_t; 16],
    sb: &mut [uint32x4_t; 16],
    ma: impl Fn(usize) -> uint32x4_t,
    mb: impl Fn(usize) -> uint32x4_t,
) {
    unsafe { rounds!([(sa, ma), (sb, mb)], 0, 1, 2, 3, 4, 5, 6) }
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
    let (mut single, mut left, mut right) = (a, a, b);
    unsafe {
        rounds4(&mut single, |i| ma[i]);
        rounds8(&mut left, &mut right, |i| ma[i], |i| mb[i]);
    }
    for (input, message, output) in [(&a, &ma, &single), (&a, &ma, &left), (&b, &mb, &right)] {
        for j in 0..4 {
            let mut expected = lane(input, j);
            for schedule in &MSG_SCHEDULE {
                super::round_scalar(&mut expected, &lane(message, j), schedule);
            }
            assert_eq!(lane(output, j), expected);
        }
    }
}
