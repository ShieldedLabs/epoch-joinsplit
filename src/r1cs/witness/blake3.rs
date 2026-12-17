//! Write the intermediate values of one compression or four independent
//! compressions. Both paths follow the frame's paired constraint order.

use crate::compression::{IV, MSG_SCHEDULE};
#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;

const MIX_PAIRS: [((usize, usize, usize, usize), (usize, usize, usize, usize)); 4] = [
    ((0, 4, 8, 12), (1, 5, 9, 13)),
    ((2, 6, 10, 14), (3, 7, 11, 15)),
    ((0, 5, 10, 15), (1, 6, 11, 12)),
    ((2, 7, 8, 13), (3, 4, 9, 14)),
];

#[inline]
fn fill_blake3_compress_core(w: &mut [u64], full_output: bool) {
    debug_assert!(w.len() >= if full_output { 190 } else { 186 });
    let (input, trace) = w.split_at_mut(14);
    fill_rounds(input, trace, full_output);
}

/// The Merkle frame commits only the selected left half. Its right half is
/// the XOR of both inputs and the left half, as in BodyBuilder.swap.
pub(super) fn fill_merkle(w: &mut [u64]) {
    let mut input = [0u64; 14];
    input.copy_from_slice(&w[..14]);
    let mask = 0u64.wrapping_sub(w[14] & 1);
    for i in 0..4 {
        let delta = mask & (input[4 + i] ^ input[8 + i]);
        input[4 + i] ^= delta;
        input[8 + i] ^= delta;
        w[15 + i] = input[4 + i];
    }
    fill_rounds(&input, &mut w[19..], false);
}

#[inline]
fn fill_rounds(input: &[u64], w: &mut [u64], full_output: bool) {
    let mut inp32 = [0u32; 28];
    for j in 0..14 {
        let word = input[j];
        inp32[2 * j] = word as u32;
        inp32[2 * j + 1] = (word >> 32) as u32;
    }

    let mut state = [
        inp32[0], inp32[1], inp32[2], inp32[3], inp32[4], inp32[5], inp32[6], inp32[7], IV[0],
        IV[1], IV[2], IV[3], inp32[24], inp32[25], inp32[26], inp32[27],
    ];
    let msg = &inp32[8..24];
    let mut out = 0usize;

    for msg_idx in &MSG_SCHEDULE {
        for (pair_idx, &(g0, g1)) in MIX_PAIRS.iter().enumerate() {
            let (a0, b0, c0, d0) = g0;
            let (a1, b1, c1, d1) = g1;
            for (parity, dr, br) in [(0usize, 16u32, 12u32), (1usize, 8u32, 7u32)] {
                let m0 = msg[msg_idx[4 * pair_idx + parity]];
                let m1 = msg[msg_idx[4 * pair_idx + 2 + parity]];

                let p0 = state[a0].wrapping_add(state[b0]);
                let p1 = state[a1].wrapping_add(state[b1]);
                w[out] = (p0 as u64) | ((p1 as u64) << 32);

                let na0 = p0.wrapping_add(m0);
                let na1 = p1.wrapping_add(m1);
                let dx0 = state[d0] ^ na0;
                let dx1 = state[d1] ^ na1;
                w[out + 1] = (dx0 as u64) | ((dx1 as u64) << 32);
                let nd0 = dx0.rotate_right(dr);
                let nd1 = dx1.rotate_right(dr);

                let nc0 = state[c0].wrapping_add(nd0);
                let nc1 = state[c1].wrapping_add(nd1);
                let bx0 = state[b0] ^ nc0;
                let bx1 = state[b1] ^ nc1;
                w[out + 2] = (bx0 as u64) | ((bx1 as u64) << 32);
                let nb0 = bx0.rotate_right(br);
                let nb1 = bx1.rotate_right(br);

                out += 3;
                state[a0] = na0;
                state[b0] = nb0;
                state[c0] = nc0;
                state[d0] = nd0;
                state[a1] = na1;
                state[b1] = nb1;
                state[c1] = nc1;
                state[d1] = nd1;
            }
        }
    }

    for j in 0..4 {
        let lo = state[2 * j] ^ state[2 * j + 8];
        let hi = state[2 * j + 1] ^ state[2 * j + 9];
        w[168 + j] = (lo as u64) | ((hi as u64) << 32);
    }
    if full_output {
        for j in 0..4 {
            let lo = state[2 * j + 8] ^ inp32[2 * j];
            let hi = state[2 * j + 9] ^ inp32[2 * j + 1];
            w[172 + j] = (lo as u64) | ((hi as u64) << 32);
        }
    }
}

/// Native `[u32; 16]` fast path filling local words `14..186` of `blake3Compress` from `w[0..14]`.
#[inline]
pub fn fill_blake3_compress_words(w: &mut [u64]) {
    fill_blake3_compress_core(w, false);
}

/// Native `[u32; 16]` fast path filling local words `14..190` of `blake3CompressXof` from `w[0..14]`.
#[inline]
pub fn fill_blake3_compress_xof_words(w: &mut [u64]) {
    fill_blake3_compress_core(w, true);
}

/// Apple M4 4-way NEON `uint32x4_t` SIMD `blake3Compress` witness writer:
/// evaluates 4 independent `blake3Compress` invocations in lockstep and writes all `4 × 172`
/// output/intermediate `u64` words directly into `witness`.
pub fn fill_blake3_compress_4x(witness: &mut [u64], bases: [usize; 4]) {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        #[inline(always)]
        unsafe fn pack_store4(
            witness: &mut [u64],
            bases: [usize; 4],
            word_off: usize,
            lo: uint32x4_t,
            hi: uint32x4_t,
        ) {
            unsafe {
                let p01 = vreinterpretq_u64_u32(vzip1q_u32(lo, hi));
                let p23 = vreinterpretq_u64_u32(vzip2q_u32(lo, hi));
                *witness.get_unchecked_mut(bases[0] + word_off) = vgetq_lane_u64::<0>(p01);
                *witness.get_unchecked_mut(bases[1] + word_off) = vgetq_lane_u64::<1>(p01);
                *witness.get_unchecked_mut(bases[2] + word_off) = vgetq_lane_u64::<0>(p23);
                *witness.get_unchecked_mut(bases[3] + word_off) = vgetq_lane_u64::<1>(p23);
            }
        }

        #[inline(always)]
        unsafe fn rotr16(x: uint32x4_t) -> uint32x4_t {
            unsafe { vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x))) }
        }
        #[inline(always)]
        unsafe fn rotr12(x: uint32x4_t) -> uint32x4_t {
            unsafe { vsliq_n_u32::<20>(vshrq_n_u32::<12>(x), x) }
        }
        #[inline(always)]
        unsafe fn rotr8(x: uint32x4_t) -> uint32x4_t {
            unsafe { vsliq_n_u32::<24>(vshrq_n_u32::<8>(x), x) }
        }
        #[inline(always)]
        unsafe fn rotr7(x: uint32x4_t) -> uint32x4_t {
            unsafe { vsliq_n_u32::<25>(vshrq_n_u32::<7>(x), x) }
        }

        let mut inp32 = [vdupq_n_u32(0); 28];
        for j in 0..14 {
            let w0 = *witness.get_unchecked(bases[0] + j);
            let w1 = *witness.get_unchecked(bases[1] + j);
            let w2 = *witness.get_unchecked(bases[2] + j);
            let w3 = *witness.get_unchecked(bases[3] + j);
            let u01 = vreinterpretq_u32_u64(vcombine_u64(vcreate_u64(w0), vcreate_u64(w1)));
            let u23 = vreinterpretq_u32_u64(vcombine_u64(vcreate_u64(w2), vcreate_u64(w3)));
            inp32[2 * j] = vuzp1q_u32(u01, u23);
            inp32[2 * j + 1] = vuzp2q_u32(u01, u23);
        }

        let mut state = [
            inp32[0],
            inp32[1],
            inp32[2],
            inp32[3],
            inp32[4],
            inp32[5],
            inp32[6],
            inp32[7],
            vdupq_n_u32(IV[0]),
            vdupq_n_u32(IV[1]),
            vdupq_n_u32(IV[2]),
            vdupq_n_u32(IV[3]),
            inp32[24],
            inp32[25],
            inp32[26],
            inp32[27],
        ];
        let msg = &inp32[8..24];
        let mut out = 14usize;

        for msg_idx in &MSG_SCHEDULE {
            for (pair_idx, &(g0, g1)) in MIX_PAIRS.iter().enumerate() {
                let (a0, b0, c0, d0) = g0;
                let (a1, b1, c1, d1) = g1;

                // First half-round (`rotr16`, `rotr12`):
                {
                    let m0 = msg[msg_idx[4 * pair_idx]];
                    let m1 = msg[msg_idx[4 * pair_idx + 2]];
                    let p0 = vaddq_u32(state[a0], state[b0]);
                    let p1 = vaddq_u32(state[a1], state[b1]);
                    pack_store4(witness, bases, out, p0, p1);

                    let na0 = vaddq_u32(p0, m0);
                    let na1 = vaddq_u32(p1, m1);
                    let dx0 = veorq_u32(state[d0], na0);
                    let dx1 = veorq_u32(state[d1], na1);
                    pack_store4(witness, bases, out + 1, dx0, dx1);
                    let nd0 = rotr16(dx0);
                    let nd1 = rotr16(dx1);

                    let nc0 = vaddq_u32(state[c0], nd0);
                    let nc1 = vaddq_u32(state[c1], nd1);
                    let bx0 = veorq_u32(state[b0], nc0);
                    let bx1 = veorq_u32(state[b1], nc1);
                    pack_store4(witness, bases, out + 2, bx0, bx1);
                    let nb0 = rotr12(bx0);
                    let nb1 = rotr12(bx1);

                    out += 3;
                    state[a0] = na0;
                    state[b0] = nb0;
                    state[c0] = nc0;
                    state[d0] = nd0;
                    state[a1] = na1;
                    state[b1] = nb1;
                    state[c1] = nc1;
                    state[d1] = nd1;
                }

                // Second half-round (`rotr8`, `rotr7`):
                {
                    let m0 = msg[msg_idx[4 * pair_idx + 1]];
                    let m1 = msg[msg_idx[4 * pair_idx + 3]];
                    let p0 = vaddq_u32(state[a0], state[b0]);
                    let p1 = vaddq_u32(state[a1], state[b1]);
                    pack_store4(witness, bases, out, p0, p1);

                    let na0 = vaddq_u32(p0, m0);
                    let na1 = vaddq_u32(p1, m1);
                    let dx0 = veorq_u32(state[d0], na0);
                    let dx1 = veorq_u32(state[d1], na1);
                    pack_store4(witness, bases, out + 1, dx0, dx1);
                    let nd0 = rotr8(dx0);
                    let nd1 = rotr8(dx1);

                    let nc0 = vaddq_u32(state[c0], nd0);
                    let nc1 = vaddq_u32(state[c1], nd1);
                    let bx0 = veorq_u32(state[b0], nc0);
                    let bx1 = veorq_u32(state[b1], nc1);
                    pack_store4(witness, bases, out + 2, bx0, bx1);
                    let nb0 = rotr7(bx0);
                    let nb1 = rotr7(bx1);

                    out += 3;
                    state[a0] = na0;
                    state[b0] = nb0;
                    state[c0] = nc0;
                    state[d0] = nd0;
                    state[a1] = na1;
                    state[b1] = nb1;
                    state[c1] = nc1;
                    state[d1] = nd1;
                }
            }
        }

        for j in 0..4 {
            let lo = veorq_u32(state[2 * j], state[2 * j + 8]);
            let hi = veorq_u32(state[2 * j + 1], state[2 * j + 9]);
            pack_store4(witness, bases, 182 + j, lo, hi);
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        for b in bases {
            fill_blake3_compress_words(&mut witness[b..b + 186]);
        }
    }
}
