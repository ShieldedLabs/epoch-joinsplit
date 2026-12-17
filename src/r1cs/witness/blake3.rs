//! BLAKE3 witness in the paired mix order expected by the circuit.
use crate::compression::{IV, MSG_SCHEDULE};
use std::array::from_fn;

type Mix = (usize, usize, usize, usize);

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
    scalar(&input, &mut w[19..], false);
}

// Record the sum and both XORs before rotation, in circuit order.
#[inline(always)]
fn half(s: &mut [u32; 16], (a, b, c, d): Mix, m: u32, dr: u32, br: u32) -> [u32; 3] {
    let sum = s[a].wrapping_add(s[b]);
    s[a] = sum.wrapping_add(m);
    let dx = s[d] ^ s[a];
    s[d] = dx.rotate_right(dr);
    s[c] = s[c].wrapping_add(s[d]);
    let bx = s[b] ^ s[c];
    s[b] = bx.rotate_right(br);
    [sum, dx, bx]
}

// Keep the state indices fixed at each call so the compiler can keep
// the sixteen words in registers across rounds.
#[inline(always)]
fn pair(s: &mut [u32; 16], left: Mix, right: Mix, msg: [u32; 4], emit: &mut impl FnMut(u32, u32)) {
    let lo = half(s, left, msg[0], 16, 12);
    let hi = half(s, right, msg[2], 16, 12);
    for k in 0..3 {
        emit(lo[k], hi[k]);
    }
    let lo = half(s, left, msg[1], 8, 7);
    let hi = half(s, right, msg[3], 8, 7);
    for k in 0..3 {
        emit(lo[k], hi[k]);
    }
}

fn scalar(input: &[u64], trace: &mut [u64], xof: bool) {
    let input: [u32; 28] = from_fn(|j| (input[j / 2] >> (32 * (j % 2))) as u32);
    let mut s = from_fn(|j| match j {
        0..8 => input[j],
        8..12 => IV[j - 8],
        _ => input[j + 12],
    });
    let mut out = trace[..if xof { 176 } else { 172 }].iter_mut();
    let mut emit = |lo: u32, hi: u32| *out.next().unwrap() = u64::from(lo) | (u64::from(hi) << 32);
    for schedule in &MSG_SCHEDULE {
        let msg = |start: usize| from_fn(|k| input[8 + schedule[start + k]]);
        pair(&mut s, (0, 4, 8, 12), (1, 5, 9, 13), msg(0), &mut emit);
        pair(&mut s, (2, 6, 10, 14), (3, 7, 11, 15), msg(4), &mut emit);
        pair(&mut s, (0, 5, 10, 15), (1, 6, 11, 12), msg(8), &mut emit);
        pair(&mut s, (2, 7, 8, 13), (3, 4, 9, 14), msg(12), &mut emit);
    }
    for j in (0..8).step_by(2) {
        emit(s[j] ^ s[j + 8], s[j + 1] ^ s[j + 9]);
    }
    if xof {
        for j in (0..8).step_by(2) {
            emit(s[j + 8] ^ input[j], s[j + 9] ^ input[j + 1]);
        }
    }
}

pub fn fill_blake3_compress_words(w: &mut [u64]) {
    let (input, trace) = w.split_at_mut(14);
    scalar(input, trace, false);
}

pub fn fill_blake3_compress_xof_words(w: &mut [u64]) {
    let (input, trace) = w.split_at_mut(14);
    scalar(input, trace, true);
}

/// Fill four independent compression frames at the given word offsets.
pub fn fill_blake3_compress_4x(witness: &mut [u64], bases: [usize; 4]) {
    for base in bases {
        fill_blake3_compress_words(&mut witness[base..base + 186]);
    }
}
