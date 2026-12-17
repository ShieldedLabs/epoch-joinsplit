//! Each vector holds one BLAKE3 word for four independent inputs.
//! Eight inputs let the two compression states run in parallel.
use super::{Digest, F128, PARENT, chunk_flags};
use crate::compression::{
    IV,
    arm::{rounds4, rounds8},
};
use std::arch::aarch64::*;

type Lane = uint32x4_t;
type Cv = [Lane; 8];
type Block = [Lane; 16];

#[inline(always)]
unsafe fn transpose([a, b, c, d]: [Lane; 4]) -> [Lane; 4] {
    unsafe {
        let ac = vzip1q_u32(a, c);
        let bd = vzip1q_u32(b, d);
        let ac_hi = vzip2q_u32(a, c);
        let bd_hi = vzip2q_u32(b, d);
        [
            vzip1q_u32(ac, bd),
            vzip2q_u32(ac, bd),
            vzip1q_u32(ac_hi, bd_hi),
            vzip2q_u32(ac_hi, bd_hi),
        ]
    }
}

// Four complete 64-byte blocks, spaced by stride u32 words.
#[inline(always)]
unsafe fn load(p: *const u32, stride: usize) -> Block {
    unsafe {
        let groups: [[Lane; 4]; 4] = std::array::from_fn(|g| {
            transpose(std::array::from_fn(|i| {
                vld1q_u32(p.add(i * stride + g * 4))
            }))
        });
        groups.as_flattened().try_into().unwrap()
    }
}

#[inline(always)]
unsafe fn store(cv: Cv, out: &mut [Digest]) {
    unsafe {
        for (i, words) in cv.as_chunks::<4>().0.iter().enumerate() {
            for (digest, v) in out.iter_mut().zip(transpose(*words)) {
                vst1q_u8(digest[16 * i..].as_mut_ptr(), vreinterpretq_u8_u32(v));
            }
        }
    }
}

#[inline(always)]
unsafe fn state(cv: Cv, counter: [Lane; 2], flags: u32) -> Block {
    unsafe {
        let mut s = [vdupq_n_u32(0); 16];
        s[..8].copy_from_slice(&cv);
        s[8..12].copy_from_slice(&iv()[..4]);
        s[12..14].copy_from_slice(&counter);
        s[14] = vdupq_n_u32(64);
        s[15] = vdupq_n_u32(flags);
        s
    }
}

#[inline(always)]
unsafe fn iv() -> Cv {
    unsafe { IV.map(|x| vdupq_n_u32(x)) }
}

#[inline(always)]
unsafe fn finish(s: Block) -> Cv {
    unsafe { std::array::from_fn(|i| veorq_u32(s[i], s[i + 8])) }
}

// Keep the transposed blocks in memory so rounds can load words on demand.
#[inline(never)]
unsafe fn compress8(cv: &mut [Cv; 2], m: &[Block; 2], counters: [[Lane; 2]; 2], flags: u32) {
    unsafe {
        let mut a = state(cv[0], counters[0], flags);
        let mut b = state(cv[1], counters[1], flags);
        rounds8(&mut a, &mut b, |i| m[0][i], |i| m[1][i]);
        *cv = [finish(a), finish(b)];
    }
}

#[inline(always)]
unsafe fn counters(stage: u16, first: u64) -> [Lane; 2] {
    let c: [u64; 4] = std::array::from_fn(|i| ((stage as u64) << 48) | (first + i as u64));
    unsafe {
        [
            vld1q_u32(c.map(|x| x as u32).as_ptr()),
            vld1q_u32(c.map(|x| (x >> 32) as u32).as_ptr()),
        ]
    }
}

pub(super) fn leaves(stage: u16, first: u64, width: usize, values: &[F128], out: &mut [Digest]) {
    assert_eq!(values.len(), out.len() * width);
    assert!((4..=64).contains(&width) && width % 4 == 0);
    // F128 is a transparent pair of u64 limbs. Each group has eight
    // complete leaves, each block reads four elements of one leaf.
    unsafe {
        for (g, (src, dst)) in values
            .chunks_exact(8 * width)
            .zip(out.chunks_exact_mut(8))
            .enumerate()
        {
            let pos = first + (8 * g) as u64;
            let ctr = [counters(stage, pos), counters(stage, pos + 4)];
            let mut cv = [iv(); 2];
            for b in 0..width / 4 {
                let m = std::array::from_fn(|i| {
                    load(src.as_ptr().add(i * 4 * width + b * 4).cast(), width * 4)
                });
                compress8(&mut cv, &m, ctr, chunk_flags(b, width / 4));
            }
            store(cv[0], dst);
            store(cv[1], &mut dst[4..]);
        }
    }
}

// Two consecutive digests form a complete parent block. Consume full
// batches here and leave fewer than four parents to the scalar caller.
pub(super) fn parents(children: &[Digest], out: &mut [Digest]) {
    assert_eq!(children.len(), 2 * out.len());
    unsafe {
        let zero = [vdupq_n_u32(0); 2];
        for (src, dst) in children.chunks(16).zip(out.chunks_mut(8)) {
            if dst.len() < 4 {
                break;
            }
            let m = load(src.as_ptr().cast(), 16);
            if dst.len() == 8 {
                let mut cv = [iv(); 2];
                let n = load(src.as_ptr().add(8).cast(), 16);
                compress8(&mut cv, &[m, n], [zero; 2], PARENT);
                store(cv[0], dst);
                store(cv[1], &mut dst[4..]);
            } else {
                let mut s = state(iv(), zero, PARENT);
                rounds4(&mut s, |i| m[i]);
                store(finish(s), dst);
            }
        }
    }
}
