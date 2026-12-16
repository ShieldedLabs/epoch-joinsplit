//! The `blake2sCompress` and `blake2bCompress` frames, written and evaluated in machine words
//! instead of through the frame's step program and stored matrices, as `blake3Compress` is.
//!
//! The witness values of either frame (`lean/Circuit/Blake2.lean`) are a run of BLAKE2 words,
//! of 32 bits for BLAKE2s and 64 for BLAKE2b. The first 26 are its input: the chaining value,
//! the 16 message words, the low word of the byte counter and the final-block mask. One word
//! per addition follows, in program order, and then the 160-bit node on a 64-bit boundary. Each
//! half of `G` adds three times and stores
//!
//! - `a + b`,
//! - `(a + b + m) ^ d`, which rotates into the new `d`, and
//! - `(c + d) ^ b` for that new `d`, which rotates into the new `b`.
//!
//! An addition is one constraint per bit, in the same order, so a packet holds two BLAKE2s
//! additions or one BLAKE2b addition. The node takes the last three packets.

use std::ops::{BitAnd, BitOr, BitXor, Shl, Shr};

use rayon::prelude::*;

use super::circuit::ChipDef;

/// Message word order by round (RFC 7693, section 2.7). BLAKE2b's last two rounds reuse the
/// first two rows.
const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

/// The state words `a`, `b`, `c` and `d` of the four column steps and four diagonal steps of
/// a round.
const MIX: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];

const IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

/// Input words: 8 of chaining value, 16 of message, the byte counter and the final-block mask.
const INPUT: usize = 26;
/// Bits of digest that the frame keeps in pins of its own.
const NODE_BITS: usize = 160;
/// 64-bit words, and packets, that the node takes.
const NODE_WORDS: usize = NODE_BITS.div_ceil(64);
/// The node's bits in its last word.
const NODE_TAIL: u64 = u64::MAX >> (64 * NODE_WORDS - NODE_BITS);

/// A BLAKE2 word: `u32` for BLAKE2s, `u64` for BLAKE2b.
trait Word:
    Copy
    + BitXor<Output = Self>
    + BitAnd<Output = Self>
    + BitOr<Output = Self>
    + Shl<u32, Output = Self>
    + Shr<u32, Output = Self>
{
    const BITS: usize;
    const ROUNDS: usize;
    /// How far `G` rotates `d`, `b`, `d` and `b` to the right, in that order.
    const ROTATIONS: [u32; 4];
    const ZERO: Self;
    const ONE: Self;

    /// Words to a 64-bit witness word, and additions to a packet.
    const PER_U64: usize = 64 / Self::BITS;
    /// Three additions in each half of the eight `G`s of a round.
    const ADDITIONS: usize = 48 * Self::ROUNDS;
    /// 64-bit words before the node.
    const NODE_AT: usize = (INPUT + Self::ADDITIONS) / Self::PER_U64;
    /// 64-bit words in a frame.
    const FRAME: usize = Self::NODE_AT + NODE_WORDS;
    /// Packets that hold constraints.
    const PACKETS: usize = Self::ADDITIONS / Self::PER_U64 + NODE_WORDS;

    fn iv(i: usize) -> Self;
    fn add(self, other: Self) -> Self;
    fn rotr(self, by: u32) -> Self;
    /// Word `i` of a frame instance.
    fn load(frame: &[u64], i: usize) -> Self;
    /// Packs `words` into as many of `out` as they fill, low word first.
    fn pack(words: &[Self], out: &mut [u64]);
}

impl Word for u32 {
    const BITS: usize = 32;
    const ROUNDS: usize = 10;
    const ROTATIONS: [u32; 4] = [16, 12, 8, 7];
    const ZERO: u32 = 0;
    const ONE: u32 = 1;

    #[inline(always)]
    fn iv(i: usize) -> u32 {
        (IV[i] >> 32) as u32
    }
    #[inline(always)]
    fn add(self, other: u32) -> u32 {
        self.wrapping_add(other)
    }
    #[inline(always)]
    fn rotr(self, by: u32) -> u32 {
        self.rotate_right(by)
    }
    #[inline(always)]
    fn load(frame: &[u64], i: usize) -> u32 {
        (frame[i / 2] >> (32 * (i % 2))) as u32
    }
    #[inline(always)]
    fn pack(words: &[u32], out: &mut [u64]) {
        for (slot, pair) in out.iter_mut().zip(words.chunks_exact(2)) {
            *slot = u64::from(pair[0]) | u64::from(pair[1]) << 32;
        }
    }
}

impl Word for u64 {
    const BITS: usize = 64;
    const ROUNDS: usize = 12;
    const ROTATIONS: [u32; 4] = [32, 24, 16, 63];
    const ZERO: u64 = 0;
    const ONE: u64 = 1;

    #[inline(always)]
    fn iv(i: usize) -> u64 {
        IV[i]
    }
    #[inline(always)]
    fn add(self, other: u64) -> u64 {
        self.wrapping_add(other)
    }
    #[inline(always)]
    fn rotr(self, by: u32) -> u64 {
        self.rotate_right(by)
    }
    #[inline(always)]
    fn load(frame: &[u64], i: usize) -> u64 {
        frame[i]
    }
    #[inline(always)]
    fn pack(words: &[u64], out: &mut [u64]) {
        out[..words.len()].copy_from_slice(words);
    }
}

#[inline(always)]
fn input<W: Word>(frame: &[u64]) -> [W; INPUT] {
    std::array::from_fn(|i| W::load(frame, i))
}

/// The state before the first round. The constants carry the unit bit, as they do in the
/// frame's own program, so that the two agree on any witness.
#[inline(always)]
fn initial<W: Word>(input: &[W; INPUT], unit: bool) -> [W; 16] {
    std::array::from_fn(|i| {
        if i < 8 {
            return input[i];
        }
        let iv = if unit { W::iv(i - 8) } else { W::ZERO };
        match i {
            12 => iv ^ input[24],
            14 => iv ^ input[25],
            _ => iv,
        }
    })
}

/// The node as the frame stores it: the low bits of `h ^ v[..8] ^ v[8..]`.
#[inline(always)]
fn node<W: Word>(input: &[W; INPUT], v: &[W; 16]) -> [u64; NODE_WORDS] {
    let digest: [W; 8] = std::array::from_fn(|i| input[i] ^ v[i] ^ v[i + 8]);
    let mut node = [0; NODE_WORDS];
    W::pack(&digest[..NODE_WORDS * W::PER_U64], &mut node);
    node[NODE_WORDS - 1] &= NODE_TAIL;
    node
}

/// Fills the witness values of a frame instance after its input.
#[inline(always)]
fn fill<W: Word>(frame: &mut [u64], unit: bool) {
    let frame = &mut frame[..W::FRAME];
    let input = input::<W>(frame);
    let mut v = initial(&input, unit);
    let mut at = INPUT / W::PER_U64;
    for round in 0..W::ROUNDS {
        let sigma = &SIGMA[round % 10];
        for (g, &[a, b, c, d]) in MIX.iter().enumerate() {
            let mut sums = [W::ZERO; 6];
            for half in 0..2 {
                let sum = v[a].add(v[b]);
                v[a] = sum.add(input[8 + sigma[2 * g + half]]);
                let d_xor = v[d] ^ v[a];
                v[d] = d_xor.rotr(W::ROTATIONS[2 * half]);
                v[c] = v[c].add(v[d]);
                let b_xor = v[b] ^ v[c];
                v[b] = b_xor.rotr(W::ROTATIONS[2 * half + 1]);
                sums[3 * half..3 * half + 3].copy_from_slice(&[sum, d_xor, b_xor]);
            }
            W::pack(&sums, &mut frame[at..at + 6 / W::PER_U64]);
            at += 6 / W::PER_U64;
        }
    }
    frame[at..].copy_from_slice(&node(&input, &v));
}

/// The constraints of `x + y = sum`, one per bit: the low bits agree, and each carry follows
/// from the bits below it.
#[inline(always)]
fn addition<W: Word>(x: W, y: W, sum: W, unit: W) -> [W; 3] {
    let carry = x ^ y ^ sum;
    [
        unit | ((x ^ y) << 1),
        (carry & W::ONE) | ((y ^ sum) << 1),
        (x ^ (carry >> 1)) << 1,
    ]
}

/// `Az`, `Bz` and `Cz` of one frame instance, for any witness values and either unit bit.
/// Packets past the node's are left as they are.
#[inline(always)]
fn eval<W: Word>(
    frame: &[u64],
    unit: bool,
    a_out: &mut [u64],
    b_out: &mut [u64],
    c_out: &mut [u64],
) {
    let frame = &frame[..W::FRAME];
    let input = input::<W>(frame);
    let mut v = initial(&input, unit);
    let one = if unit { W::ONE } else { W::ZERO };
    let mut word = INPUT;
    let mut packet = 0;
    for round in 0..W::ROUNDS {
        let sigma = &SIGMA[round % 10];
        for (g, &[a, b, c, d]) in MIX.iter().enumerate() {
            let mut rows = [[W::ZERO; 6]; 3];
            for half in 0..2 {
                let m = input[8 + sigma[2 * g + half]];
                let sum = W::load(frame, word);
                let d_xor = W::load(frame, word + 1);
                let b_xor = W::load(frame, word + 2);
                word += 3;
                let next_a = d_xor ^ v[d];
                let next_d = d_xor.rotr(W::ROTATIONS[2 * half]);
                let next_c = b_xor ^ v[b];
                let additions = [
                    addition(v[a], v[b], sum, one),
                    addition(sum, m, next_a, one),
                    addition(v[c], next_d, next_c, one),
                ];
                for (side, rows) in rows.iter_mut().enumerate() {
                    for (k, addition) in additions.iter().enumerate() {
                        rows[3 * half + k] = addition[side];
                    }
                }
                v[a] = next_a;
                v[b] = b_xor.rotr(W::ROTATIONS[2 * half + 1]);
                v[c] = next_c;
                v[d] = next_d;
            }
            let packets = packet..packet + 6 / W::PER_U64;
            W::pack(&rows[0], &mut a_out[packets.clone()]);
            W::pack(&rows[1], &mut b_out[packets.clone()]);
            W::pack(&rows[2], &mut c_out[packets.clone()]);
            packet = packets.end;
        }
    }
    // Each node bit equals its digest bit: `1 * (pin ^ digest) = 0`.
    let node = node(&input, &v);
    for (k, expected) in node.into_iter().enumerate() {
        let lanes = if k + 1 == NODE_WORDS {
            NODE_TAIL
        } else {
            u64::MAX
        };
        a_out[packet + k] = if unit { lanes } else { 0 };
        b_out[packet + k] = (frame[W::NODE_AT + k] ^ expected) & lanes;
        c_out[packet + k] = 0;
    }
}

/// A frame that runs one BLAKE2 compression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blake2Chip {
    /// `blake2sCompress`, on 32-bit words.
    S,
    /// `blake2bCompress`, on 64-bit words.
    B,
}

impl Blake2Chip {
    /// The kind of `chip`, if it is named and shaped as `lean/Circuit/Blake2.lean` builds it.
    /// A frame of another shape under one of these names keeps its own program and matrices.
    pub(super) fn recognize(chip: &ChipDef) -> Option<Self> {
        let kind = match chip.name.as_str() {
            "blake2sCompress" => Self::S,
            "blake2bCompress" => Self::B,
            _ => return None,
        };
        let (bits, additions) = kind.word();
        let local_bits = 64 * kind.words() - (64 * NODE_WORDS - NODE_BITS);
        let shaped = chip.input_bits == INPUT * bits
            && chip.local_bits == local_bits
            && chip.used_words == kind.words()
            && chip.packets() == kind.packets().next_power_of_two()
            && chip.steps.len() == additions + 1
            && chip.output.len() == 8 * bits
            && chip.calls.is_empty()
            && chip.priv_slots == 0;
        shaped.then_some(kind)
    }

    /// Bits in a word, and additions in a frame.
    fn word(self) -> (usize, usize) {
        match self {
            Self::S => (u32::BITS as usize, <u32 as Word>::ADDITIONS),
            Self::B => (u64::BITS as usize, <u64 as Word>::ADDITIONS),
        }
    }

    /// 64-bit words in a frame.
    pub fn words(self) -> usize {
        match self {
            Self::S => <u32 as Word>::FRAME,
            Self::B => <u64 as Word>::FRAME,
        }
    }

    /// Packets of a frame that hold constraints.
    pub fn packets(self) -> usize {
        match self {
            Self::S => <u32 as Word>::PACKETS,
            Self::B => <u64 as Word>::PACKETS,
        }
    }

    /// Fills the [`words`](Self::words) of the frame instance `frame` after its input, as the
    /// frame's step program does.
    pub fn fill(self, frame: &mut [u64], unit: bool) {
        match self {
            Self::S => fill::<u32>(frame, unit),
            Self::B => fill::<u64>(frame, unit),
        }
    }

    /// Writes the [`packets`](Self::packets) of `Az`, `Bz` and `Cz` for one frame instance,
    /// as its stored matrices evaluate on any witness values and either unit bit.
    pub fn eval_abc(self, frame: &[u64], unit: bool, a: &mut [u64], b: &mut [u64], c: &mut [u64]) {
        match self {
            Self::S => eval::<u32>(frame, unit, a, b, c),
            Self::B => eval::<u64>(frame, unit, a, b, c),
        }
    }

    /// [`eval_abc`](Self::eval_abc) for the frame instances at `base`, `base + stride` and so
    /// on, into `packets` packets each of `a`, `b` and `c`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_abc_frames(
        self,
        witness: &[u64],
        base: usize,
        stride: usize,
        unit: bool,
        packets: usize,
        a: &mut [u64],
        b: &mut [u64],
        c: &mut [u64],
        parallel: bool,
    ) {
        let frame = |i: usize, a: &mut [u64], b: &mut [u64], c: &mut [u64]| {
            let at = base + i * stride;
            self.eval_abc(&witness[at..at + self.words()], unit, a, b, c);
        };
        let frames = a.len() / packets;
        if parallel && frames >= 2 * BATCH && rayon::current_num_threads() > 1 {
            a.par_chunks_mut(BATCH * packets)
                .zip(b.par_chunks_mut(BATCH * packets))
                .zip(c.par_chunks_mut(BATCH * packets))
                .enumerate()
                .for_each(|(batch, ((a, b), c))| {
                    let chunks = a
                        .chunks_mut(packets)
                        .zip(b.chunks_mut(packets))
                        .zip(c.chunks_mut(packets));
                    for (i, ((a, b), c)) in chunks.enumerate() {
                        frame(batch * BATCH + i, a, b, c);
                    }
                });
        } else {
            let chunks = a
                .chunks_mut(packets)
                .zip(b.chunks_mut(packets))
                .zip(c.chunks_mut(packets));
            for (i, ((a, b), c)) in chunks.enumerate() {
                frame(i, a, b, c);
            }
        }
    }
}

/// Frame instances to a parallel task when evaluating constraints.
const BATCH: usize = 16;

#[cfg(test)]
mod tests {
    use super::*;
    fn xorshift(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    fn frame(kind: Blake2Chip, cv: &[u64; 8], block: &[u8], count: u64, last: bool) -> Vec<u64> {
        let (bits, _) = kind.word();
        let bytes = bits / 8;
        let mut words = cv.to_vec();
        for chunk in block.chunks(bytes) {
            let mut le = [0u8; 8];
            le[..bytes].copy_from_slice(chunk);
            words.push(u64::from_le_bytes(le));
        }
        words.push(count);
        words.push(if last { u64::MAX >> (64 - bits) } else { 0 });
        assert_eq!(words.len(), INPUT);
        let mut frame = vec![0u64; kind.words()];
        for (i, word) in words.into_iter().enumerate() {
            frame[i * bits / 64] |= word << (i * bits % 64);
        }
        frame
    }

    /// RFC 7693, appendices A and B: the digests of `"abc"`, of which a frame keeps 160 bits.
    #[test]
    fn frames_hash_abc() {
        let mut block = [0u8; 128];
        block[..3].copy_from_slice(b"abc");
        for (kind, digest) in [
            (
                Blake2Chip::S,
                "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982",
            ),
            (
                Blake2Chip::B,
                "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792d",
            ),
        ] {
            let (bits, _) = kind.word();
            // The parameter block of an unkeyed hash with a full-length digest.
            let cv: [u64; 8] = std::array::from_fn(|i| {
                let iv = IV[i] >> (64 - bits);
                if i == 0 {
                    iv ^ (0x0101_0000 + bits as u64)
                } else {
                    iv
                }
            });
            let mut frame = frame(kind, &cv, &block[..2 * bits], 3, true);
            kind.fill(&mut frame, true);
            let node: String = frame[kind.words() - NODE_WORDS..]
                .iter()
                .flat_map(|word| word.to_le_bytes())
                .take(NODE_BITS / 8)
                .map(|byte| format!("{byte:02x}"))
                .collect();
            assert_eq!(node, digest[..NODE_BITS / 4], "{kind:?}");
        }
    }

    /// A filled frame satisfies its constraints, and a changed word does not.
    #[test]
    fn filled_frames_satisfy_their_constraints() {
        let mut rng = 0x2545_F491_4F6C_DD1Du64;
        let mut next = || xorshift(&mut rng);
        for kind in [Blake2Chip::S, Blake2Chip::B] {
            let (bits, _) = kind.word();
            let satisfied = |frame: &[u64]| {
                let mut abc = [(); 3].map(|()| vec![0u64; kind.packets()]);
                let [a, b, c] = &mut abc;
                kind.eval_abc(frame, true, a, b, c);
                (0..kind.packets()).all(|i| a[i] & b[i] == c[i])
            };
            let mut frame = vec![0u64; kind.words()];
            for word in &mut frame[..INPUT * bits / 64] {
                *word = next();
            }
            kind.fill(&mut frame, true);
            assert!(satisfied(&frame), "{kind:?}");
            for word in 0..kind.words() {
                let mut bad = frame.clone();
                bad[word] ^= 1 << (next() % 32);
                assert!(!satisfied(&bad), "{kind:?} word {word}");
            }
        }
    }
}
