//! Label-Free Single-Oracle Chained Fiat–Shamir Sponge (`ChainedFS`).
//!
//! ## Concrete `ChainedFS` Sponge (`ChainedChannel`)
//! Every state transition invokes raw 7-round BLAKE3 compression (`compress_cv` / `compress_xof`),
//! strictly domain-separated from all Merkle leaf (`flags ∈ {0, 1, 2, 3}`) and parent (`flags = 4`)
//! compressions via bit 4 (`KEYED_HASH = 16`):
//! 1. **Lazy 64-byte Absorb Buffer (`buf_len ∈ 0..=64`):**
//!    - Bytes and little-endian `F128` scalars (`lo || hi`) append into `buf[..64]`.
//!    - Compress intermediate full blocks via `compress_cv(cv, buf, counter = 0, block_len = 64, flags = KEYED_HASH)`
//!      (`runAbsorbPrefix`), keeping the final block in `buf` so the squeeze call absorbs it in one shot.
//! 2. **Counter-Mode Keyed XOF Squeeze (`flags = KEYED_HASH | ROOT = 24`):**
//!    - Block `counter = 0` produces `(next_cv: [u32; 8], extra0: [u8; 32])`, advancing `cv = next_cv`.
//!    - When `pow_bits > 0`, `nonce: u64` sits in `buf[56..64]` (compressing the preceding block first if `buf_len > 56`),
//!      `u64::from_le_bytes(extra0[24..32]).leading_zeros() >= pow_bits` checks the PoW tag, and
//!      `extra0[0..24]` yields an immediate disjoint `F128` (`extra0[0..16]`) or `3 × u64` in the
//!      **same single compression**.
//!    - If a round requests more challenge/query bytes than `extra0` holds, `counter = 1, 2, ...`
//!      on the same `(old_cv, last_block)` produces `64 B` (`4 × F128` / `8 × u64`) per call with
//!      no further update to `next_cv`.
//! 3. **Eight-way NEON proof of work**
//!    - Interleaves two 4-lane NEON BLAKE3 states (`sa`, `sb`) across `nonce + 0..8` and tests
//!      `out[15]` directly in SIMD registers before checking candidate tags.

mod channel;
mod cursor;
mod positions;

#[cfg(target_arch = "aarch64")]
mod arm;
use std::sync::atomic::{AtomicU64, Ordering};

use rayon::prelude::*;

use crate::compression::{Blake3Compression, CompressionOracle};
use crate::field::F128;

pub use crate::compression::{compress_cv, compress_xof};

const ROOT: u32 = 1 << 3;
const KEYED_HASH: u32 = 1 << 4;

/// Intermediate multi-block absorb flag (`bit 4 = 1`, `ROOT = 0`).
pub const FLAGS_FS_ABSORB: u32 = KEYED_HASH;
/// Final squeeze / XOF counter-mode flag (`bit 4 = 1`, `ROOT = 1`).
pub const FLAGS_FS_SQUEEZE: u32 = KEYED_HASH | ROOT;

/// Error returned when verifier channel replay fails a Proof-of-Work, bound, or filter check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChannelError {
    InvalidPowNonce,
    NonceOutOfBounds,
    NonZeroNonceWithoutPow,
    ChallengeRejected,
}

/// Abstract prover-side Fiat–Shamir / random-oracle channel.
pub trait ProverChannel {
    /// Absorb prover field messages (`16 B` LE `lo || hi` each) into the transcript buffer.
    fn observe_slice(&mut self, elems: &[F128]);

    #[inline]
    fn observe(&mut self, elem: F128) {
        self.observe_slice(std::slice::from_ref(&elem));
    }

    /// Squeeze `count` `F128` challenges with optional `pow_bits`, `max_nonce` (`u64::MAX` if unbounded),
    /// and challenge acceptance filter `accept`.
    fn sample_filtered_vec_with_pow(
        &mut self,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool + Sync,
    ) -> Option<(u64, Vec<F128>)>;

    /// Squeeze one `F128` challenge, grinding an unbounded `u64` nonce when `pow_bits > 0`.
    #[inline]
    fn sample_with_pow(&mut self, pow_bits: u32) -> (u64, F128) {
        let (nonce, mut v) = self
            .sample_filtered_vec_with_pow(pow_bits, u64::MAX, 1, |_| true)
            .expect("64-bit PoW nonce space exhausted");
        (nonce, v.pop().unwrap())
    }

    /// Squeeze one filtered `F128` challenge with unbounded `u64` nonce when `pow_bits > 0`.
    #[inline]
    fn sample_filtered_with_pow(
        &mut self,
        pow_bits: u32,
        accept: impl Fn(F128) -> bool + Sync,
    ) -> (u64, F128) {
        let (nonce, mut v) = self
            .sample_filtered_vec_with_pow(pow_bits, u64::MAX, 1, |s| accept(s[0]))
            .expect("filtered 64-bit PoW nonce space exhausted");
        (nonce, v.pop().unwrap())
    }

    /// Squeeze `count` `F128` challenges under a single optional `pow_bits` nonce.
    #[inline]
    fn sample_vec_with_pow(&mut self, pow_bits: u32, count: usize) -> (u64, Vec<F128>) {
        self.sample_filtered_vec_with_pow(pow_bits, u64::MAX, count, |_| true)
            .expect("64-bit PoW nonce space exhausted")
    }
}

#[inline]
fn unfiltered() -> impl Fn(&[F128]) -> bool {
    |_| true
}

/// Abstract verifier-side Fiat–Shamir / random-oracle channel.
pub trait VerifierChannel {
    /// Absorb prover field messages into the transcript buffer.
    fn observe_slice(&mut self, elems: &[F128]);

    #[inline]
    fn observe(&mut self, elem: F128) {
        self.observe_slice(&[elem]);
    }

    /// Verify `nonce < max_nonce`, `pow_bits`, and `accept(&chals)`, returning `count` `F128` challenges.
    fn verify_and_sample_filtered_vec(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool,
    ) -> Result<Vec<F128>, ChannelError>;

    /// Check `nonce` against `pow_bits` and squeeze one `F128` challenge.
    #[inline]
    fn verify_and_sample(&mut self, nonce: u64, pow_bits: u32) -> Result<F128, ChannelError> {
        let v = self.verify_and_sample_filtered_vec(nonce, pow_bits, u64::MAX, 1, unfiltered())?;
        Ok(v[0])
    }

    /// Check `nonce` against `pow_bits` and `accept`, squeezing one `F128` challenge.
    #[inline]
    fn verify_and_sample_filtered(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        accept: impl Fn(F128) -> bool,
    ) -> Result<F128, ChannelError> {
        let v =
            self.verify_and_sample_filtered_vec(nonce, pow_bits, u64::MAX, 1, |s| accept(s[0]))?;
        Ok(v[0])
    }

    /// Check `nonce` against `pow_bits` and squeeze `count` `F128` challenges.
    #[inline]
    fn verify_and_sample_vec(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        count: usize,
    ) -> Result<Vec<F128>, ChannelError> {
        self.verify_and_sample_filtered_vec(nonce, pow_bits, u64::MAX, count, unfiltered())
    }
}

/// Check `pow_bits` leading zeros on the 64-bit tag `((out0[15] as u64) << 32) | (out0[14] as u64)`
/// (`u64::from_le_bytes(extra0[24..32])`).
#[inline(always)]
fn check_pow_words(w14: u32, w15: u32, pow_bits: u32) -> bool {
    if pow_bits == 0 {
        return true;
    }
    let tag = ((w15 as u64) << 32) | (w14 as u64);
    tag.leading_zeros() >= pow_bits
}

/// Scan `[start_nonce, start_nonce + count)` for the smallest nonce passing `pow_bits`.
#[inline]
pub fn scan_pow_range(
    cv: &[u32; 8],
    base_words: &[u32; 16],
    start_nonce: u64,
    count: u64,
    pow_bits: u32,
) -> Option<u64> {
    if count == 0 {
        return None;
    }
    if pow_bits == 0 {
        return Some(start_nonce);
    }
    // Limit the inclusive last offset even for a range crossing u64::MAX.
    let count = 1 + (count - 1).min(u64::MAX - start_nonce);
    #[cfg(target_arch = "aarch64")]
    let scanned = {
        if let Some(hit) = arm::scan_pow_neon(cv, base_words, start_nonce, count, pow_bits) {
            return Some(hit);
        }
        count / 8 * 8
    };
    #[cfg(not(target_arch = "aarch64"))]
    let scanned = 0;
    (scanned..count)
        .map(|offset| start_nonce + offset)
        .find(|&n| {
            let block = channel::with_nonce(*base_words, n);
            let out = compress_xof(cv, &block, 0, 64, FLAGS_FS_SQUEEZE);
            check_pow_words(out[14], out[15], pow_bits)
        })
}

pub use cursor::XofCursor;

/// Zero-heap-allocation (`104 B` `Copy`) label-free chained BLAKE3 Fiat–Shamir sponge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainedChannel {
    cv: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
}

impl ChainedChannel {
    #[inline]
    pub fn push_seed_part(out: &mut Vec<u8>, part: &[u8]) {
        let len_bytes = (part.len() as u64).to_le_bytes();
        out.extend_from_slice(&len_bytes);
        out.extend_from_slice(part);
    }

    pub fn seed_from_four_parts(a: &[u8], b: &[u8], c: &[u8], d: &[u8]) -> [u8; 32] {
        let mut buf = Vec::with_capacity(32 + a.len() + b.len() + c.len() + d.len());
        Self::push_seed_part(&mut buf, a);
        Self::push_seed_part(&mut buf, b);
        Self::push_seed_part(&mut buf, c);
        Self::push_seed_part(&mut buf, d);
        crate::compression::hash_bytes(&buf)
    }

    /// Hash arbitrary domain-separation slices into an initial 32-byte `seed` via standard BLAKE3.
    pub fn seed_from_parts(parts: &[&[u8]]) -> [u8; 32] {
        let mut buf = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            Self::push_seed_part(&mut buf, parts[i]);
            i += 1;
        }
        crate::compression::hash_bytes(&buf)
    }

    #[inline]
    pub fn observe_bytes(&mut self, bytes: &[u8]) {
        self.absorb(bytes, &mut Blake3Compression);
    }

    #[inline]
    pub fn observe_digest(&mut self, digest: &[u8; 32]) {
        self.observe_bytes(digest);
    }

    #[inline]
    pub fn observe_u64(&mut self, val: u64) {
        self.observe_bytes(&val.to_le_bytes());
    }

    pub fn observe_slice(&mut self, elems: &[F128]) {
        self.absorb_fields(elems, &mut Blake3Compression);
    }

    #[inline]
    pub fn observe(&mut self, elem: F128) {
        self.observe_slice(std::slice::from_ref(&elem));
    }

    /// Deterministic lowest-nonce PoW search on `[start_nonce, max_nonce)`.
    pub fn grind_from_nonce<T: Send>(
        &mut self,
        pow_bits: u32,
        start_nonce: u64,
        max_nonce: u64,
        decode_and_check: impl Fn(&mut XofCursor) -> Option<T> + Sync,
    ) -> Option<(u64, T)> {
        assert!(pow_bits <= 64);
        if start_nonce >= max_nonce {
            return None;
        }
        if pow_bits == 0 {
            let mut xof = self
                .checked_cursor(start_nonce, 0, max_nonce, &mut Blake3Compression)
                .ok()?;
            let value = decode_and_check(&mut xof)?;
            self.commit_squeeze(xof.next_cv);
            return Some((0, value));
        }

        let (cv, block) = self.prepare(pow_bits, &mut Blake3Compression);
        let scan = |mut start, end| {
            while let Some(n) = scan_pow_range(&cv, &block, start, end - start, pow_bits) {
                let input = channel::with_nonce(block, n);
                let mut xof = XofCursor::start(cv, input, pow_bits, &mut Blake3Compression)?;
                if let Some(value) = decode_and_check(&mut xof) {
                    return Some((n, value, xof.next_cv));
                }
                start = n + 1;
            }
            None
        };

        const STRIDE: u64 = 4096;
        let chunks = (max_nonce - start_nonce).div_ceil(STRIDE);
        let workers = rayon::current_num_threads();
        let (nonce, value, next_cv) = if pow_bits < 14 || workers == 1 || chunks <= 2 {
            scan(start_nonce, max_nonce)
        } else {
            // Claim chunks in order. At the first hit all earlier chunks are
            // already assigned. Finish those searches and take the lowest hit.
            let next = AtomicU64::new(0);
            (0..workers)
                .into_par_iter()
                .filter_map(|_| {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= chunks {
                            return None;
                        }
                        let start = start_nonce + i * STRIDE;
                        if let Some(hit) = scan(start, max_nonce.min(start.saturating_add(STRIDE)))
                        {
                            next.store(chunks, Ordering::Relaxed);
                            return Some(hit);
                        }
                    }
                })
                .min_by_key(|hit| hit.0)
        }?;
        self.commit_squeeze(next_cv);
        Some((nonce, value))
    }
}

impl ProverChannel for ChainedChannel {
    #[inline]
    fn observe_slice(&mut self, elems: &[F128]) {
        ChainedChannel::observe_slice(self, elems);
    }

    fn sample_filtered_vec_with_pow(
        &mut self,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool + Sync,
    ) -> Option<(u64, Vec<F128>)> {
        self.grind_from_nonce(pow_bits, 0, max_nonce, |xof| {
            let chals = xof.read_f128_vec(count);
            if accept(&chals) { Some(chals) } else { None }
        })
    }
}

impl VerifierChannel for ChainedChannel {
    fn observe_slice(&mut self, elems: &[F128]) {
        ChainedChannel::observe_slice(self, elems);
    }

    fn verify_and_sample_filtered_vec(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool,
    ) -> Result<Vec<F128>, ChannelError> {
        let mut oracle = Blake3Compression;
        self.verify_fields(nonce, pow_bits, max_nonce, count, accept, &mut oracle)
    }
}

/// Value-owned chained Fiat–Shamir channel paired with a raw compression oracle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OracleChannel<O> {
    pub(crate) channel: ChainedChannel,
    pub(crate) oracle: O,
}

impl<O: CompressionOracle> OracleChannel<O> {
    #[inline]
    pub const fn new(seed: [u8; 32], oracle: O) -> Self {
        Self {
            channel: ChainedChannel::new(seed),
            oracle,
        }
    }

    #[inline]
    pub(crate) fn from_public(
        seed: [u8; 32],
        expected: usize,
        words: &[u64],
        mut oracle: O,
    ) -> Option<Self> {
        match ChainedChannel::from_public(seed, expected, words, &mut oracle) {
            Some(channel) => Some(Self { channel, oracle }),
            None => None,
        }
    }

    #[inline]
    pub fn observe_bytes(&mut self, bytes: &[u8]) {
        self.channel.absorb(bytes, &mut self.oracle);
    }

    #[inline]
    pub fn observe_digest(&mut self, digest: &[u8; 32]) {
        self.observe_bytes(digest);
    }

    pub(crate) fn observe_digests(&mut self, siblings: &[[u8; 32]]) {
        let mut i = 0;
        while i < siblings.len() {
            self.observe_digest(&siblings[i]);
            i += 1;
        }
    }

    pub(crate) fn verify_positions(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        log_n: usize,
        count: usize,
    ) -> Result<Vec<usize>, ChannelError> {
        let mut cursor =
            self.channel
                .checked_cursor(nonce, pow_bits, max_nonce, &mut self.oracle)?;
        let positions = cursor
            .positions(log_n, count, &mut self.oracle)
            .ok_or(ChannelError::ChallengeRejected)?;
        self.channel.commit_squeeze(cursor.next_cv);
        Ok(positions)
    }
}

impl<O: CompressionOracle> VerifierChannel for OracleChannel<O> {
    #[inline]
    fn observe_slice(&mut self, elems: &[F128]) {
        self.channel.absorb_fields(elems, &mut self.oracle);
    }

    #[inline]
    fn verify_and_sample_filtered_vec(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool,
    ) -> Result<Vec<F128>, ChannelError> {
        self.channel
            .verify_fields(nonce, pow_bits, max_nonce, count, accept, &mut self.oracle)
    }
}

#[cfg(test)]
mod tests;
