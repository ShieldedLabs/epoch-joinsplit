//! Byte absorption and nonce framing shared by prover and verifier.
//! Keep the chaining value in compression word order between calls.
use super::{ChainedChannel, ChannelError, FLAGS_FS_ABSORB};
use crate::{F128, compression::CompressionOracle};

type Cv = [u32; 8];
type Block = [u32; 16];

#[inline(always)]
const fn unpack<const N: usize>(bytes: &[u8]) -> [u32; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        let j = 4 * i;
        out[i] = u32::from_le_bytes([bytes[j], bytes[j + 1], bytes[j + 2], bytes[j + 3]]);
        i += 1;
    }
    out
}

#[inline(always)]
pub(super) fn with_nonce(mut block: Block, nonce: u64) -> Block {
    block[14] = nonce as u32;
    block[15] = (nonce >> 32) as u32;
    block
}

impl ChainedChannel {
    pub const fn new(seed: [u8; 32]) -> Self {
        Self {
            cv: unpack(&seed),
            buf: [0; 64],
            buf_len: 0,
        }
    }

    pub const fn state(&self) -> [u8; 32] {
        let mut out = [0; 32];
        let mut i = 0;
        while i < 8 {
            let w = self.cv[i].to_le_bytes();
            out[4 * i] = w[0];
            out[4 * i + 1] = w[1];
            out[4 * i + 2] = w[2];
            out[4 * i + 3] = w[3];
            i += 1;
        }
        out
    }

    #[inline]
    pub(super) fn commit_squeeze(&mut self, next: Cv) {
        self.cv = next;
        self.buf = [0; 64];
        self.buf_len = 0;
    }

    #[inline]
    fn compress_buffer(&mut self, compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv) {
        let next = compress(&self.cv, &unpack(&self.buf), 0, 64, FLAGS_FS_ABSORB);
        self.commit_squeeze(next);
    }

    #[inline]
    pub(super) fn absorb(
        &mut self,
        bytes: &[u8],
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
    ) {
        let mut idx = 0usize;
        while idx < bytes.len() {
            if self.buf_len == 64 {
                self.compress_buffer(compress);
            }
            let space = 64 - self.buf_len;
            let take = space.min(bytes.len() - idx);
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&bytes[idx..idx + take]);
            self.buf_len += take;
            idx += take;
        }
    }

    /// Start the Recovery transcript. Keep the final public words pending
    /// so the first root shares their block.
    #[inline]
    pub(crate) fn from_public(
        seed: [u8; 32],
        expected: usize,
        words: &[u64],
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
    ) -> Option<Self> {
        if words.len() != expected || words.is_empty() || words[0] & 1 != 1 {
            return None;
        }
        let mut channel = Self::new(seed);
        let mut i = 0;
        while i < words.len() {
            channel.absorb(&words[i].to_le_bytes(), compress);
            i += 1;
        }
        Some(channel)
    }

    #[inline]
    #[allow(dead_code)]
    pub(super) fn absorb_fields(
        &mut self,
        elems: &[F128],
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
    ) {
        let mut i = 0;
        while i < elems.len() {
            let e = elems[i];
            let raw = (u128::from(e.lo()) | (u128::from(e.hi()) << 64)).to_le_bytes();
            self.absorb(&raw, compress);
            i += 1;
        }
    }

    #[inline]
    pub(super) fn prepare(
        &mut self,
        pow_bits: u32,
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
    ) -> (Cv, Block) {
        if pow_bits > 0 && self.buf_len > 56 {
            self.compress_buffer(compress);
        }
        (self.cv, unpack(&self.buf))
    }

    /// Bounds checks precede every compression. A rejected candidate can
    /// advance past a block that had no room for the nonce, but never commits the squeeze CV.
    #[inline]
    fn checked_block(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
    ) -> Result<(Cv, Block), ChannelError> {
        if pow_bits == 0 && nonce != 0 {
            return Err(ChannelError::NonZeroNonceWithoutPow);
        }
        if pow_bits > 0 && nonce >= max_nonce {
            return Err(ChannelError::NonceOutOfBounds);
        }
        let (cv, mut block) = self.prepare(pow_bits, compress);
        if pow_bits > 0 {
            block = with_nonce(block, nonce);
        }
        Ok((cv, block))
    }

    #[cfg(test)]
    pub(super) fn verify<T>(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
        check: &mut impl FnMut(Cv, Block, u32) -> Result<(Cv, T), ChannelError>,
    ) -> Result<T, ChannelError> {
        let (cv, block) = match self.checked_block(nonce, pow_bits, max_nonce, compress) {
            Err(e) => return Err(e),
            Ok(pair) => pair,
        };
        match check(cv, block, pow_bits) {
            Ok((next, result)) => {
                self.commit_squeeze(next);
                Ok(result)
            }
            Err(e) => Err(e),
        }
    }

    /// Verify the work tag before reading continuation counters. Only
    /// commit the new chaining value once the field filter accepts.
    #[inline]
    #[allow(dead_code)]
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::redundant_closure)] // Aeneas extracts a closure but not an indirect function item.
    pub(super) fn verify_fields(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool,
        compress: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Cv,
        xof: &mut impl FnMut(&Cv, &Block, u64, u32, u32) -> Block,
    ) -> Result<Vec<F128>, ChannelError> {
        let (cv, block) = match self.checked_block(nonce, pow_bits, max_nonce, compress) {
            Err(e) => return Err(e),
            Ok(pair) => pair,
        };
        let input = super::cursor::Input { cv, block };
        let Some((next, values)) =
            super::cursor::Cursor::field_trial(pow_bits, count, &input, xof, |lo, hi| {
                F128::new(lo, hi)
            })
        else {
            return Err(ChannelError::InvalidPowNonce);
        };
        if !accept(&values) {
            return Err(ChannelError::ChallengeRejected);
        }
        self.commit_squeeze(next);
        Ok(values)
    }

    #[inline]
    fn compress_buffer_oracle<O: CompressionOracle>(&mut self, oracle: &mut O) {
        let block = unpack(&self.buf);
        let next = oracle.compress_cv(&self.cv, &block, 0, 64, FLAGS_FS_ABSORB);
        self.commit_squeeze(next);
    }

    #[inline]
    pub(super) fn absorb_oracle<O: CompressionOracle>(&mut self, bytes: &[u8], oracle: &mut O) {
        let mut idx = 0usize;
        while idx < bytes.len() {
            if self.buf_len == 64 {
                self.compress_buffer_oracle(oracle);
            }
            let space = 64 - self.buf_len;
            let rem = bytes.len() - idx;
            let take = if space <= rem { space } else { rem };
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&bytes[idx..idx + take]);
            self.buf_len += take;
            idx += take;
        }
    }

    #[inline]
    pub(crate) fn from_public_oracle<O: CompressionOracle>(
        seed: [u8; 32],
        expected: usize,
        words: &[u64],
        oracle: &mut O,
    ) -> Option<Self> {
        if words.len() != expected || words.is_empty() || words[0] & 1 != 1 {
            return None;
        }
        let mut channel = Self::new(seed);
        let mut i = 0usize;
        while i < words.len() {
            let le = words[i].to_le_bytes();
            channel.absorb_oracle(&le, oracle);
            i += 1;
        }
        Some(channel)
    }

    #[inline]
    pub(super) fn absorb_fields_oracle<O: CompressionOracle>(
        &mut self,
        elems: &[F128],
        oracle: &mut O,
    ) {
        let mut i = 0usize;
        while i < elems.len() {
            let e = elems[i];
            let raw = (u128::from(e.lo()) | (u128::from(e.hi()) << 64)).to_le_bytes();
            self.absorb_oracle(&raw, oracle);
            i += 1;
        }
    }

    #[inline]
    pub(super) fn prepare_oracle<O: CompressionOracle>(
        &mut self,
        pow_bits: u32,
        oracle: &mut O,
    ) -> (Cv, Block) {
        if pow_bits > 0 && self.buf_len > 56 {
            self.compress_buffer_oracle(oracle);
        }
        (self.cv, unpack(&self.buf))
    }

    #[inline]
    pub(super) fn checked_block_oracle<O: CompressionOracle>(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        oracle: &mut O,
    ) -> Result<(Cv, Block), ChannelError> {
        if pow_bits == 0 && nonce != 0 {
            return Err(ChannelError::NonZeroNonceWithoutPow);
        }
        if pow_bits > 0 && nonce >= max_nonce {
            return Err(ChannelError::NonceOutOfBounds);
        }
        let (cv, mut block) = self.prepare_oracle(pow_bits, oracle);
        if pow_bits > 0 {
            block = with_nonce(block, nonce);
        }
        Ok((cv, block))
    }

    #[inline]
    #[allow(dead_code)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_fields_oracle<O: CompressionOracle>(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool,
        oracle: &mut O,
    ) -> Result<Vec<F128>, ChannelError> {
        let (cv, block) = match self.checked_block_oracle(nonce, pow_bits, max_nonce, oracle) {
            Err(e) => return Err(e),
            Ok(pair) => pair,
        };
        let input = super::cursor::Input { cv, block };
        let Some((next, values)) =
            super::cursor::Cursor::field_trial_oracle(pow_bits, count, &input, oracle)
        else {
            return Err(ChannelError::InvalidPowNonce);
        };
        if !accept(&values) {
            return Err(ChannelError::ChallengeRejected);
        }
        self.commit_squeeze(next);
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovery_entry_and_inner_share_their_tail_blocks() {
        let mut channel = ChainedChannel::new([0; 32]);
        let public = [0x11; 208];
        let root = [0x22; 32];
        let answers = [0x33; 224];
        let mut compress = |cv: &Cv, block: &Block, counter, len, flags| {
            assert_eq!((counter, len, flags), (0, 64, 16));
            let byte = if cv[0] < 3 { 0x11 } else { 0x33 };
            assert_eq!(*block, [u32::from_le_bytes([byte; 4]); 16]);
            [cv[0] + 1; 8]
        };
        for word in public.chunks_exact(8) {
            channel.absorb(word, &mut compress);
        }
        channel.absorb(&root, &mut compress);
        channel
            .verify(0, 0, 1, &mut compress, &mut |cv, block, bits| {
                assert_eq!((cv, bits), ([3; 8], 0));
                assert_eq!(block[..4], [0x11111111; 4]);
                assert_eq!(block[4..12], [0x22222222; 8]);
                assert_eq!(block[12..], [0; 4]);
                Ok(([4; 8], ()))
            })
            .unwrap();

        for field in answers.chunks_exact(16) {
            channel.absorb(field, &mut compress);
        }
        channel
            .verify(0x1234, 5, 65536, &mut compress, &mut |cv, block, bits| {
                assert_eq!((cv, bits), ([7; 8], 5));
                assert_eq!(block[..8], [0x33333333; 8]);
                assert_eq!(block[8..14], [0; 6]);
                assert_eq!(block[14..], [0x1234, 0]);
                Ok(([8; 8], ()))
            })
            .unwrap();
    }
}
