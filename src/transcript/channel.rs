//! Byte absorption and nonce framing shared by prover and verifier.
//! Keep the chaining value in compression word order between calls.
use super::{ChainedChannel, ChannelError, FLAGS_FS_ABSORB, XofCursor};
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
    fn compress_buffer<O: CompressionOracle>(&mut self, oracle: &mut O) {
        let block = unpack(&self.buf);
        let next = oracle.compress_cv(&self.cv, &block, 0, 64, FLAGS_FS_ABSORB);
        self.commit_squeeze(next);
    }

    #[inline]
    pub(super) fn absorb<O: CompressionOracle>(&mut self, bytes: &[u8], oracle: &mut O) {
        let mut idx = 0usize;
        while idx < bytes.len() {
            if self.buf_len == 64 {
                self.compress_buffer(oracle);
            }
            let space = 64 - self.buf_len;
            let take = space.min(bytes.len() - idx);
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&bytes[idx..idx + take]);
            self.buf_len += take;
            idx += take;
        }
    }

    /// Leave the last public words pending so the first root shares their block.
    #[inline]
    pub(crate) fn from_public<O: CompressionOracle>(
        seed: [u8; 32],
        expected: usize,
        words: &[u64],
        oracle: &mut O,
    ) -> Option<Self> {
        if words.len() != expected || words.is_empty() || words[0] & 1 != 1 {
            return None;
        }
        let mut channel = Self::new(seed);
        let mut i = 0;
        while i < words.len() {
            channel.absorb(&words[i].to_le_bytes(), oracle);
            i += 1;
        }
        Some(channel)
    }

    #[inline]
    pub(super) fn absorb_fields<O: CompressionOracle>(&mut self, elems: &[F128], oracle: &mut O) {
        let mut i = 0;
        while i < elems.len() {
            let e = elems[i];
            let raw = (u128::from(e.lo()) | (u128::from(e.hi()) << 64)).to_le_bytes();
            self.absorb(&raw, oracle);
            i += 1;
        }
    }

    #[inline]
    pub(super) fn prepare<O: CompressionOracle>(
        &mut self,
        pow_bits: u32,
        oracle: &mut O,
    ) -> (Cv, Block) {
        if pow_bits > 0 && self.buf_len > 56 {
            self.compress_buffer(oracle);
        }
        (self.cv, unpack(&self.buf))
    }

    /// Check bounds before any compression and the tag before any refill.
    /// Only an accepted draw advances the chaining value past the squeeze.
    pub(super) fn checked_cursor<O: CompressionOracle>(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        oracle: &mut O,
    ) -> Result<XofCursor, ChannelError> {
        if pow_bits == 0 && nonce != 0 {
            return Err(ChannelError::NonZeroNonceWithoutPow);
        }
        if pow_bits > 0 && nonce >= max_nonce {
            return Err(ChannelError::NonceOutOfBounds);
        }
        let (cv, mut block) = self.prepare(pow_bits, oracle);
        if pow_bits > 0 {
            block = with_nonce(block, nonce);
        }
        XofCursor::start(cv, block, pow_bits, oracle).ok_or(ChannelError::InvalidPowNonce)
    }

    pub(super) fn verify_fields(
        &mut self,
        nonce: u64,
        pow_bits: u32,
        max_nonce: u64,
        count: usize,
        accept: impl Fn(&[F128]) -> bool,
        oracle: &mut impl CompressionOracle,
    ) -> Result<Vec<F128>, ChannelError> {
        let mut cursor = self.checked_cursor(nonce, pow_bits, max_nonce, oracle)?;
        let values = cursor.fields(count, oracle);
        if !accept(&values) {
            return Err(ChannelError::ChallengeRejected);
        }
        self.commit_squeeze(cursor.next_cv);
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::{FLAGS_FS_SQUEEZE, tests::TestOracle};

    #[test]
    fn recovery_entry_and_inner_share_their_tail_blocks() {
        let mut oracle = TestOracle(|cv: Cv, block: Block, counter, len, flags| {
            assert_eq!((counter, len), (0, 64));
            match cv[0] {
                3 => {
                    assert_eq!(flags, FLAGS_FS_SQUEEZE);
                    assert_eq!(block[..4], [0x11111111; 4]);
                    assert_eq!(block[4..8], [0x44444444; 4]);
                    assert_eq!(block[8..], [0x22222222; 8]);
                }
                7 => {
                    assert_eq!(flags, FLAGS_FS_SQUEEZE);
                    assert_eq!(block[..8], [0x33333333; 8]);
                    assert_eq!(block[8..14], [0; 6]);
                    assert_eq!(block[14..], [0x1234, 0]);
                }
                _ => {
                    assert_eq!(flags, FLAGS_FS_ABSORB);
                    let byte = if cv[0] < 3 { 0x11 } else { 0x33 };
                    assert_eq!(block, [u32::from_le_bytes([byte; 4]); 16]);
                }
            }
            [cv[0] + 1; 16]
        });
        let mut channel =
            ChainedChannel::from_public([0; 32], 26, &[0x1111111111111111; 26], &mut oracle)
                .unwrap();
        channel.absorb(&[0x44; 16], &mut oracle);
        channel.absorb(&[0x22; 32], &mut oracle);
        channel
            .verify_fields(0, 0, 1, 2, |_| true, &mut oracle)
            .unwrap();
        assert_eq!(channel.cv, [4; 8]);
        for field in [0x33; 224].chunks_exact(16) {
            channel.absorb(field, &mut oracle);
        }
        channel
            .verify_fields(0x1234, 5, 65536, 1, |_| true, &mut oracle)
            .unwrap();
        assert_eq!(channel.cv, [8; 8]);
    }
}
