//! Counter-mode squeeze. Counter zero supplies the next chaining value
//! and, when present, the work tag. Refills always use the original input.
use super::{
    Blake3Compression, CompressionOracle, F128, FLAGS_FS_SQUEEZE, check_pow_words, positions,
};

/// Counter-mode keyed XOF reader on a finalized `(cv, block)` query.
pub struct XofCursor {
    cv: [u32; 8],
    block: [u32; 16],
    pub(super) next_cv: [u32; 8],
    words: [u32; 16],
    pos: usize,
    end: usize,
    next_counter: u64,
}

impl XofCursor {
    #[inline]
    pub(super) fn start(
        cv: [u32; 8],
        block: [u32; 16],
        pow_bits: u32,
        oracle: &mut impl CompressionOracle,
    ) -> Option<Self> {
        let words = oracle.compress_xof(&cv, &block, 0, 64, FLAGS_FS_SQUEEZE);
        if !check_pow_words(words[14], words[15], pow_bits) {
            return None;
        }
        Some(Self {
            cv,
            block,
            next_cv: words[..8].try_into().unwrap(),
            words,
            pos: 8,
            end: if pow_bits > 0 { 14 } else { 16 },
            next_counter: 1,
        })
    }

    #[inline]
    pub(super) fn read(&mut self, oracle: &mut impl CompressionOracle) -> u64 {
        if self.pos == self.end {
            self.words = oracle.compress_xof(
                &self.cv,
                &self.block,
                self.next_counter,
                64,
                FLAGS_FS_SQUEEZE,
            );
            self.next_counter += 1;
            self.pos = 0;
            self.end = 16;
        }
        let lo = self.words[self.pos];
        let hi = self.words[self.pos + 1];
        self.pos += 2;
        u64::from(lo) | (u64::from(hi) << 32)
    }

    /// A work tag leaves three limbs in counter zero, so a field can straddle a refill.
    pub(super) fn fields(
        &mut self,
        count: usize,
        oracle: &mut impl CompressionOracle,
    ) -> Vec<F128> {
        let mut values = Vec::with_capacity(count);
        while values.len() < count {
            values.push(F128::new(self.read(oracle), self.read(oracle)));
        }
        values
    }

    pub fn read_f128_vec(&mut self, count: usize) -> Vec<F128> {
        self.fields(count, &mut Blake3Compression)
    }

    pub(super) fn positions(
        &mut self,
        log_n: usize,
        count: usize,
        oracle: &mut impl CompressionOracle,
    ) -> Option<Vec<usize>> {
        let mask = (1usize << log_n) - 1;
        assert!(count <= mask + 1);
        let mut xs = Vec::with_capacity(count);
        // The wire allows 64 draws per nonce, including duplicates.
        let mut remaining = 64;
        while xs.len() < count {
            if remaining == 0 {
                return None;
            }
            remaining -= 1;
            positions::insert(&mut xs, self.read(oracle) as usize & mask);
        }
        Some(xs)
    }

    pub(crate) fn read_positions(&mut self, log_n: usize, count: usize) -> Option<Vec<usize>> {
        self.positions(log_n, count, &mut Blake3Compression)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::tests::TestOracle;

    #[test]
    fn exact_stop_and_exhaustion() {
        for (last, expected) in [(3, Some(vec![1, 2, 3])), (2, None)] {
            let mut calls = Vec::new();
            let mut oracle = TestOracle(|_, _, counter: u64, len, flags| {
                assert_eq!((len, flags), (64, 24));
                calls.push(counter);
                assert!(counter <= 8);
                let mut block = [2; 16];
                if counter == 0 {
                    block[8] = 1;
                    block[15] = 0;
                }
                if counter == 8 {
                    block[8] = last; // draw 64
                    block[10] = 4; // too late
                }
                block
            });
            let mut cursor = XofCursor::start([0; 8], [0; 16], 18, &mut oracle).unwrap();
            assert_eq!(cursor.positions(4, 3, &mut oracle), expected);
            assert_eq!(cursor.read(&mut oracle) & 15, 4);
            assert_eq!(calls, (0..9).collect::<Vec<_>>());
        }
        let mut cursor = XofCursor::start(
            [0; 8],
            [0; 16],
            18,
            &mut TestOracle(|_, _, _, _, _| [0; 16]),
        )
        .unwrap();
        let mut no_refill = TestOracle(|_, _, _, _, _| unreachable!());
        assert_eq!(cursor.positions(4, 0, &mut no_refill), Some(vec![]));
        assert_eq!(cursor.positions(4, 1, &mut no_refill), Some(vec![0]));
        assert_eq!(cursor.pos, 10);
    }
}
