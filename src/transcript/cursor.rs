//! Counter-mode squeeze. The first half of counter zero belongs to the
//! next chaining value. A work tag, when present, reserves its final limb.
use super::{check_pow_words, positions};
use crate::{F128, compression::CompressionOracle};

/// The same input is used for every counter, including refills
/// after the next chaining value is already known.
pub(super) struct Input {
    pub cv: [u32; 8],
    pub block: [u32; 16],
}

impl Input {
    #[inline(always)]
    fn squeeze(
        &self,
        counter: u64,
        xof: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
    ) -> [u32; 16] {
        xof(&self.cv, &self.block, counter, 64, super::FLAGS_FS_SQUEEZE)
    }

    #[inline(always)]
    pub(super) fn squeeze_oracle<O: CompressionOracle>(
        &self,
        counter: u64,
        oracle: &mut O,
    ) -> [u32; 16] {
        oracle.compress_xof(&self.cv, &self.block, counter, 64, super::FLAGS_FS_SQUEEZE)
    }
}

pub(super) struct Cursor {
    words: [u32; 16],
    pos: usize,
    end: usize,
    next_counter: u64,
}

impl Cursor {
    #[inline]
    pub(super) fn start(
        pow_bits: u32,
        input: &Input,
        squeeze: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
    ) -> Option<([u32; 8], Self)> {
        let w = input.squeeze(0, squeeze);
        if !check_pow_words(w[14], w[15], pow_bits) {
            return None;
        }
        let next_cv = [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]];
        Some((
            next_cv,
            Self {
                words: w,
                pos: 8,
                end: if pow_bits > 0 { 14 } else { 16 },
                next_counter: 1,
            },
        ))
    }

    #[inline]
    pub(super) fn read(
        &mut self,
        input: &Input,
        squeeze: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
    ) -> u64 {
        if self.pos == self.end {
            self.words = input.squeeze(self.next_counter, squeeze);
            self.next_counter += 1;
            self.pos = 0;
            self.end = 16;
        }
        let lo = self.words[self.pos];
        let hi = self.words[self.pos + 1];
        self.pos += 2;
        (lo as u64) | ((hi as u64) << 32)
    }

    /// A single field trial. The tag is checked before any continuation
    /// counter. The caller commits the new CV only after the field filter.
    #[inline]
    #[allow(dead_code)]
    pub(super) fn field_trial<T>(
        pow_bits: u32,
        count: usize,
        input: &Input,
        squeeze: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
        make: impl Fn(u64, u64) -> T,
    ) -> Option<([u32; 8], Vec<T>)> {
        let Some((next, mut cursor)) = Self::start(pow_bits, input, squeeze) else {
            return None;
        };
        Some((next, cursor.read_fields(count, input, squeeze, make)))
    }

    /// A tag can leave an odd number of limbs in counter zero. Read the
    /// two halves separately so a field can straddle the first refill.
    #[inline]
    pub(super) fn read_fields<T>(
        &mut self,
        count: usize,
        input: &Input,
        squeeze: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
        make: impl Fn(u64, u64) -> T,
    ) -> Vec<T> {
        let mut fields = Vec::with_capacity(count);
        while fields.len() < count {
            let lo = self.read(input, squeeze);
            let hi = self.read(input, squeeze);
            fields.push(make(lo, hi));
        }
        fields
    }

    #[inline]
    #[allow(dead_code)]
    fn position(
        &mut self,
        mask: usize,
        input: &Input,
        squeeze: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
    ) -> usize {
        (self.read(input, squeeze) as usize) & mask
    }

    #[allow(dead_code)]
    pub(super) fn positions(
        &mut self,
        log_n: usize,
        count: usize,
        mut remaining: usize,
        input: &Input,
        squeeze: &mut impl FnMut(&[u32; 8], &[u32; 16], u64, u32, u32) -> [u32; 16],
    ) -> Option<Vec<usize>> {
        let mask = (1usize << log_n) - 1;
        assert!(count <= mask + 1);
        let mut xs = Vec::with_capacity(count);
        while xs.len() < count {
            if remaining == 0 {
                return None;
            }
            remaining -= 1;
            positions::insert(&mut xs, self.position(mask, input, squeeze));
        }
        Some(xs)
    }

    #[inline]
    pub(super) fn start_oracle<O: CompressionOracle>(
        pow_bits: u32,
        input: &Input,
        oracle: &mut O,
    ) -> Option<([u32; 8], Self)> {
        let w = input.squeeze_oracle(0, oracle);
        if !check_pow_words(w[14], w[15], pow_bits) {
            return None;
        }
        let next_cv = [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]];
        Some((
            next_cv,
            Self {
                words: w,
                pos: 8,
                end: if pow_bits > 0 { 14 } else { 16 },
                next_counter: 1,
            },
        ))
    }

    #[inline]
    pub(super) fn read_oracle<O: CompressionOracle>(
        &mut self,
        input: &Input,
        oracle: &mut O,
    ) -> u64 {
        if self.pos == self.end {
            self.words = input.squeeze_oracle(self.next_counter, oracle);
            self.next_counter += 1;
            self.pos = 0;
            self.end = 16;
        }
        let lo = self.words[self.pos];
        let hi = self.words[self.pos + 1];
        self.pos += 2;
        (lo as u64) | ((hi as u64) << 32)
    }

    #[inline]
    pub(super) fn read_fields_oracle<O: CompressionOracle>(
        &mut self,
        count: usize,
        input: &Input,
        oracle: &mut O,
    ) -> Vec<F128> {
        let mut fields = Vec::with_capacity(count);
        while fields.len() < count {
            let lo = self.read_oracle(input, oracle);
            let hi = self.read_oracle(input, oracle);
            fields.push(F128::new(lo, hi));
        }
        fields
    }

    #[inline]
    pub(super) fn field_trial_oracle<O: CompressionOracle>(
        pow_bits: u32,
        count: usize,
        input: &Input,
        oracle: &mut O,
    ) -> Option<([u32; 8], Vec<F128>)> {
        let Some((next, mut cursor)) = Self::start_oracle(pow_bits, input, oracle) else {
            return None;
        };
        Some((next, cursor.read_fields_oracle(count, input, oracle)))
    }

    #[inline]
    fn position_oracle<O: CompressionOracle>(
        &mut self,
        mask: usize,
        input: &Input,
        oracle: &mut O,
    ) -> usize {
        (self.read_oracle(input, oracle) as usize) & mask
    }

    pub(super) fn positions_oracle<O: CompressionOracle>(
        &mut self,
        log_n: usize,
        count: usize,
        mut remaining: usize,
        input: &Input,
        oracle: &mut O,
    ) -> Option<Vec<usize>> {
        let mask = (1usize << log_n) - 1;
        assert!(count <= mask + 1);
        let mut xs = Vec::with_capacity(count);
        while xs.len() < count {
            if remaining == 0 {
                return None;
            }
            remaining -= 1;
            let pos = self.position_oracle(mask, input, oracle);
            positions::insert(&mut xs, pos);
        }
        Some(xs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_stop_and_exhaustion() {
        let input = Input {
            cv: [0; 8],
            block: [0; 16],
        };
        for (last, expected) in [(3, Some(vec![1, 2, 3])), (2, None)] {
            let mut calls = Vec::new();
            let mut squeeze = |_: &[u32; 8], _: &[u32; 16], counter: u64, len, flags| {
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
            };
            let (_, mut cursor) = Cursor::start(18, &input, &mut squeeze).unwrap();
            assert_eq!(cursor.positions(4, 3, 64, &input, &mut squeeze), expected);
            assert_eq!(cursor.read(&input, &mut squeeze) & 15, 4);
            assert_eq!(calls, (0..9).collect::<Vec<_>>());
        }
        let (_, mut cursor) = Cursor::start(18, &input, &mut |_, _, _, _, _| [0; 16]).unwrap();
        assert_eq!(
            cursor.positions(4, 0, 0, &input, &mut |_, _, _, _, _| unreachable!()),
            Some(vec![])
        );
        assert_eq!(
            cursor.positions(4, 1, 64, &input, &mut |_, _, _, _, _| unreachable!()),
            Some(vec![0])
        );
        assert_eq!(cursor.pos, 10);
    }
}
