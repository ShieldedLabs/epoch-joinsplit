//! Sparse allocation shared by the private masks and their public coefficients.
use crate::{
    field::{F128, UnredAcc},
    transcript::{ChannelError, VerifierChannel},
};

/// Strided run from the previous endpoint (initially zero) to `end`, exclusive.
/// Both endpoints are multiples of the stride.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MarkRun {
    pub end: usize,
    pub log_stride: usize,
}

/// Compact `O(E)` backward-marked ZK mask schedule over a flat Stage-0 vector of length `N = 2^log_word_len`.
///
/// Outside `[0, minimal_window)`, `is_marked(addr)` reduces to `(addr & ((1 << total_folds) - 1)) == 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskSchedule {
    pub log_word_len: usize,
    pub total_folds: usize,
    pub minimal_window: usize,
    pub total_masks: usize,
    pub runs: Vec<MarkRun>,
}

pub(crate) struct Marked<'a> {
    runs: &'a [MarkRun],
    next: usize,
}

impl Marked<'_> {
    fn dot(self, weights: &[F128], at: impl Fn(usize) -> F128) -> F128 {
        let mut sum = UnredAcc::default();
        for (i, addr) in self.enumerate() {
            sum.mac(weights[i], at(addr));
        }
        sum.reduce()
    }
}

impl Iterator for Marked<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        let (run, rest) = self.runs.split_first()?;
        let addr = self.next;
        self.next += 1 << run.log_stride;
        if self.next == run.end {
            self.runs = rest;
        }
        Some(addr)
    }
}

impl MaskSchedule {
    pub(crate) const COUNTS: [usize; 13] =
        [520, 260, 130, 69, 520, 260, 130, 65, 272, 144, 88, 60, 50];

    pub(crate) fn build() -> Self {
        let counts = Self::COUNTS;
        let total_folds = counts.len();
        let mut runs = Vec::with_capacity(total_folds + 1);
        let mut start = 0;
        let mut total_masks = super::TERMINAL;
        let mut log_stride = 0;
        while log_stride < total_folds {
            let count = counts[log_stride];
            let end = count << (log_stride + 1);
            // Each even child needed by the previous prefix is still covered.
            assert!(start <= end);
            if start < end {
                runs.push(MarkRun { end, log_stride });
                start = end;
            }
            total_masks += count;
            log_stride += 1;
        }
        assert!(start < super::WORD_LEN);
        runs.push(MarkRun {
            end: super::WORD_LEN,
            log_stride: total_folds,
        });
        let schedule = Self {
            log_word_len: super::WORD_LOG,
            total_folds,
            minimal_window: start,
            total_masks,
            runs,
        };
        let mut marks = 0;
        for _ in schedule.marked_addresses() {
            marks += 1;
        }
        assert_eq!(marks, schedule.total_masks);
        schedule
    }

    #[inline]
    pub const fn word_len(&self) -> usize {
        1usize << self.log_word_len
    }

    #[inline]
    pub const fn block_size(&self) -> usize {
        1usize << self.total_folds
    }

    #[inline]
    pub const fn terminal_len(&self) -> usize {
        self.word_len() >> self.total_folds
    }

    #[cfg(test)]
    pub fn is_marked(&self, addr: usize) -> bool {
        if addr >= self.minimal_window {
            return (addr & (self.block_size() - 1)) == 0;
        }
        for &run in &self.runs {
            if addr < run.end {
                return (addr & ((1usize << run.log_stride) - 1)) == 0;
            }
        }
        false
    }

    /// Canonical transcript order. Runs are disjoint and increasing.
    pub(crate) fn marked_addresses(&self) -> Marked<'_> {
        Marked {
            runs: &self.runs,
            next: 0,
        }
    }

    pub fn fill_masks_from_seed(&self, word: &mut [F128], seed: &[u8; 32]) {
        assert_eq!(word.len(), self.word_len());
        let mut stream = crate::blinding::BlindingStream::outer(seed);
        for i in self.marked_addresses() {
            word[i] = stream.next_field();
        }
    }
}

/// Claim that the dot product of q and the committed word equals target.
pub struct LinearClaim {
    pub q: crate::phase_buffer::PhaseBuffer<F128>,
    pub target: F128,
}

/// One fresh public field per marked address, including possible zeros.
/// The same draw determines μ, the prover coefficients and the terminal check.
pub(crate) struct MaskWeights<'a> {
    pub(crate) schedule: &'a MaskSchedule,
    pub(super) weights: Vec<F128>,
}

impl<'a> MaskWeights<'a> {
    pub(crate) fn draw(
        schedule: &'a MaskSchedule,
        channel: &mut impl VerifierChannel,
    ) -> Result<Self, ChannelError> {
        let weights = channel.verify_and_sample_vec(0, 0, schedule.total_masks)?;
        assert_eq!(weights.len(), schedule.total_masks);
        Ok(Self { schedule, weights })
    }

    pub fn evaluate(&self, at: impl Fn(usize) -> F128) -> F128 {
        self.schedule.marked_addresses().dot(&self.weights, at)
    }

    pub fn install(&self, q: &mut [F128], alpha: F128) -> Result<(), String> {
        if q.len() != self.schedule.word_len() {
            return Err("LinearClaim q length mismatch".into());
        }
        for (i, &w) in self.schedule.marked_addresses().zip(&self.weights) {
            if q[i] != F128::ZERO {
                return Err(format!("q[{i}] is nonzero on reserved ZK mask slot"));
            }
            q[i] = alpha.mul(w);
        }
        Ok(())
    }

    /// Pull the terminal word back through the same folds used by the bridge.
    pub fn terminal(&self, h: &[F128], eq: &[F128]) -> F128 {
        let e = self.schedule.total_folds;
        assert_eq!(eq.len(), self.schedule.block_size());
        assert_eq!(h.len(), self.schedule.terminal_len());
        self.evaluate(|addr| h[addr >> e].mul(eq[addr & (eq.len() - 1)]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eq::eq_table, outer::probes::dot, sumcheck::fold_layer_in_place, transcript::ChainedChannel,
    };

    #[test]
    fn public_weights_match_dense_folds() {
        let schedule = MaskSchedule::build();
        let mut prover = ChainedChannel::new([17; 32]);
        let mut verifier = prover;
        let weights = MaskWeights::draw(&schedule, &mut prover).unwrap();
        let replay = MaskWeights::draw(&schedule, &mut verifier).unwrap();
        let indices: Vec<_> = (0..schedule.word_len())
            .filter(|&i| schedule.is_marked(i))
            .collect();
        assert_eq!(indices.len(), 2696);
        assert!(schedule.marked_addresses().eq(indices.iter().copied()));
        assert_eq!(weights.weights, replay.weights);
        assert_eq!(prover, verifier);
        let mut dense = vec![F128::ZERO; schedule.word_len()];
        let alpha = F128::new(42, 7);
        weights.install(&mut dense, alpha).unwrap();
        let at = |i: usize| F128::new(i as u64, 123);
        let mut expected = UnredAcc::default();
        for &i in &indices {
            expected.mac(dense[i], at(i));
        }
        assert_eq!(alpha.mul(weights.evaluate(at)), expected.reduce());
        let h: Vec<_> = (0..schedule.terminal_len()).map(at).collect();
        for start in [F128::ZERO, F128::ONE, F128::new(98, 127)] {
            let folds: Vec<_> = (0..schedule.total_folds)
                .map(|i| start.xor(F128::new(i as u64, (i * i) as u64)))
                .collect();
            let mut values = dense.clone();
            for &r in &folds {
                fold_layer_in_place(&mut values, r, false);
            }
            assert_eq!(
                alpha.mul(replay.terminal(&h, &eq_table(&folds))),
                dot(&h, &values)
            );
        }
        dense[0] = F128::ONE;
        assert!(weights.install(&mut dense, alpha).is_err());
    }
}
