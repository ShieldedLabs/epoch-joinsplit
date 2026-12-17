//! Sparse allocation shared by the private masks and their public coefficients.
use crate::{
    field::{F128, UnredAcc},
    transcript::{ChannelError, VerifierChannel},
};

/// Contiguous strided run `[start, end)` with mark condition `(addr & ((1 << log_stride) - 1)) == 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MarkRun {
    pub start: usize,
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

impl MaskSchedule {
    pub(crate) const COUNTS: [usize; 13] =
        [456, 236, 124, 68, 319, 194, 105, 58, 216, 143, 89, 62, 50];

    pub(crate) fn build() -> Self {
        let counts = Self::COUNTS;
        let total_folds = counts.len();
        assert!(counts.windows(2).all(|m| m[0].div_ceil(2) <= m[1]));
        let mut runs = Vec::with_capacity(total_folds + 1);
        let mut start = 0;
        for (log_stride, count) in counts.into_iter().enumerate() {
            let end = count << (log_stride + 1);
            if start < end {
                runs.push(MarkRun {
                    start,
                    end,
                    log_stride,
                });
                start = end;
            }
        }
        assert!(start < super::WORD_LEN);
        runs.push(MarkRun {
            start,
            end: super::WORD_LEN,
            log_stride: total_folds,
        });
        Self {
            log_word_len: super::WORD_LOG,
            total_folds,
            minimal_window: start,
            total_masks: super::TERMINAL + counts.iter().sum::<usize>(),
            runs,
        }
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
            if addr >= run.start && addr < run.end {
                return (addr & ((1usize << run.log_stride) - 1)) == 0;
            }
        }
        false
    }

    /// Canonical transcript order. Runs are disjoint and increasing.
    pub(crate) fn marked_addresses(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.total_masks);
        let mut r = 0usize;
        while r < self.runs.len() {
            let run = self.runs[r];
            let step = 1usize << run.log_stride;
            let mut addr = run.start;
            while addr < run.end {
                out.push(addr);
                addr += step;
            }
            r += 1;
        }
        out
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

/// Terminal evaluation includes the contribution of the public prefix.
pub struct FoldedClaim<'a> {
    pub eval_linear_terminal: Box<dyn Fn(&[F128], &[F128]) -> F128 + 'a>,
    pub target: F128,
}

pub(crate) fn draw_mask_weights(
    schedule: &MaskSchedule,
    channel: &mut impl VerifierChannel,
) -> Result<Vec<F128>, ChannelError> {
    channel.verify_and_sample_vec(0, 0, schedule.total_masks)
}

pub(crate) fn eval_mask_terminal(
    schedule: &MaskSchedule,
    weights: &[F128],
    h: &[F128],
    eq: &[F128],
) -> F128 {
    let e = schedule.total_folds;
    let mask = (1usize << e) - 1;
    assert_eq!(eq.len(), 1usize << e);
    assert_eq!(h.len(), schedule.terminal_len());
    let addrs = schedule.marked_addresses();
    assert_eq!(addrs.len(), weights.len());
    let mut sum = UnredAcc::default();
    let mut idx = 0usize;
    while idx < addrs.len() {
        let addr = addrs[idx];
        sum.mac(weights[idx], h[addr >> e].mul(eq[addr & mask]));
        idx += 1;
    }
    sum.reduce()
}

/// One fresh public field per marked address, including possible zeros.
/// The same draw determines μ, the prover coefficients and the terminal check.
pub(crate) struct MaskWeights<'a> {
    pub(crate) schedule: &'a MaskSchedule,
    pub(crate) weights: Vec<F128>,
}

impl<'a> MaskWeights<'a> {
    pub(crate) fn draw(
        schedule: &'a MaskSchedule,
        channel: &mut impl VerifierChannel,
    ) -> Result<Self, ChannelError> {
        let weights = draw_mask_weights(schedule, channel)?;
        Ok(Self { schedule, weights })
    }

    fn entries(&self) -> impl Iterator<Item = (usize, F128)> + '_ {
        self.schedule
            .marked_addresses()
            .into_iter()
            .zip(self.weights.iter().copied())
    }

    pub fn evaluate(&self, at: impl Fn(usize) -> F128) -> F128 {
        let mut sum = UnredAcc::default();
        let mut idx = 0usize;
        let mut r = 0usize;
        while r < self.schedule.runs.len() {
            let run = self.schedule.runs[r];
            let step = 1usize << run.log_stride;
            let mut addr = run.start;
            while addr < run.end {
                sum.mac(self.weights[idx], at(addr));
                idx += 1;
                addr += step;
            }
            r += 1;
        }
        sum.reduce()
    }

    pub fn install(&self, q: &mut [F128], alpha: F128) -> Result<(), String> {
        if q.len() != self.schedule.word_len() {
            return Err("LinearClaim q length mismatch".into());
        }
        for (i, w) in self.entries() {
            if q[i] != F128::ZERO {
                return Err(format!("q[{i}] is nonzero on reserved ZK mask slot"));
            }
            q[i] = alpha.mul(w);
        }
        Ok(())
    }

    /// Pull the terminal word back through the same folds used by the bridge.
    pub fn terminal(&self, h: &[F128], eq: &[F128]) -> F128 {
        eval_mask_terminal(self.schedule, &self.weights, h, eq)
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
        assert_eq!(indices.len(), 2248);
        assert!(
            schedule
                .marked_addresses()
                .into_iter()
                .eq(indices.iter().copied())
        );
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
