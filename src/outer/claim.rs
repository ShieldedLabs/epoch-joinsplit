//! Dense prover coefficients and the verifier's deferred representation
//! of the same linear claim. Only the verifier needs the bridge offset.
use super::{
    TERMINAL,
    encoder::{Encoder, accumulate_transpose},
    probes::{Evaluation, dot},
};
use crate::{
    F128,
    eq::{accumulate_weights, eq_eval, eq_table_boolean, eq_table_scaled},
    outer::{LinearClaim, layout::MaskWeights},
    sumcheck::sum_linear_pairs,
};

pub(super) struct Running {
    claim: LinearClaim,
    pending: Vec<F128>,
}

impl Running {
    #[cfg(test)]
    pub(super) fn coefficients(&self) -> &[F128] {
        &self.claim.q
    }

    pub fn start(
        mut claim: LinearClaim,
        masks: MaskWeights<'_>,
        mu: F128,
        alpha: F128,
    ) -> Result<Self, String> {
        if alpha == F128::ZERO {
            return Err("zero mask coefficient".into());
        }
        masks.install(&mut claim.q, alpha)?;
        claim.target = claim.target.xor(mu.mul(alpha));
        Ok(Self {
            claim,
            pending: Vec::new(),
        })
    }

    pub fn polynomial(&self, word: &[F128]) -> [F128; 2] {
        let [a, b, d] = sum_linear_pairs(word, &self.claim.q, true);
        debug_assert_eq!(b.xor(d), self.claim.target);
        [a, d]
    }

    // The equation carried into this round must read the odd half
    // after fixing the exit. Its coefficient vanishes exactly at r.
    pub fn projects(&self, r: F128) -> bool {
        !self.pending.contains(&r)
    }

    pub fn fold(&mut self, [a, d]: [F128; 2], r: F128) {
        // g(0)+g(1)=target fixes the linear coefficient.
        self.claim.target = crate::sumcheck::evaluate_linear_round(self.claim.target, a, d, r);
        super::fold(&mut self.claim.q, r);
    }

    pub fn mix(&mut self, eqs: Vec<Evaluation>, weights: &[F128]) {
        assert_eq!(eqs.len(), weights.len());
        self.pending.clear();
        for (e, &w) in eqs.into_iter().zip(weights) {
            self.pending.push(e.point[0]);
            self.claim.target = self.claim.target.xor(w.mul(e.value));
            accumulate_weights(&mut self.claim.q, &e.point, w, true, eq_table_scaled);
        }
    }

    pub fn link(
        &mut self,
        code: &Encoder,
        z: F128,
        positions: &[usize],
        values: &[F128],
        weights: &[F128],
    ) {
        self.claim.target = self.claim.target.xor(dot(values, weights));
        accumulate_transpose(&mut self.claim.q, &code.domain, positions, weights);
        for (src, a) in code.corrections(positions, weights, z) {
            self.claim.q[src] = self.claim.q[src].xor(a);
        }
    }

    pub fn finish(self, h: &[F128]) -> Result<(), String> {
        if dot(&self.claim.q, h) != self.claim.target {
            return Err("outer final linear equation failed".into());
        }
        Ok(())
    }
}

struct Link {
    positions: Vec<usize>,
    weights: Vec<F128>,
    split: usize,
    depth: usize,
}

impl Link {
    fn value(&self, code: &Encoder, h: &[F128], folds: &[F128], z: F128) -> F128 {
        let tail = &folds[self.depth..];
        let weights = &self.weights[self.split..];
        let y = code.domain.folded_sum(h, &self.positions, weights, tail);
        let eq = eq_table_boolean(tail);
        let low = code.low_weights(&self.positions, weights);
        Self::correct(code.schedule(), h, z, &eq, &low, y)
    }

    fn correct(
        taps: super::shear::Taps,
        h: &[F128],
        z: F128,
        eq: &[F128],
        low: &[F128; 64],
        mut y: F128,
    ) -> F128 {
        let mut j = 0;
        while j < taps.count {
            let src = taps.source(j);
            let a = z.mul(low[j]);
            y = y.xor(a.mul(eq[src % eq.len()]).mul(h[src / eq.len()]));
            j += 1;
        }
        y
    }
}

/// The verifier defers each contribution until it knows the remaining folds.
pub(crate) struct Deferred {
    pub target: F128,
    pub folds: Vec<F128>,
    probes: Vec<(Evaluation, F128)>,
    links: Vec<Link>,
}

impl Deferred {
    pub(super) fn new(target: F128) -> Self {
        Self {
            target,
            folds: Vec::with_capacity(super::WORD_LOG - super::floor_log2(TERMINAL)),
            probes: Vec::new(),
            links: Vec::with_capacity(super::STAGES.len() - 1),
        }
    }

    pub(super) fn mix(&mut self, mut eqs: Vec<Evaluation>, weights: &[F128]) {
        assert_eq!(eqs.len(), weights.len());
        let mut i = 0;
        while i < eqs.len() {
            let e = &mut eqs[i];
            let w = weights[i];
            self.target = self.target.xor(w.mul(e.value));
            let point = std::mem::replace(&mut e.point, Vec::new());
            self.probes.push((
                Evaluation {
                    point,
                    value: e.value,
                },
                w,
            ));
            i += 1;
        }
    }

    /// Retire the projected equations first, then keep the position
    /// weights for the terminal transpose. Reuse the draw allocation.
    pub(super) fn combine(
        &mut self,
        pending: Vec<Evaluation>,
        positions: Vec<usize>,
        values: &[F128],
        weights: Vec<F128>,
    ) {
        let split = pending.len();
        self.mix(pending, &weights[..split]);
        self.target = self.target.xor(dot(values, &weights[split..]));
        self.links.push(Link {
            positions,
            weights,
            split,
            depth: self.folds.len(),
        });
    }

    fn probes_value(&self, h: &[F128]) -> F128 {
        let mut y = F128::ZERO;
        let mut i = 0;
        while i < self.probes.len() {
            let (e, w) = &self.probes[i];
            let (prefix, suffix) = e
                .point
                .split_at(e.point.len() - super::floor_log2(TERMINAL));
            let rem = &self.folds[self.folds.len() - prefix.len()..];
            y = y.xor(
                w.mul(eq_eval(prefix, rem))
                    .mul(dot(h, &eq_table_boolean(suffix))),
            );
            i += 1;
        }
        y
    }

    pub(crate) fn terminal(
        &self,
        encoders: &[Encoder; super::STAGES.len()],
        z: F128,
        mask_weights: &MaskWeights<'_>,
        alpha: F128,
        h: &[F128],
        eq: &[F128],
    ) -> F128 {
        // Match the two transitions in Key::verify_stages.
        let [first, second, _] = encoders;
        assert_eq!(self.links.len(), 2);
        alpha
            .mul(mask_weights.terminal(h, eq))
            .xor(self.probes_value(h))
            .xor(self.links[0].value(first, h, &self.folds, z))
            .xor(self.links[1].value(second, h, &self.folds, z))
    }
}
