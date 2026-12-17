//! Dense prover coefficients and the verifier's deferred representation
//! of the same linear claim. Only the verifier needs the bridge offset.
use super::{
    TERMINAL,
    encoder::{Encoder, accumulate_transpose, xor_slice_into},
    probes::{Evaluation, dot},
};
use crate::{
    F128,
    eq::{
        accumulate_monomial_weights, boolean_to_0inf_coords, eq_eval, eq_table_boolean,
        eq_table_scaled,
    },
    outer::{LinearClaim, layout::MaskWeights},
    sumcheck::sum_linear_pairs,
};

pub(super) struct Running<'a> {
    pub audit: super::rank::Audit,
    claim: LinearClaim,
    masks: MaskWeights<'a>,
}

impl<'a> Running<'a> {
    pub fn start(
        mut claim: LinearClaim,
        masks: MaskWeights<'a>,
        mu: F128,
        alpha: F128,
    ) -> Result<Self, String> {
        if alpha == F128::ZERO {
            return Err("zero mask coefficient".into());
        }
        masks.install(&mut claim.q, alpha)?;
        claim.target = claim.target.xor(mu.mul(alpha));
        Ok(Self {
            audit: Default::default(),
            claim,
            masks,
        })
    }

    pub fn record(
        &mut self,
        anchors: &[Evaluation],
        fresh: &[Vec<F128>],
        r: F128,
        lanes: usize,
    ) -> Result<(), String> {
        #[cfg(feature = "rs-privacy-trial")]
        self.audit.capture(&self.claim.q, anchors, fresh, r);
        self.audit
            .record(self.masks.schedule, &self.claim.q, anchors, fresh, r, lanes)
    }

    pub fn polynomial(&self, word: &[F128]) -> [F128; 2] {
        let [a, b, d] = sum_linear_pairs(word, &self.claim.q, true);
        debug_assert_eq!(b.xor(d), self.claim.target);
        [a, d]
    }

    pub fn fold(&mut self, [a, d]: [F128; 2], r: F128) {
        // g(0)+g(1)=target fixes the linear coefficient.
        self.claim.target = crate::sumcheck::evaluate_linear_round(self.claim.target, a, d, r);
        super::fold(&mut self.claim.q, r);
    }

    pub fn mix(&mut self, eqs: Vec<Evaluation>, weights: &[F128]) {
        assert_eq!(eqs.len(), weights.len());
        for (e, &w) in eqs.into_iter().zip(weights) {
            self.claim.target = self.claim.target.xor(w.mul(e.value));
            if let Some((scale, coords)) = boolean_to_0inf_coords(&e.point) {
                accumulate_monomial_weights(&mut self.claim.q, &coords, w.mul(scale), true);
            } else {
                xor_slice_into(&mut self.claim.q, &eq_table_scaled(&e.point, w));
            }
        }
    }

    pub fn link(&mut self, code: &Encoder, positions: &[usize], values: &[F128], weights: &[F128]) {
        self.claim.target = self.claim.target.xor(dot(values, weights));
        accumulate_transpose(&mut self.claim.q, &code.domain, positions, weights, &[]);
    }

    pub fn finish(self, h: &[F128]) -> Result<(), String> {
        #[cfg(feature = "rs-privacy-trial")]
        self.audit.replay(&self.masks)?;
        if dot(&self.claim.q, h) != self.claim.target {
            return Err("outer final linear equation failed".into());
        }
        Ok(())
    }
}

struct Link<'a> {
    code: &'a Encoder,
    positions: Vec<usize>,
    weights: Vec<F128>,
    depth: usize,
}

/// The verifier defers each contribution until it knows the remaining folds.
pub(crate) struct Deferred<'a> {
    pub target: F128,
    pub folds: Vec<F128>,
    probes: Vec<(Evaluation, F128)>,
    links: Vec<Link<'a>>,
}

impl<'a> Deferred<'a> {
    pub(super) fn new(target: F128) -> Self {
        Self {
            target,
            folds: Vec::with_capacity(super::WORD_LOG - TERMINAL.ilog2() as usize),
            probes: Vec::new(),
            links: Vec::with_capacity(super::STAGES.len() - 1),
        }
    }

    pub(super) fn mix(&mut self, eqs: Vec<Evaluation>, weights: &[F128]) {
        assert_eq!(eqs.len(), weights.len());
        for (e, &w) in eqs.into_iter().zip(weights) {
            self.target = self.target.xor(w.mul(e.value));
            self.probes.push((e, w));
        }
    }

    pub(super) fn link(
        &mut self,
        code: &'a Encoder,
        positions: Vec<usize>,
        values: &[F128],
        weights: Vec<F128>,
    ) {
        self.target = self.target.xor(dot(values, &weights));
        self.links.push(Link {
            code,
            positions,
            weights,
            depth: self.folds.len(),
        });
    }

    pub(crate) fn terminal(
        &self,
        mask_weights: &MaskWeights<'_>,
        alpha: F128,
        h: &[F128],
        eq: &[F128],
    ) -> F128 {
        let mut y = alpha.mul(mask_weights.terminal(h, eq));
        for (e, w) in &self.probes {
            let (prefix, suffix) = e.point.split_at(e.point.len() - TERMINAL.ilog2() as usize);
            let rem = &self.folds[self.folds.len() - prefix.len()..];
            y = y.xor(
                w.mul(eq_eval(prefix, rem))
                    .mul(dot(h, &eq_table_boolean(suffix))),
            );
        }
        let mut coeffs = [F128::ZERO; TERMINAL];
        for link in &self.links {
            accumulate_transpose(
                &mut coeffs,
                &link.code.domain,
                &link.positions,
                &link.weights,
                &self.folds[link.depth..],
            );
        }
        y.xor(dot(h, &coeffs))
    }
}
