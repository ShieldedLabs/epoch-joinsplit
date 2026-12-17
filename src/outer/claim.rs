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
        accumulate_monomial_weights, boolean_to_0inf_coords, eq_eval, eq_table, eq_table_boolean,
        eq_table_scaled,
    },
    outer::{FoldedClaim, LinearClaim, MaskSchedule, layout::MaskWeights},
    sumcheck::sum_linear_pairs,
};

#[allow(dead_code)]
pub(crate) enum Application<'a> {
    Prove(LinearClaim),
    Verify(FoldedClaim<'a>),
}

struct Link<'a> {
    code: &'a Encoder,
    positions: Vec<usize>,
    weights: Vec<F128>,
    depth: usize,
}

pub(super) struct Running<'a> {
    pub(super) audit: Option<super::rank::Audit>,
    app: Application<'a>,
    target: F128,
    alpha: F128,
    masks: MaskWeights<'a>,
    pub folds: Vec<F128>,
    probes: Vec<(Evaluation, F128)>,
    links: Vec<Link<'a>>,
}
impl<'a> Running<'a> {
    pub fn start(
        mut app: Application<'a>,
        masks: MaskWeights<'a>,
        mu: F128,
        alpha: F128,
    ) -> Result<Self, String> {
        if alpha == F128::ZERO {
            return Err("zero mask coefficient".into());
        }
        let target = match &mut app {
            Application::Prove(c) => {
                masks.install(&mut c.q, alpha)?;
                c.target
            }
            Application::Verify(c) => c.target,
        };
        Ok(Self {
            audit: matches!(app, Application::Prove(_)).then(Default::default),
            app,
            target: target.xor(mu.mul(alpha)),
            alpha,
            folds: Vec::with_capacity(super::WORD_LOG - TERMINAL.ilog2() as usize),
            masks,
            probes: vec![],
            links: vec![],
        })
    }

    pub fn record(
        &mut self,
        masks: &MaskSchedule,
        anchors: &[Evaluation],
        fresh: &[Vec<F128>],
        r: F128,
        lanes: usize,
    ) -> Result<(), String> {
        if let (Some(audit), Application::Prove(c)) = (&mut self.audit, &self.app) {
            #[cfg(feature = "rs-privacy-trial")]
            audit.capture(&c.q, anchors, fresh, r);
            audit.record(masks, &c.q, anchors, fresh, r, lanes)?;
        }
        Ok(())
    }

    pub fn polynomial(&self, word: &[F128]) -> Vec<F128> {
        let Application::Prove(c) = &self.app else {
            unreachable!()
        };
        let [a, b, d] = sum_linear_pairs(word, &c.q, true);
        debug_assert_eq!(b.xor(d), self.target);
        vec![a, d]
    }

    pub fn fold(&mut self, poly: &[F128], r: F128) {
        // g(0)+g(1)=target fixes the linear coefficient.
        self.target = crate::sumcheck::evaluate_linear_round(self.target, poly[0], poly[1], r);
        self.folds.push(r);
        if let Application::Prove(c) = &mut self.app {
            super::fold(&mut c.q, r);
        }
    }

    pub fn mix(&mut self, eqs: Vec<Evaluation>, weights: &[F128]) {
        assert_eq!(eqs.len(), weights.len());
        for (e, &w) in eqs.into_iter().zip(weights) {
            self.target = self.target.xor(w.mul(e.value));
            if let Application::Prove(c) = &mut self.app {
                if let Some((scale, coords)) = boolean_to_0inf_coords(&e.point) {
                    accumulate_monomial_weights(&mut c.q, &coords, w.mul(scale), true);
                } else {
                    xor_slice_into(&mut c.q, &eq_table_scaled(&e.point, w));
                }
            } else {
                self.probes.push((e, w));
            }
        }
    }

    pub fn link(
        &mut self,
        code: &'a Encoder,
        positions: Vec<usize>,
        values: &[F128],
        weights: &[F128],
    ) {
        self.target = self.target.xor(dot(values, weights));
        if let Application::Prove(c) = &mut self.app {
            accumulate_transpose(&mut c.q, &code.domain, &positions, weights, &[]);
        } else {
            self.links.push(Link {
                code,
                positions,
                weights: weights.to_vec(),
                depth: self.folds.len(),
            });
        }
    }

    pub fn finish(self, h: &[F128]) -> Result<(), String> {
        #[cfg(feature = "rs-privacy-trial")]
        if let Some(audit) = self.audit {
            audit.replay(&self.masks)?;
        }
        let actual = match self.app {
            Application::Prove(c) => dot(&c.q, h),
            Application::Verify(c) => {
                let eq = eq_table(&self.folds);
                let mut y = (c.eval_linear_terminal)(h, &eq)
                    .xor(self.alpha.mul(self.masks.terminal(h, &eq)));
                for (e, w) in self.probes {
                    let (prefix, suffix) =
                        e.point.split_at(e.point.len() - TERMINAL.ilog2() as usize);
                    let rem = &self.folds[self.folds.len() - prefix.len()..];
                    y = y.xor(w.mul(eq_eval(prefix, rem)).mul(dot(h, &eq_table(suffix))));
                }
                let mut coeffs = vec![F128::ZERO; h.len()];
                for l in self.links {
                    accumulate_transpose(
                        &mut coeffs,
                        &l.code.domain,
                        &l.positions,
                        &l.weights,
                        &self.folds[l.depth..],
                    );
                }
                y.xor(dot(h, &coeffs))
            }
        };
        if actual != self.target {
            return Err("outer final linear equation failed".into());
        }
        Ok(())
    }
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
