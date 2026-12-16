//! Dense prover coefficients and the verifier's deferred representation
//! of the same linear claim. Only the verifier needs the bridge offset.
use super::{
    TERMINAL,
    encoder::{Encoder, xor_slice_into},
    probes::{Evaluation, dot},
    protocol::LinkRecord,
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

pub(crate) enum Application<'a> {
    Prove(LinearClaim),
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "test replay of the prover stage order")
    )]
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
            xor_slice_into(&mut c.q, &code.transpose(&positions, weights, &[]));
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
                for l in self.links {
                    let coeffs = l
                        .code
                        .transpose(&l.positions, &l.weights, &self.folds[l.depth..]);
                    y = y.xor(dot(h, &coeffs));
                }
                y
            }
        };
        if actual != self.target {
            return Err("outer final linear equation failed".into());
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_outer_terminal_terms(
    enc0_k: usize,

    enc0_domain: &super::encoder::domain::Domain,

    enc1_k: usize,

    enc1_domain: &super::encoder::domain::Domain,

    masks: &MaskSchedule,
    mask_weights: &[F128],
    alpha: F128,
    folds: &[F128],
    probes: &[(Evaluation, F128)],
    links: &[LinkRecord],
    h: &[F128],
    eq: &[F128],
) -> F128 {
    let mut y = alpha.mul(crate::outer::layout::eval_mask_terminal(
        masks,
        mask_weights,
        h,
        eq,
    ));
    let term_bits = super::floor_log2(TERMINAL);
    let mut p_idx = 0usize;
    while p_idx < probes.len() {
        let (ref e, w) = probes[p_idx];
        let pref_len = e.point.len() - term_bits;
        let prefix = &e.point[..pref_len];
        let suffix = &e.point[pref_len..];
        let rem = &folds[folds.len() - pref_len..];
        let suf_tbl = eq_table_boolean(suffix);
        y = y.xor(w.mul(eq_eval(prefix, rem)).mul(dot(h, &suf_tbl)));
        p_idx += 1;
    }
    let mut l_idx = 0usize;
    while l_idx < links.len() {
        let l = &links[l_idx];
        let coeffs = if l.stage_idx == 0 {
            super::encoder::transpose_folded_raw(
                enc0_k,
                enc0_domain,
                &l.positions,
                &l.weights,
                &folds[l.depth..],
            )
        } else {
            super::encoder::transpose_folded_raw(
                enc1_k,
                enc1_domain,
                &l.positions,
                &l.weights,
                &folds[l.depth..],
            )
        };
        y = y.xor(dot(h, &coeffs));
        l_idx += 1;
    }
    y
}
