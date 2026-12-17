//! One linear claim. The prover adds each batch to the dense coefficients
//! before the next round. The verifier keeps it until all folds are known.
use super::{
    Stage, TERMINAL,
    encoder::{Encoder, accumulate_transpose},
    layout::MaskWeights,
    probes::{self, Evaluation},
};
use crate::{
    F128,
    eq::{accumulate_monomial_weights, boolean_to_0inf_coords, eq_eval, eq_table_boolean},
    field::dot,
    sumcheck::evaluate_linear_round,
};

struct Link<'a> {
    code: &'a Encoder,
    positions: Vec<usize>,
    weights: Vec<F128>,
    depth: usize,
}

pub(crate) struct Claim<'a> {
    pub target: F128,
    pub folds: Vec<F128>,
    probes: Vec<(Vec<F128>, F128)>,
    links: Vec<Link<'a>>,
}

pub(super) struct RoundInput<'a> {
    pub anchors: &'a [Evaluation],
    pub fresh: usize,
    pub dim: usize,
    pub coins: usize,
}

pub(super) struct Round {
    pub header: Vec<F128>, // constant, quadratic, then anchor slopes
    pub points: Vec<Vec<F128>>,
    pub pairs: Vec<F128>,
    pub coins: Vec<F128>,
}

impl<'a> Claim<'a> {
    pub(super) fn new(target: F128) -> Self {
        Self {
            target,
            folds: Vec::new(),
            probes: Vec::new(),
            links: Vec::new(),
        }
    }

    // Each side supplies the messages for a round. The schedule, projection
    // and decision to carry or mix the fresh equations are identical.
    pub(super) fn reduce<E: From<&'static str>>(
        &mut self,
        s: Stage,
        mut anchors: Vec<Evaluation>,
        mut exchange: impl FnMut(&mut Self, RoundInput<'_>) -> Result<Round, E>,
    ) -> Result<Vec<Evaluation>, E> {
        for (i, &z) in s.fresh.iter().enumerate() {
            let last = i + 1 == s.fresh.len();
            let input = RoundInput {
                anchors: &anchors,
                fresh: z,
                dim: s.dim() - 1 - i,
                coins: if last { 1 } else { 1 + z },
            };
            let msg = exchange(self, input)?;
            let r = msg.coins[0];
            self.folds.push(r);
            self.target = evaluate_linear_round(self.target, msg.header[0], msg.header[1], r);
            probes::project_evaluations(&mut anchors, r, &msg.header[2..]);
            let fresh = probes::fresh(msg.points, &msg.pairs, r);
            if last {
                // Only a subsequent link nonce can retire the exit equations.
                anchors.extend(fresh);
                return Ok(anchors);
            }
            self.mix(fresh, &msg.coins[1..]);
        }
        Err("empty stage schedule".into())
    }

    fn mix(&mut self, eqs: Vec<Evaluation>, weights: &[F128]) {
        assert_eq!(eqs.len(), weights.len());
        for (e, &w) in eqs.into_iter().zip(weights) {
            self.target = self.target.xor(w.mul(e.value));
            self.probes.push((e.point, w));
        }
    }

    pub(super) fn link(
        &mut self,
        code: &'a Encoder,
        pending: Vec<Evaluation>,
        positions: Vec<usize>,
        values: &[F128],
        mut weights: Vec<F128>,
    ) {
        let leaves = weights.split_off(pending.len());
        self.mix(pending, &weights);
        self.target = self.target.xor(dot(values, &leaves));
        self.links.push(Link {
            code,
            positions,
            weights: leaves,
            depth: self.folds.len(),
        });
    }

    // The odd half of each newly added equation must survive the next
    // projection. Return precisely the coordinates that would kill it.
    pub(super) fn materialize(&mut self, q: &mut [F128]) -> Result<Vec<F128>, String> {
        let mut excluded = Vec::with_capacity(self.probes.len());
        for (point, w) in self.probes.drain(..) {
            excluded.push(point[0]);
            let (scale, coords) =
                boolean_to_0inf_coords(&point).ok_or("degenerate outer evaluation")?;
            accumulate_monomial_weights(q, &coords, w.mul(scale), true);
        }
        for link in self.links.drain(..) {
            accumulate_transpose(q, &link.code.domain, &link.positions, &link.weights, &[]);
        }
        Ok(excluded)
    }

    pub(crate) fn terminal(
        &self,
        mask_weights: &MaskWeights<'_>,
        alpha: F128,
        h: &[F128],
        eq: &[F128],
    ) -> F128 {
        let mut y = alpha.mul(mask_weights.terminal(h, eq));
        for (point, w) in &self.probes {
            let (prefix, suffix) = point.split_at(point.len() - TERMINAL.ilog2() as usize);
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
