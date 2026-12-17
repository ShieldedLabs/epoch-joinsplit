//! Test the recovered direction against the sender's full computations.
//! No reduced matrices or interpolation results enter this check.
use super::*;
use crate::{
    outer::{WORD_LEN, probes::endpoints},
    sumcheck::{fold_layer_in_place, sum_linear_pairs},
};

struct Step {
    q: Row,
    anchors: Vec<Row>,
    fresh: Vec<Row>,
    r: F128,
}

#[derive(Default)]
pub(super) struct Tape {
    steps: Vec<Step>,
    pub(super) queries: Vec<Vec<usize>>,
}

impl Tape {
    pub(super) fn capture(&mut self, q: &[F128], anchors: &[Evaluation], fresh: &[Row], r: F128) {
        self.steps.push(Step {
            q: q.to_vec(),
            anchors: anchors.iter().map(|a| a.point.clone()).collect(),
            fresh: fresh.to_vec(),
            r,
        });
    }

    pub(super) fn check(&self, key: &Key, weights: &MaskWeights, direction: &[F128]) {
        let mut w = vec![F128::ZERO; WORD_LEN];
        let addresses = weights.schedule.marked_addresses();
        assert_eq!(weights.schedule.total_masks, direction.len());
        for (j, &v) in addresses.zip(direction) {
            w[j] = v;
        }
        assert_eq!(weights.evaluate(|i| w[i]), F128::ZERO);
        assert_eq!(self.queries.len(), key.encoders.len());
        let mut steps = self.steps.iter();
        for (code, pos) in key.encoders.iter().zip(&self.queries) {
            assert!(code.check_leaves(&w, pos));
            for _ in code.shape.fresh {
                let step = steps.next().unwrap();
                let [a, _, c] = sum_linear_pairs(&w, &step.q, true);
                assert_eq!([a, c], [F128::ZERO; 2]);
                for p in &step.anchors {
                    assert_eq!(endpoints(&w, &[p[1..].to_vec()]), [F128::ZERO; 2]);
                }
                assert!(endpoints(&w, &step.fresh).iter().all(|&v| v == F128::ZERO));
                fold_layer_in_place(&mut w, step.r, true);
            }
        }
        assert!(steps.next().is_none());
        assert_eq!(w, [F128::ZERO; TERMINAL]);
    }
}
