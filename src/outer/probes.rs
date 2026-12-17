//! Stage entry and one-step projection of multilinear evaluation equations.
use super::{Stage, exchange::Exchange};
pub(super) use crate::field::dot;
use crate::{
    F128,
    eq::{boolean_to_0inf_coords, eq_table, eval_even_odd_monomial},
    field::UnredAcc,
    sumcheck::fold_layer_in_place,
};
use rayon::prelude::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Evaluation {
    pub point: Vec<F128>,
    pub value: F128,
}

pub(super) fn build_evaluations(mut points: Vec<Vec<F128>>, values: Vec<F128>) -> Vec<Evaluation> {
    assert_eq!(points.len(), values.len());
    let mut out = Vec::with_capacity(points.len());
    let mut i = 0;
    while i < points.len() {
        out.push(Evaluation {
            point: std::mem::replace(&mut points[i], Vec::new()),
            value: values[i],
        });
        i += 1;
    }
    out
}

pub(super) fn project_evaluations(live: &mut [Evaluation], r: F128, slopes: &[F128]) {
    assert_eq!(live.len(), slopes.len());
    let mut i = 0;
    while i < live.len() {
        let e = &mut live[i];
        let a = e.point.remove(0);
        e.value = e.value.xor(r.xor(a).mul(slopes[i]));
        i += 1;
    }
}

pub(super) fn fresh(mut points: Vec<Vec<F128>>, answers: &[F128], r: F128) -> Vec<Evaluation> {
    assert_eq!(answers.len(), 2 * points.len());
    let mut out = Vec::with_capacity(points.len());
    let mut i = 0;
    while i < points.len() {
        let a = answers[2 * i];
        let b = answers[2 * i + 1];
        out.push(Evaluation {
            point: std::mem::replace(&mut points[i], Vec::new()),
            value: a.xor(r.mul(a.xor(b))),
        });
        i += 1;
    }
    out
}

// Contract all high variables once. All later slopes use only this short
// vector, with exactly one entry per interleaved column.
fn summary(word: &[F128], width: usize, suffix: &[F128]) -> Vec<F128> {
    let weights = eq_table(suffix);
    word.par_chunks(8192)
        .zip_eq(weights.par_chunks(8192 / width))
        .map(|(piece, ws)| {
            let mut part = vec![UnredAcc::default(); width];
            for (leaf, &w) in piece.chunks_exact(width).zip(ws) {
                for (a, &x) in part.iter_mut().zip(leaf) {
                    a.mac(x, w);
                }
            }
            part
        })
        .reduce_with(|mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x = x.add(y);
            }
            a
        })
        .unwrap()
        .into_iter()
        .map(UnredAcc::reduce)
        .collect()
}

pub(super) struct Anchors {
    pub live: Vec<Evaluation>,
    summaries: Vec<Vec<F128>>,
}

impl Anchors {
    pub fn enter(io: &mut Exchange, s: Stage, word: &[F128]) -> Self {
        let points = io.points(s.anchors, s.dim());
        let depth = s.fresh.len();
        let summaries: Vec<_> = points
            .par_iter()
            .map(|p| summary(word, s.width(), &p[depth..]))
            .collect();
        let values: Vec<_> = summaries
            .iter()
            .zip(&points)
            .map(|(a, p)| dot(a, &eq_table(&p[..depth])))
            .collect();
        io.fields(&values);
        Self {
            live: build_evaluations(points, values),
            summaries,
        }
    }

    pub fn slopes(&self) -> Vec<F128> {
        self.summaries
            .iter()
            .zip(&self.live)
            .map(|(a, e)| {
                let weights = eq_table(&e.point[1..a.len().ilog2() as usize]);
                let mut acc = UnredAcc::default();
                for (pair, w) in a.chunks_exact(2).zip(weights) {
                    acc.mac(pair[0].xor(pair[1]), w);
                }
                acc.reduce()
            })
            .collect()
    }

    pub fn project(&mut self, r: F128, slopes: &[F128]) {
        project_evaluations(&mut self.live, r, slopes);
        for a in &mut self.summaries {
            fold_layer_in_place(a, r, false);
        }
    }
}

pub(super) fn endpoints(word: &[F128], points: &[Vec<F128>]) -> Vec<F128> {
    points
        .par_iter()
        .map(|p| {
            if let Some((scale, coords)) = boolean_to_0inf_coords(p) {
                let (u, v) = eval_even_odd_monomial(word, &coords, true);
                [u.mul(scale), v.mul(scale)]
            } else {
                // Boolean coordinates are valid draws, including 1.
                let mut a = [UnredAcc::default(); 2];
                for (v, w) in word.chunks_exact(2).zip(eq_table(p)) {
                    a[0].mac(v[0], w);
                    a[1].mac(v[1], w);
                }
                a.map(UnredAcc::reduce)
            }
        })
        .collect::<Vec<_>>()
        .into_flattened()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::STAGES;
    // Coverage is a statement about *random* field draws. These three
    // permissible first-round points have identical normalized readings
    // on the odd masks, yet their differences span two word coordinates.
    // One public linear claim cannot account for both differences.
    #[test]
    fn odd_endpoint_coverage_can_fail_on_exceptional_draws() {
        use crate::outer::MaskSchedule;
        let stage = STAGES[0];
        assert!(stage.fresh[0] >= 3);
        let point: Vec<_> = (0..stage.dim() - 1)
            .map(|i| F128::new(i as u64, 1))
            .collect();
        let weights = |p: &[F128]| {
            let table = eq_table(p);
            let scale = table[0].inv().unwrap();
            move |j: usize| table[j].mul(scale)
        };
        let base = weights(&point);
        let layout = MaskSchedule::build();
        for bit in [10, 11] {
            let mut other = point.clone();
            other[bit] = F128::new(0, 2);
            let changed = weights(&other);
            for i in layout.marked_addresses().filter(|i| i % 2 == 1) {
                assert_eq!(changed(i / 2), base(i / 2));
            }
            for j in [10, 11] {
                assert!(!layout.is_marked(2 * (1 << j) + 1));
                assert_eq!(changed(1 << j) != base(1 << j), bit == j);
            }
        }
    }

    #[test]
    fn live_slopes_and_fresh_pairs_agree_with_direct_evaluation() {
        for stage in STAGES {
            let mut w: Vec<_> = (0..(stage.width() * 128))
                .map(|i| F128::new((17 * i + 1) as u64, (i * i + 77) as u64))
                .collect();
            let mut p: Vec<_> = (0..w.len().ilog2())
                .map(|j| F128::new(j as u64, 8))
                .collect();
            p[1] = F128::ONE;
            p[2] = F128::ZERO;
            let a = summary(&w, stage.width(), &p[stage.fresh.len()..]);
            let mut anchors = Anchors {
                live: vec![Evaluation {
                    value: dot(&a, &eq_table(&p[..stage.fresh.len()])),
                    point: p,
                }],
                summaries: vec![a],
            };
            for j in 0..stage.fresh.len() {
                let e = &anchors.live[0];
                assert_eq!(dot(&w, &eq_table(&e.point)), e.value);
                let points = vec![e.point[1..].to_vec()];
                let pairs = endpoints(&w, &points);
                let r = F128::new(101, j as u64);
                let fresh = fresh(points, &pairs, r);
                anchors.project(r, &anchors.slopes());
                fold_layer_in_place(&mut w, r, false);
                assert_eq!(fresh[0].value, anchors.live[0].value);
                assert_eq!(fresh[0].value, dot(&w, &eq_table(&fresh[0].point)));
            }
        }
    }
}
