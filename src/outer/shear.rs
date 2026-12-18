//! Triangular RS basis change at a stage with a successor.
//! Keep the original word for sumcheck and the public equation. Only the
//! RS evaluations and their duals change. See Review/Protocol/LinkShear.lean.
use super::{
    STAGES,
    encoder::{Encoder, domain::Domain},
};
use crate::{F128, eq::monomial_weights_gf64};

pub(super) struct Taps {
    pub count: usize,
    width: usize,
    offset: usize,
}

impl Taps {
    pub fn source(&self, j: usize) -> usize {
        let lanes = self.width - 3;
        2 * (self.width * (self.offset + j / lanes) + j % lanes) + 1
    }
}

impl Encoder {
    pub(super) fn schedule(&self) -> Taps {
        let next = STAGES[self.id as usize + 1];
        Taps {
            count: self.shape.queries,
            width: next.width() / 2,
            offset: next.queries,
        }
    }

    pub(super) fn taps(&self) -> impl Iterator<Item = (usize, usize)> {
        let taps = if self.id as usize + 1 < STAGES.len() {
            self.schedule()
        } else {
            Taps {
                count: 0,
                width: 0,
                offset: 0,
            }
        };
        (0..taps.count).map(move |j| (j, taps.source(j)))
    }

    // The source degrees are above the destination prefix. Applying
    // the same change twice restores the original word in characteristic two.
    pub(super) fn shear(&self, word: &mut [F128], z: F128) {
        let width = self.shape.width();
        for (j, src) in self.taps() {
            for lane in 0..width {
                let i = j * width + lane;
                word[i] = word[i].xor(z.mul(word[src * width + lane]));
            }
        }
    }

    // Only the first q coefficients contribute to the transpose update.
    // Both sides compute these same q weights without decoding a word.
    pub(super) fn low_weights(&self, positions: &[usize], weights: &[F128]) -> [F128; 64] {
        low_weights(&self.domain, positions, weights, self.shape.queries)
    }

    pub(super) fn corrections(
        &self,
        positions: &[usize],
        weights: &[F128],
        z: F128,
    ) -> impl Iterator<Item = (usize, F128)> {
        let low = self.low_weights(positions, weights);
        self.taps().map(move |(j, src)| (src, z.mul(low[j])))
    }
}

fn low_weights(domain: &Domain, positions: &[usize], weights: &[F128], count: usize) -> [F128; 64] {
    let mut low = [F128::ZERO; 64];
    let mut i = 0;
    while i < positions.len() {
        let basis = monomial_weights_gf64(&domain.coords(positions[i], 0, 6));
        low = add_weights(low, &basis, weights[i], count);
        i += 1;
    }
    low
}

fn add_weights(mut low: [F128; 64], basis: &[u64], weight: F128, count: usize) -> [F128; 64] {
    let mut j = 0;
    while j < count {
        low[j] = low[j].xor(weight.mul_gf64(basis[j]));
        j += 1;
    }
    low
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::encoder::accumulate_transpose;
    use crate::{eq::eq_table_boolean, field::dot, outer::TERMINAL};

    #[test]
    fn taps_match_both_recovery_links() {
        // Independent, closed forms for the two instances proved in Lean.
        // An incorrect permutation can still pass the transpose identity.
        let first = Encoder::new(0, STAGES[0]);
        let second = Encoder::new(1, STAGES[1]);
        let last = Encoder::new(2, STAGES[2]);
        let left = (0..56).map(|j| (j, 2 * (8 * (38 + j / 5) + j % 5) + 1));
        let right = (0..38).map(|j| (j, 2 * (16 * (11 + j / 13) + j % 13) + 1));
        assert!(first.taps().eq(left));
        assert!(second.taps().eq(right));
        assert!(last.taps().next().is_none());
    }

    #[test]
    fn old_openings_equal_both_transposes() {
        for id in 0..2 {
            let enc = Encoder::new(id, STAGES[id as usize]);
            let n = enc.shape.k;
            let q = enc.shape.queries;
            let taps: Vec<_> = enc.taps().collect();
            assert_eq!(taps.len(), q);
            assert!(
                taps.iter()
                    .all(|&(_, src)| (q..n).contains(&src) && src % 2 == 1)
            );
            assert!(taps.windows(2).all(|a| a[0].1 < a[1].1));
            let field = |i: usize| F128::new(i as u64 + 37, (i * i + 13) as u64);
            let positions: Vec<_> = (0..q).collect();
            let weights: Vec<_> = (0..q).map(field).collect();
            let tail: Vec<_> = (0..(n / TERMINAL).ilog2() as usize).map(field).collect();
            let eq = eq_table_boolean(&tail);
            let h: Vec<_> = (0..TERMINAL).map(field).collect();
            let col: Vec<_> = (0..n)
                .map(|i| h[i / eq.len()].mul(eq[i % eq.len()]))
                .collect();
            for z in [F128::ZERO, F128::ONE, field(91)] {
                let mut word = vec![F128::ZERO; n * enc.shape.width()];
                for (i, &x) in col.iter().enumerate() {
                    word[i * enc.shape.width()] = x;
                }
                enc.shear(&mut word, z);
                let shifted: Vec<_> = word.iter().step_by(enc.shape.width()).copied().collect();
                let expected = dot(&enc.domain.terminal_values(&shifted, &positions), &weights);
                enc.shear(&mut word, z);
                assert!(
                    word.iter()
                        .step_by(enc.shape.width())
                        .copied()
                        .eq(col.iter().copied())
                );
                let mut dual = vec![F128::ZERO; n];
                accumulate_transpose(&mut dual, &enc.domain, &positions, &weights);
                let mut deferred = enc.domain.folded_sum(&h, &positions, &weights, &tail);
                for (src, w) in enc.corrections(&positions, &weights, z) {
                    dual[src] = dual[src].xor(w);
                    deferred = deferred.xor(w.mul(col[src]));
                }
                assert_eq!(dot(&dual, &col), expected);
                assert_eq!(deferred, expected);
            }
        }
    }
}
