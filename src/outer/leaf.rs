//! Recover the omitted first lane from the same projection used by the prover.
use crate::{F128, eq::eq_table_boolean, field::dot};

pub(super) struct Projection {
    weights: Vec<F128>,
    inverse: F128,
}

impl Projection {
    pub fn new(folds: &[F128]) -> Option<Self> {
        let weights = eq_table_boolean(folds);
        let inverse = weights[0].inv()?;
        Some(Self { weights, inverse })
    }

    pub fn reconstruct(&self, folded: F128, sent: &[F128], leaf: &mut [F128]) {
        leaf[0] = folded.xor(dot(&self.weights[1..], sent)).mul(self.inverse);
        leaf[1..].copy_from_slice(sent);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{eq::eq_table, outer::STAGES};

    #[test]
    fn native_projection_matches_prover_weights() {
        for stage in STAGES {
            let depth = stage.fresh.len();
            let challenges: Vec<_> = (0..depth as u64)
                .map(|i| F128::new(37 + i, u64::MAX - 5 * i))
                .collect();
            let weights = eq_table(&challenges);
            let projection = Projection::new(&challenges).unwrap();
            assert_eq!(weights[0].mul(projection.inverse), F128::ONE);

            // Include each coordinate alone to detect a lane permutation.
            let mut dst = vec![F128::ONE; stage.width()];
            for (j, &folded) in weights.iter().enumerate() {
                let mut expected = vec![F128::ZERO; stage.width()];
                expected[j] = F128::ONE;
                projection.reconstruct(folded, &expected[1..], &mut dst);
                assert_eq!(dst, expected);
            }
            for i in 0..depth {
                let mut singular = challenges.clone();
                singular[i] = F128::ONE;
                assert!(Projection::new(&singular).is_none());
            }
        }
    }
}
