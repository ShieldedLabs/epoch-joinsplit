//! Binary projection and omission of lane zero for interleaved EC leaves.
use crate::F128;

/// At the start of a round the live prefix holds the previous projection.
/// Increasing indices keep both inputs alive until the pair is consumed.
fn fold_leaf(challenges: &[F128], leaf: &[F128]) -> F128 {
    let mut values = [F128::ZERO; 32];
    values[..leaf.len()].copy_from_slice(leaf);
    let mut len = leaf.len();
    let mut round = 0;
    while round < challenges.len() {
        let r = challenges[round];
        len /= 2;
        let mut i = 0;
        while i < len {
            let a = values[2 * i];
            values[i] = a.xor(r.mul(a.xor(values[2 * i + 1])));
            i += 1;
        }
        round += 1;
    }
    values[0]
}

pub(super) fn inverse_first_weight(challenges: &[F128]) -> Option<F128> {
    let mut weight = F128::ONE;
    let mut i = 0;
    while i < challenges.len() {
        weight = weight.mul(F128::ONE.xor(challenges[i]));
        i += 1;
    }
    weight.inv()
}

/// Reconstruct the authenticated tuple from the claimed fold and transmitted columns.
pub(super) fn reconstruct_leaf(
    challenges: &[F128],
    inverse: F128,
    folded: F128,
    sent: &[F128],
    leaf: &mut [F128],
) {
    leaf[0] = F128::ZERO;
    leaf[1..].copy_from_slice(sent);
    leaf[0] = folded.xor(fold_leaf(challenges, leaf)).mul(inverse);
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
            let inverse = inverse_first_weight(&challenges).unwrap();
            assert_eq!(weights[0].mul(inverse), F128::ONE);

            // Include each coordinate alone to detect a lane permutation.
            let mut dst = vec![F128::ONE; stage.width()];
            for (j, &folded) in weights.iter().enumerate() {
                let mut expected = vec![F128::ZERO; stage.width()];
                expected[j] = F128::ONE;
                reconstruct_leaf(&challenges, inverse, folded, &expected[1..], &mut dst);
                assert_eq!(dst, expected);
            }
            for i in 0..depth {
                let mut singular = challenges.clone();
                singular[i] = F128::ONE;
                assert!(inverse_first_weight(&singular).is_none());
            }
        }
    }
}
