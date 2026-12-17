//! Terminal disclosure. The 27 projected entry answers and five projected
//! fresh answers are 32 linear equations. Send coordinates 32..128 only.
use super::{
    exchange::Exchange,
    probes::{Evaluation, dot},
    rank::echelon,
};
use crate::{F128, eq::eq_table_boolean};

pub(super) fn exchange(
    io: &mut Exchange,
    pending: &[Evaluation],
    word: &[F128],
) -> Result<(), String> {
    let tail = &word[pending.len()..];
    io.fields(tail);
    if reconstruct(pending, tail)? != word {
        return Err("terminal reconstruction mismatch".into());
    }
    Ok(())
}

pub(super) fn reconstruct(eqs: &[Evaluation], tail: &[F128]) -> Result<Vec<F128>, &'static str> {
    let n = eqs.len();
    // Move the disclosed coordinates to the right-hand side. Reuse each
    // equality table for the unknown coefficients and the adjusted answer.
    let mut system: Vec<_> = eqs
        .iter()
        .map(|eq| {
            let mut weights = eq_table_boolean(&eq.point);
            let rhs = eq.value.xor(dot(&weights[n..], tail));
            weights.truncate(n);
            weights.push(rhs);
            weights
        })
        .collect();
    if !echelon(&mut system, n) {
        return Err("singular terminal OOD system");
    }

    // Full rank in a square system gives a unit diagonal.
    let mut word = Vec::with_capacity(n + tail.len());
    word.resize(n, F128::ZERO);
    for (i, line) in system.iter().enumerate().rev() {
        word[i] = line[n].xor(dot(&line[i + 1..n], &word[i + 1..]));
    }
    word.extend_from_slice(tail);
    Ok(word)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconstructs_mixed_equations_with_a_nonzero_tail() {
        let word: Vec<_> = (1..=8).map(|i| F128::new(i, i * i)).collect();
        let eqs: Vec<_> = (0..4)
            .map(|i| {
                let point = vec![
                    F128::from_gf64(2 + (i & 1)),
                    F128::from_gf64(4 + (i >> 1)),
                    F128::new(5, 1),
                ];
                let value = dot(&word, &eq_table_boolean(&point));
                Evaluation { point, value }
            })
            .collect();
        assert_eq!(reconstruct(&eqs, &word[4..]).unwrap(), word);
    }

    #[test]
    fn pivot_recovery_and_singular_rejection() {
        let word: Vec<_> = (0..128).map(|j| F128::new(j, 7 * j)).collect();
        let mut eqs: Vec<_> = (0..32)
            .rev()
            .map(|i| Evaluation {
                point: (0..7)
                    .map(|b| F128::from_gf64(((i >> b) & 1) as u64))
                    .collect(),
                value: word[i],
            })
            .collect();
        assert_eq!(reconstruct(&eqs, &word[32..]).unwrap(), word);
        eqs[1].point = eqs[0].point.clone();
        assert!(reconstruct(&eqs, &word[32..]).is_err());
        // An inconsistent right-hand side cannot supply a missing pivot.
        eqs[1].value = eqs[1].value.xor(F128::ONE);
        assert!(reconstruct(&eqs, &word[32..]).is_err());
    }
}
