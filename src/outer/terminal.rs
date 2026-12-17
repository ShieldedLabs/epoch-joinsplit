//! Terminal disclosure. The 27 projected entry answers and five projected
//! fresh answers are 32 linear equations. Send coordinates 32..128 only.
use super::{
    exchange::Exchange,
    probes::{Evaluation, dot},
};
use crate::{F128, eq::eq_table_boolean, field::PrecompR};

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
    let mut system = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        let probe = &eqs[i];
        let mut weights = eq_table_boolean(&probe.point);
        let rhs = probe.value.xor(dot(&weights[n..], tail));
        weights.truncate(n);
        weights.push(rhs);
        system.push(weights);
        i += 1;
    }
    if !echelon(&mut system, n) {
        return Err("singular terminal OOD system");
    }

    // Full rank in a square system gives a unit diagonal.
    let mut word = Vec::with_capacity(n + tail.len());
    word.resize(n, F128::ZERO);
    let mut i = n;
    while i > 0 {
        i -= 1;
        let line = &system[i];
        word[i] = line[n].xor(dot(&line[i + 1..n], &word[i + 1..]));
    }
    word.extend_from_slice(tail);
    Ok(word)
}

/// Normalize pivots and clear the entries below them. Only the first
/// `columns` may supply pivots. Any appended right-hand side follows the
/// same operations. Return whether every equation got a pivot.
pub(super) fn echelon(a: &mut [Vec<F128>], columns: usize) -> bool {
    if a.is_empty() {
        return true;
    }
    let mut i = 0;
    let mut j = 0;
    while j < columns {
        let mut k = i;
        while k < a.len() && a[k][j] == F128::ZERO {
            k += 1;
        }
        if k < a.len() {
            a.swap(i, k);
            eliminate(a, i, j);
            i += 1;
            if i == a.len() {
                return true;
            }
        }
        j += 1;
    }
    false
}

fn eliminate(a: &mut [Vec<F128>], i: usize, j: usize) {
    let (top, rest) = a.split_at_mut(i + 1);
    let pivot = &mut top[i];
    let inv = PrecompR::new(pivot[j].inv().unwrap());
    let mut k = j;
    while k < pivot.len() {
        pivot[k] = inv.mul(pivot[k]);
        k += 1;
    }
    let mut r = 0;
    while r < rest.len() {
        let line = &mut rest[r];
        let c = PrecompR::new(line[j]);
        let mut k = j;
        while k < pivot.len() {
            line[k] = line[k].xor(c.mul(pivot[k]));
            k += 1;
        }
        r += 1;
    }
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
