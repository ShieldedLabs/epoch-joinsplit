//! Terminal disclosure. The 27 projected entry answers and five projected
//! fresh answers are 32 linear equations. Send coordinates 32..128 only.
use super::{
    TERMINAL,
    exchange::Exchange,
    probes::{Evaluation, dot},
};
use crate::{F128, eq::eq_table_boolean, field::PrecompR};

pub(super) fn exchange(
    io: &mut Exchange<'_>,
    pending: &[Evaluation],
    word: Option<&[F128]>,
) -> Result<Vec<F128>, String> {
    let count = pending.len();
    let tail = io.fields(TERMINAL - count, word.map(|w| w[count..].to_vec()))?;
    let h = reconstruct(pending, &tail).map_err(String::from)?;
    if let Some(w) = word
        && h != w
    {
        return Err("terminal reconstruction mismatch".into());
    }
    Ok(h)
}

fn build_augmented_matrix(eqs: &[Evaluation], tail: &[F128]) -> Vec<F128> {
    let n = eqs.len();
    let stride = n + 1;
    let mut a = Vec::with_capacity(n * stride);
    let mut r = 0usize;
    while r < n {
        let weights = eq_table_boolean(&eqs[r].point);
        let rhs = eqs[r].value.xor(dot(&weights[n..], tail));
        let mut c = 0usize;
        while c < n {
            a.push(weights[c]);
            c += 1;
        }
        a.push(rhs);
        r += 1;
    }
    a
}

fn find_pivot_row(a: &[F128], n: usize, stride: usize, j: usize) -> Option<usize> {
    let mut pivot_row = j;
    while pivot_row < n {
        if a[pivot_row * stride + j] != F128::ZERO {
            return Some(pivot_row);
        }
        pivot_row += 1;
    }
    None
}

fn swap_rows_from(a: &mut [F128], stride: usize, row_a: usize, row_b: usize, start_col: usize) {
    if row_a == row_b {
        return;
    }
    let mut c = start_col;
    while c < stride {
        let tmp = a[row_a * stride + c];
        a[row_a * stride + c] = a[row_b * stride + c];
        a[row_b * stride + c] = tmp;
        c += 1;
    }
}

fn scale_row_from(a: &mut [F128], stride: usize, row: usize, start_col: usize, inv: &PrecompR) {
    let mut c = start_col;
    while c < stride {
        a[row * stride + c] = inv.mul(a[row * stride + c]);
        c += 1;
    }
}

fn eliminate_row_from(
    a: &mut [F128],
    stride: usize,
    pivot_row: usize,
    target_row: usize,
    start_col: usize,
    pre: &PrecompR,
) {
    let mut c = start_col;
    while c < stride {
        let pv = a[pivot_row * stride + c];
        a[target_row * stride + c] = a[target_row * stride + c].xor(pre.mul(pv));
        c += 1;
    }
}

fn eliminate_column(a: &mut [F128], n: usize, stride: usize, j: usize) {
    let mut i = 0usize;
    while i < n {
        if i != j {
            let factor = a[i * stride + j];
            if factor != F128::ZERO {
                let pre = PrecompR::new(factor);
                eliminate_row_from(a, stride, j, i, j, &pre);
            }
        }
        i += 1;
    }
}

pub(crate) fn reconstruct(eqs: &[Evaluation], tail: &[F128]) -> Result<Vec<F128>, &'static str> {
    let n = eqs.len();
    let stride = n + 1;
    let mut a = build_augmented_matrix(eqs, tail);
    // Public pivoting, with no attacker-selected indices or retry bits.
    let mut j = 0usize;
    while j < n {
        let Some(pivot_row) = find_pivot_row(&a, n, stride, j) else {
            return Err("singular terminal OOD system");
        };
        swap_rows_from(&mut a, stride, j, pivot_row, j);
        let inv = PrecompR::new(a[j * stride + j].inv().unwrap());
        scale_row_from(&mut a, stride, j, j, &inv);
        eliminate_column(&mut a, n, stride, j);
        j += 1;
    }
    let mut h = Vec::with_capacity(n + tail.len());
    let mut i = 0usize;
    while i < n {
        h.push(a[i * stride + n]);
        i += 1;
    }
    let mut t = 0usize;
    while t < tail.len() {
        h.push(tail[t]);
        t += 1;
    }
    Ok(h)
}

#[cfg(test)]
mod tests {
    use super::*;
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
    }
}
