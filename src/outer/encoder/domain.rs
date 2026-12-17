//! Normalized subspace polynomials for ordinary Reed–Solomon evaluation.
use super::super::floor_log2;
use crate::field::{F128, gf64_inv as inv, gf64_mul as mul};
pub(crate) struct Domain {
    pub tw: Vec<Vec<u64>>,
}

// Evaluate a linear map on all sums of the given basis vectors.
fn layer(basis: &[u64]) -> Vec<u64> {
    let mut table = vec![0; 1 << basis.len()];
    let mut b = 0;
    while b < basis.len() {
        let v = basis[b];
        let len = 1 << b;
        let mut j = 0;
        while j < len {
            table[len + j] = table[j] ^ v;
            j += 1;
        }
        b += 1;
    }
    table
}

// Pass from s_i to s_(i+1), normalized at the next basis vector.
fn advance(basis: &mut [u64]) {
    fn next(x: u64) -> u64 {
        mul(x, x) ^ x
    }
    let scale = inv(next(basis[0])).unwrap();
    for x in basis.iter_mut() {
        *x = mul(next(*x), scale);
    }
}

impl Domain {
    // s_i vanishes on span(e_0,...,e_{i-1}), s_i(e_i)=1.
    // The product of the s_i selected by the bits of j has degree j.
    pub fn new(n: usize, k: usize) -> Self {
        assert!(k.is_power_of_two() && n.is_power_of_two() && 64 <= k && k <= n);
        let bits = floor_log2(n);
        let depth = floor_log2(k);
        let mut basis = Vec::with_capacity(bits);
        while basis.len() < bits {
            basis.push(1u64 << basis.len());
        }
        let mut tw = Vec::with_capacity(depth);
        let mut i = 0;
        while i < depth {
            assert_eq!(basis[i], 1);
            let tail = &mut basis[i + 1..];
            tw.push(layer(tail));
            if i + 1 < depth {
                advance(tail);
            }
            i += 1;
        }
        Self { tw }
    }

    pub fn coords(&self, i: usize, start: usize, end: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(end - start);
        let mut j = start;
        while j < end {
            let bit = ((i >> j) & 1) as u64;
            out.push(self.tw[j][i >> (j + 1)] ^ bit);
            j += 1;
        }
        out
    }

    pub(crate) fn terminal_values(&self, word: &[F128], positions: &[usize]) -> Vec<F128> {
        let mut values = Vec::with_capacity(positions.len());
        let mut i = 0;
        while i < positions.len() {
            values.push(self.terminal_value(word, positions[i]));
            i += 1;
        }
        values
    }

    fn terminal_value(&self, word: &[F128], pos: usize) -> F128 {
        let coords = self.coords(pos, 0, self.tw.len());
        Self::evaluate(word, &coords)
    }

    pub(crate) fn folded_sum(
        &self,
        word: &[F128],
        positions: &[usize],
        weights: &[F128],
        folds: &[F128],
    ) -> F128 {
        let mut y = F128::ZERO;
        let mut i = 0;
        while i < positions.len() {
            y = y.xor(self.folded_value(word, positions[i], folds, weights[i]));
            i += 1;
        }
        y
    }

    // Each fold contracts one monomial factor (1, x) against (1+r, r).
    // Evaluate the remaining factors on the same terminal word.
    fn folded_value(&self, word: &[F128], pos: usize, folds: &[F128], weight: F128) -> F128 {
        let coords = self.coords(pos, 0, self.tw.len());
        let (prefix, suffix) = coords.split_at(folds.len());
        let mut scale = weight;
        let mut i = 0;
        while i < folds.len() {
            scale = scale.mul(F128::ONE.xor(folds[i].mul_gf64(1 ^ prefix[i])));
            i += 1;
        }
        scale.mul(Self::evaluate(word, suffix))
    }

    fn evaluate(word: &[F128], coords: &[u64]) -> F128 {
        let weights = crate::eq::monomial_weights_gf64(coords);
        let mut acc = crate::field::PrecompGf64::new(0).mul_unred(F128::ZERO);
        let mut i = 0usize;
        while i < word.len() {
            acc = acc.add(crate::field::PrecompGf64::new(weights[i]).mul_unred(word[i]));
            i += 1;
        }
        crate::field::Gf64Reducer::new().reduce(acc)
    }
}
