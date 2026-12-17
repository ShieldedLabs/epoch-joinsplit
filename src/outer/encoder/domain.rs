//! Normalized subspace polynomials for ordinary Reed–Solomon evaluation.
use crate::field::{F128, gf64_inv as inv, gf64_mul as mul};
pub(crate) struct Domain {
    pub tw: Vec<Vec<u64>>,
}

impl Domain {
    // s_i vanishes on span(e_0,...,e_{i-1}), s_i(e_i)=1.
    // The product of the s_i selected by the bits of j has degree j.
    pub fn new(n: usize, k: usize) -> Self {
        assert!(k.is_power_of_two() && n.is_power_of_two() && 64 <= k && k <= n);
        let mut basis: Vec<_> = (0..n.ilog2()).map(|i| 1u64 << i).collect();
        let mut tw = Vec::new();
        for i in 0..k.ilog2() as usize {
            assert_eq!(basis[i], 1);
            let mut layer = vec![0; n >> (i + 1)];
            for (b, &v) in basis[i + 1..].iter().enumerate() {
                let len = 1 << b;
                for j in 0..len {
                    layer[len + j] = layer[j] ^ v;
                }
            }
            tw.push(layer);
            if i + 1 < basis.len() {
                let next = |x| mul(x, x) ^ x;
                let scale = inv(next(basis[i + 1])).unwrap();
                for x in &mut basis[i + 1..] {
                    *x = mul(next(*x), scale);
                }
            }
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
        let weights = crate::eq::monomial_weights_gf64(&coords);
        let mut acc = crate::field::PrecompGf64::new(0).mul_unred(F128::ZERO);
        let mut i = 0usize;
        while i < word.len() {
            acc = acc.add(crate::field::PrecompGf64::new(weights[i]).mul_unred(word[i]));
            i += 1;
        }
        crate::field::Gf64Reducer::new().reduce(acc)
    }
}
