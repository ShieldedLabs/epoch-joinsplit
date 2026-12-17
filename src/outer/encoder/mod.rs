//! Stream Reed–Solomon evaluation blocks into Merkle caps.
mod butterfly;
mod cap;
pub(crate) mod domain;
mod kernel;
pub(super) use kernel::xor_slice_into;

use super::Stage;
use crate::{
    F128,
    commitment::{Blake3Merkle as H, MerkleHasher, merkle::Digest},
    eq::{accumulate_monomial_gf64_batch, monomial_weights_gf64},
    field::{Gf64Reducer, PrecompGf64},
    phase_buffer::PhaseBuffer,
};
use cap::Cap;
use domain::Domain;
use rayon::prelude::*;

pub(crate) struct Encoder {
    pub shape: Stage,
    pub id: u16,
    pub(crate) domain: Domain,
}

pub(crate) struct Commitment {
    cap: Cap,
}

impl Commitment {
    pub fn root(&self) -> Digest {
        self.cap.root()
    }
    pub fn open(&self, encoder: &Encoder, word: &[F128], q: &[usize]) -> (Vec<F128>, Vec<Digest>) {
        self.cap.open(encoder, word, q)
    }
}

/// Add the weighted query functionals to the existing coefficients.
/// Folding contracts the low coordinates into the scale of each query.
pub(super) fn accumulate_transpose(
    dst: &mut [F128],
    domain: &Domain,
    q: &[usize],
    weights: &[F128],
    folds: &[F128],
) {
    assert_eq!(q.len(), weights.len());
    assert_eq!(dst.len(), 1 << (domain.tw.len() - folds.len()));
    let mut claims = Vec::with_capacity(q.len());
    for (&pos, &w) in q.iter().zip(weights) {
        let mut coords = domain.coords(pos, 0, domain.tw.len());
        let scale = folds
            .iter()
            .zip(coords.drain(..folds.len()))
            .fold(w, |a, (&s, x)| a.mul(F128::ONE.xor(s.mul_gf64(1 ^ x))));
        claims.push((coords, scale));
    }
    accumulate_monomial_gf64_batch(dst, &claims, true);
}

impl Encoder {
    pub fn new(id: u16, shape: Stage) -> Self {
        Self {
            id,
            domain: Domain::new(shape.n(), shape.k),
            shape,
        }
    }

    fn block_leaves(&self) -> usize {
        // Stream quarters when they hold at least one 64-leaf Merkle subtree.
        let k = self.shape.k;
        if k / 4 >= 64 { k / 4 } else { k }
    }

    fn encode_block(&self, msg: &[F128], pos: usize, buf: &mut [F128]) {
        let width = self.shape.width();
        // Small messages fit in one block. A single transform then produces
        // all sibling subtrees together, without reconstructing each separately.
        if buf.len() == msg.len() {
            buf.copy_from_slice(msg);
        } else {
            butterfly::contract(&self.domain, msg, width, pos, buf);
        }
        butterfly::descend(
            &self.domain,
            width,
            pos,
            self.block_leaves().ilog2() as usize,
            buf,
        );
    }

    // Stream the commitment blocks again without hashing or retaining the tree.
    #[cfg(feature = "rs-privacy-trial")]
    pub(in crate::outer) fn check_leaves(
        &self,
        msg: &[F128],
        positions: &[usize],
        hidden: bool,
    ) -> bool {
        let width = self.shape.width();
        let block = self.block_leaves();
        let mut buf = PhaseBuffer::zeroed_field(block * width);
        for pos in (0..self.shape.n()).step_by(block) {
            self.encode_block(msg, pos, &mut buf);
            for (i, leaf) in buf.chunks_exact(width).enumerate() {
                let opened = positions.binary_search(&(pos + i)).is_ok();
                if (opened || hidden) && opened != leaf.iter().all(|&x| x == F128::ZERO) {
                    return false;
                }
            }
        }
        true
    }

    pub fn commit(&self, msg: &[F128]) -> Commitment {
        let width = self.shape.width();
        assert_eq!(msg.len(), width * self.shape.k);

        let mut roots = vec![[0; 32]; self.shape.n() / 64];
        let block = self.block_leaves();
        roots
            .par_chunks_exact_mut(block / 64)
            .enumerate()
            .for_each_init(
                // Release the encoding workspace before the next proving phase.
                || PhaseBuffer::zeroed_field(block * width),
                |buf, (i, out)| {
                    let pos = i * block;
                    self.encode_block(msg, pos, buf);
                    H::hash_encoded_caps(self.id, pos as u64, width, 6, buf, out);
                },
            );
        Commitment {
            cap: Cap::new(roots),
        }
    }

    fn subtree(&self, msg: &[F128], pos: usize, out: &mut [F128]) {
        let width = self.shape.width();
        let weights = monomial_weights_gf64(&self.domain.coords(pos, 6, self.domain.tw.len()));
        let red = Gf64Reducer::new();
        // The first weight is one. Add its chunk at the final reduction.
        let size = out.len();
        let (first, rest) = msg.split_at(size);
        let mut chunks = rest.chunks_exact(size);
        debug_assert_eq!(chunks.len(), weights.len() - 1);

        // Combine four products per pass over the unreduced accumulators.
        let mut acc = vec![PrecompGf64::new(0).mul_unred(F128::ZERO); size];
        let (groups, tail) = weights[1..].as_chunks::<4>();
        for &scales in groups {
            let terms = scales.map(|w| (PrecompGf64::new(w), chunks.next().unwrap()));
            for (i, sum) in acc.iter_mut().enumerate() {
                for (w, src) in terms {
                    *sum = sum.add(w.mul_unred(src[i]));
                }
            }
        }
        for (src, &scale) in chunks.zip(tail) {
            let w = PrecompGf64::new(scale);
            for (a, &x) in acc.iter_mut().zip(src) {
                *a = a.add(w.mul_unred(x));
            }
        }
        for ((dst, &x), a) in out.iter_mut().zip(first).zip(acc) {
            *dst = red.xor_reduce(x, a);
        }
        butterfly::descend(&self.domain, width, pos, 6, out);
    }

    pub fn terminal_value(&self, word: &[F128], pos: usize) -> F128 {
        self.domain.terminal_value(word, pos)
    }

    #[cfg(test)]
    fn transpose(&self, q: &[usize], weights: &[F128], folds: &[F128]) -> Vec<F128> {
        let mut result = vec![F128::ZERO; self.shape.k >> folds.len()];
        accumulate_transpose(&mut result, &self.domain, q, weights, folds);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        commitment::verify_multiproof, eq::eq_table, outer::probes::dot,
        sumcheck::fold_layer_in_place,
    };

    // Compare against direct evaluation without shared butterfly kernels.
    use crate::field::gf64_mul;
    fn dense_root(enc: &Encoder, word: &[F128]) -> Digest {
        use crate::commitment::merkle::blake3::{hash_leaf_portable, hash_parent_portable};
        let s = enc.shape;
        let evaluate = |pos: usize, input: &[F128]| {
            // Compute normalized subspace polynomials directly, independently of the FFT.

            let coords: Vec<_> = (0..s.k.ilog2())
                .map(|i| {
                    let product =
                        |x: usize| (0..1 << i).fold(1, |p, j| gf64_mul(p, (x ^ j) as u64));
                    gf64_mul(
                        product(pos),
                        crate::field::gf64_inv(product(1 << i)).unwrap(),
                    )
                })
                .collect();
            let w = monomial_weights_gf64(&coords);
            let mut out = vec![F128::ZERO; s.width()];
            for (coeff, scale) in input.chunks_exact(s.width()).zip(w) {
                for (v, &x) in out.iter_mut().zip(coeff) {
                    *v = v.xor(x.mul_gf64(scale));
                }
            }
            out
        };
        let mut hashes = Vec::new();
        for pos in 0..s.n() {
            hashes.push(hash_leaf_portable(enc.id, pos as u64, &evaluate(pos, word)));
        }
        while hashes.len() > 1 {
            hashes = hashes
                .chunks_exact(2)
                .map(|p| hash_parent_portable(&p[0], &p[1]))
                .collect();
        }
        hashes[0]
    }

    #[test]
    fn streamed_commitment_and_folded_links_match_dense_evaluations() {
        // Cover whole blocks, streamed quarters and grouped subtree reconstruction.
        for k in [64, 128, 256, 1024] {
            check_streamed_commitment(k);
        }
    }

    // Compare the dual after every remaining fold to explicit dense folds.
    fn check_streamed_commitment(k: usize) {
        let s = Stage {
            k,
            log_n: 10,
            anchors: 2,
            fresh: &[2; 4],
            queries: 7,
            query_bits: 0,
            fold_bits: 0,
        };
        let enc = Encoder::new(1, s);
        let field = |i: usize| F128::new((i + 23) as u64, (19 * i * i + 77) as u64);
        let word: Vec<_> = (0..s.k * s.width()).map(field).collect();
        let mut col: Vec<_> = word.iter().step_by(s.width()).copied().collect();
        let commit = |n| crate::composition::build_qos_pool(n).install(|| enc.commit(&word));
        let cap = commit(4);
        assert_eq!(cap.root(), commit(1).root());
        assert_eq!(cap.root(), dense_root(&enc, &word));
        let q = [0, 1, 63, 64, 255, 256, 1023];
        let (leaves, path) = cap.open(&enc, &word, &q);
        assert!(verify_multiproof::<H>(
            1,
            s.log_n,
            s.width(),
            &cap.root(),
            &q,
            &leaves,
            &path
        ));
        assert!(!verify_multiproof::<H>(
            0,
            s.log_n,
            s.width(),
            &cap.root(),
            &q,
            &leaves,
            &path
        ));
        assert!(!verify_multiproof::<H>(
            1,
            s.log_n,
            s.width(),
            &cap.root(),
            &q,
            &leaves,
            &path[..path.len() - 1]
        ));
        let coeffs = q.map(field);
        let vals: Vec<_> = leaves.iter().step_by(s.width()).copied().collect();
        let mut dual = enc.transpose(&q, &coeffs, &[]);
        assert_eq!(dot(&col, &dual), dot(&vals, &coeffs));
        let mut accumulated = col.clone();
        accumulate_transpose(&mut accumulated, &enc.domain, &q, &coeffs, &[]);
        assert!(
            accumulated
                .iter()
                .zip(&dual)
                .zip(&col)
                .all(|((&v, &d), &c)| v == c.xor(d))
        );
        let folds = (0..k.ilog2() as usize).map(field).collect::<Vec<_>>();
        for (j, &r) in folds.iter().enumerate() {
            fold_layer_in_place(&mut dual, r, false);
            assert_eq!(dual, enc.transpose(&q, &coeffs, &folds[..j + 1]));
        }
        let eq = eq_table(&folds[..4]);
        for (c, x) in col.iter_mut().zip(word.chunks_exact(16)) {
            *c = dot(&eq, x);
        }
        let ys: Vec<_> = leaves.chunks_exact(16).map(|x| dot(&eq, x)).collect();
        assert_eq!(
            dot(&col, &enc.transpose(&q, &coeffs, &[])),
            dot(&ys, &coeffs)
        );
    }
}
