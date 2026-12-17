//! The only retained hashes are the 64-leaf subtree roots and their ancestors.
use super::Encoder;
use crate::{
    F128,
    commitment::{
        Blake3Merkle as H, MerkleHasher,
        merkle::{Digest, missing_siblings, subtree_lvl_offset},
    },
};
use rayon::prelude::*;

pub(crate) struct Cap(Vec<Vec<Digest>>);
impl Cap {
    pub fn root(&self) -> Digest {
        self.0.last().unwrap()[0]
    }

    pub(super) fn new(roots: Vec<Digest>) -> Self {
        let mut levels = vec![roots];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let mut next = vec![[0; 32]; prev.len() / 2];
            H::hash_level_serial(prev, &mut next);
            levels.push(next);
        }
        Self(levels)
    }

    pub fn open(&self, plan: &Encoder, msg: &[F128], q: &[usize]) -> (Vec<F128>, Vec<Digest>) {
        let width = plan.shape.width();
        // Queries in the same subtree are consecutive. Split their output
        // once so reconstruction can write directly to the final leaf order.
        let mut leaves = vec![F128::ZERO; q.len() * width];
        let mut remaining = leaves.as_mut_slice();
        let mut groups: Vec<_> = q
            .chunk_by(|a, b| a / 64 == b / 64)
            .map(|qs| (qs, remaining.split_off_mut(..qs.len() * width).unwrap()))
            .collect();

        // Reuse the reconstruction buffer. Keep only the hashes for each group.
        let hashes: Vec<_> = groups
            .par_iter_mut()
            .map_init(
                || vec![F128::ZERO; 64 * width],
                |buf, (qs, out)| {
                    let id = qs[0] / 64;
                    plan.subtree(msg, id * 64, buf);
                    for (&p, dst) in qs.iter().zip(out.chunks_exact_mut(width)) {
                        let start = (p % 64) * width;
                        dst.copy_from_slice(&buf[start..start + width]);
                    }
                    let mut hashes = [[0; 32]; 128];
                    H::hash_subtree_group_siblings(plan.id, 6, width, &[id], buf, 128, &mut hashes);
                    hashes
                },
            )
            .collect();

        // The proof orders siblings by level, then by position within the level.
        let mut sibs = Vec::with_capacity(q.len() * plan.shape.log_n);
        for level in 0..6 {
            let len = 64 >> level;
            let offset = subtree_lvl_offset(6, level);
            for ((qs, _), tree) in groups.iter().zip(&hashes) {
                sibs.extend(missing_siblings(qs, level).map(|i| tree[offset + i % len]));
            }
        }
        for level in 6..plan.shape.log_n {
            let nodes = &self.0[level - 6];
            sibs.extend(missing_siblings(q, level).map(|i| nodes[i]));
        }
        (leaves, sibs)
    }
}
