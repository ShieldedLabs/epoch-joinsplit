//! The only retained hashes are the 64-leaf subtree roots and their ancestors.
use super::Encoder;
use crate::{
    F128,
    commitment::{Blake3Merkle as H, MerkleHasher, merkle::Digest},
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
        let width = msg.len() / plan.shape.k;
        let mut ids: Vec<_> = q.iter().map(|p| p / 64).collect();
        ids.dedup();
        let sub: Vec<_> = ids
            .par_iter()
            .map(|&id| {
                let mut buf = vec![F128::ZERO; 64 * width];
                plan.subtree(msg, id * 64, &mut buf);
                let mut hashes = vec![[0; 32]; 128];
                H::hash_subtree_group_siblings(plan.id, 6, width, &[id], &buf, 128, &mut hashes);
                (buf, hashes)
            })
            .collect();
        let mut leaves = Vec::new();
        for &p in q {
            let i = ids.binary_search(&(p / 64)).unwrap();
            let start = (p % 64) * width;
            leaves.extend_from_slice(&sub[i].0[start..start + width]);
        }
        let mut sibs = Vec::new();
        let mut positions = q.to_vec();
        for l in 0..plan.shape.log_n {
            for &i in &positions {
                if positions.binary_search(&(i ^ 1)).is_ok() {
                    continue;
                }
                if l >= 6 {
                    sibs.push(self.0[l - 6][i ^ 1]);
                } else {
                    let len = 64 >> l;
                    let ix = ids.binary_search(&(i / len)).unwrap();
                    sibs.push(sub[ix].1[128 - 2 * len + ((i ^ 1) % len)]);
                }
            }
            for p in &mut positions {
                *p >>= 1;
            }
            positions.dedup();
        }
        (leaves, sibs)
    }
}
