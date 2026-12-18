//! Position-indexed BLAKE3 leaves and binary Merkle parents.
//! On AArch64, independent subtrees share eight interleaved NEON lanes.

#[cfg(target_arch = "aarch64")]
mod arm;

use super::{Digest, MerkleHasher};
use crate::compression::{Blake3Compression, CompressionOracle, IV};
use crate::field::F128;

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;

#[inline(always)]
pub(crate) fn cv_to_bytes(cv: &[u32; 8]) -> Digest {
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 8 {
        let w = cv[i].to_le_bytes();
        out[4 * i] = w[0];
        out[4 * i + 1] = w[1];
        out[4 * i + 2] = w[2];
        out[4 * i + 3] = w[3];
        i += 1;
    }
    out
}

#[inline(always)]
pub(crate) fn f128_block_to_u32x16(elems: &[F128]) -> ([u32; 16], u32) {
    let mut m = [0u32; 16];
    let mut j = 0usize;
    while j < elems.len() {
        let e = elems[j];
        let lo = e.lo();
        let hi = e.hi();
        m[4 * j] = lo as u32;
        m[4 * j + 1] = (lo >> 32) as u32;
        m[4 * j + 2] = hi as u32;
        m[4 * j + 3] = (hi >> 32) as u32;
        j += 1;
    }
    (m, (elems.len() * 16) as u32)
}

pub fn hash_leaf_with<O: CompressionOracle>(
    oracle: &mut O,
    stage_id: u16,
    leaf_pos: u64,
    leaf: &[F128],
) -> Digest {
    assert!(!leaf.is_empty() && leaf.len() <= 64);
    let counter = ((stage_id as u64) << 48) | leaf_pos;
    let num_blocks = (leaf.len() + 3) / 4;
    let mut cv = IV;
    let mut b = 0usize;
    while b < num_blocks {
        let start = 4 * b;
        let end = if start + 4 <= leaf.len() {
            start + 4
        } else {
            leaf.len()
        };
        let (m, block_len) = f128_block_to_u32x16(&leaf[start..end]);
        let mut flags = 0u32;
        if b == 0 {
            flags |= CHUNK_START;
        }
        if b + 1 == num_blocks {
            flags |= CHUNK_END;
        }
        cv = oracle.compress_cv(&cv, &m, counter, block_len, flags);
        b += 1;
    }
    cv_to_bytes(&cv)
}

pub fn hash_leaf_portable(stage_id: u16, leaf_pos: u64, leaf: &[F128]) -> Digest {
    let mut oracle = Blake3Compression;
    hash_leaf_with(&mut oracle, stage_id, leaf_pos, leaf)
}

pub fn hash_parent_with<O: CompressionOracle>(
    oracle: &mut O,
    left: &Digest,
    right: &Digest,
) -> Digest {
    let mut m = [0u32; 16];
    let mut i = 0usize;
    while i < 8 {
        let j = 4 * i;
        m[i] = u32::from_le_bytes([left[j], left[j + 1], left[j + 2], left[j + 3]]);
        m[8 + i] = u32::from_le_bytes([right[j], right[j + 1], right[j + 2], right[j + 3]]);
        i += 1;
    }
    let cv = oracle.compress_cv(&IV, &m, 0, 64, PARENT);
    cv_to_bytes(&cv)
}

impl<O: CompressionOracle> super::frontier::Parent<Digest> for O {
    fn hash_parent(&mut self, left: &Digest, right: &Digest) -> Digest {
        hash_parent_with(self, left, right)
    }
}

pub fn hash_parent_portable(left: &Digest, right: &Digest) -> Digest {
    let mut oracle = Blake3Compression;
    hash_parent_with(&mut oracle, left, right)
}

/// Position-indexed 1-chunk BLAKE3 Merkle hasher (`flags in {0..3}` for leaves, `PARENT = 4` for nodes).
#[derive(Clone, Copy, Debug, Default)]
pub struct Blake3Merkle;

#[cfg(target_arch = "aarch64")]
fn chunk_flags(i: usize, blocks: usize) -> u32 {
    let start = if i == 0 { CHUNK_START } else { 0 };
    let end = if i + 1 == blocks { CHUNK_END } else { 0 };
    start | end
}

impl MerkleHasher for Blake3Merkle {
    fn hash_leaf(stage_id: u16, leaf_pos: u64, leaf: &[F128]) -> Digest {
        hash_leaf_portable(stage_id, leaf_pos, leaf)
    }

    fn hash_parent(left: &Digest, right: &Digest) -> Digest {
        hash_parent_portable(left, right)
    }

    #[cfg(target_arch = "aarch64")]
    fn hash_leaves_serial(
        stage: u16,
        first: u64,
        width: usize,
        values: &[F128],
        out: &mut [Digest],
    ) {
        assert_eq!(out.len().checked_mul(width), Some(values.len()));
        let n = if (4..=64).contains(&width) && width.is_multiple_of(4) {
            arm::leaves(stage, first, width, values, out);
            out.len() / 8 * 8
        } else {
            0
        };
        for (i, dst) in out.iter_mut().enumerate().skip(n) {
            *dst = hash_leaf_portable(stage, first + i as u64, &values[i * width..(i + 1) * width]);
        }
    }

    #[cfg(target_arch = "aarch64")]
    fn hash_level_serial(children: &[Digest], parents: &mut [Digest]) {
        arm::parents(children, parents);
        let n = parents.len() / 4 * 4;
        for (dst, pair) in parents[n..]
            .iter_mut()
            .zip(children[2 * n..].chunks_exact(2))
        {
            *dst = hash_parent_portable(&pair[0], &pair[1]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoded_caps_match_separate_subtrees() {
        // Partial batches, scalar leaves, one or two roots and multiple chunks.
        for (width, leaves, depth) in [
            (3, 20, 2),
            (8, 26, 1),
            (4, 64, 6),
            (16, 128, 6),
            (32, 1024, 1),
            (16, 2048, 6),
            (4, 2048, 10),
        ] {
            let values: Vec<_> = (0..width * leaves)
                .map(|i| F128::new(i as u64, !(i as u64)))
                .collect();
            let mut expected: Vec<_> = values
                .chunks_exact(width)
                .enumerate()
                .map(|(i, x)| hash_leaf_portable(3, 8192 + i as u64, x))
                .collect();
            for _ in 0..depth {
                expected = expected
                    .chunks_exact(2)
                    .map(|p| hash_parent_portable(&p[0], &p[1]))
                    .collect();
            }
            let mut actual = vec![[0; 32]; leaves >> depth];
            Blake3Merkle::hash_encoded_caps(3, 8192, width, depth, &values, &mut actual);
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn sparse_subtrees_keep_level_order_and_stride() {
        let ids = [0, 4, 9, 12];
        let values: Vec<_> = (0..4 * 64 * 16).map(|i| F128::new(i, !i)).collect();
        let mut out = vec![[0xaa; 32]; 4 * 128];
        Blake3Merkle::hash_subtree_group_siblings(2, 6, 16, &ids, &values, 128, &mut out);
        for ((&id, leaves), tree) in ids
            .iter()
            .zip(values.chunks_exact(64 * 16))
            .zip(out.chunks_exact(128))
        {
            let mut level: Vec<_> = leaves
                .chunks_exact(16)
                .enumerate()
                .map(|(i, leaf)| hash_leaf_portable(2, (64 * id + i) as u64, leaf))
                .collect();
            let mut remaining = tree;
            while level.len() > 1 {
                let (actual, rest) = remaining.split_at(level.len());
                assert_eq!(actual, level);
                remaining = rest;
                level = level
                    .chunks_exact(2)
                    .map(|p| hash_parent_portable(&p[0], &p[1]))
                    .collect();
            }
            assert_eq!(remaining, &[[0xaa; 32]; 2]);
        }
    }
}
