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

impl MerkleHasher for Blake3Merkle {
    fn hash_encoded_caps(
        stage_id: u16,
        first: u64,
        width: usize,
        sub_log: usize,
        values: &[F128],
        roots: &mut [Digest],
    ) {
        let leaves = roots.len() << sub_log;
        assert_eq!(values.len(), leaves * width);
        #[cfg(target_arch = "aarch64")]
        if leaves.is_power_of_two()
            && leaves >= 64
            && (1..=10).contains(&sub_log)
            && (4..=64).contains(&width)
            && width % 4 == 0
        {
            unsafe {
                arm::reduce_encoded_blocks(stage_id, first, width, sub_log, values, roots);
            }
            return;
        }
        super::hash_encoded_caps_default::<Self>(stage_id, first, width, sub_log, values, roots);
    }

    #[inline]
    fn hash_leaf(stage_id: u16, leaf_pos: u64, leaf: &[F128]) -> Digest {
        hash_leaf_portable(stage_id, leaf_pos, leaf)
    }

    #[inline]
    fn hash_parent(left: &Digest, right: &Digest) -> Digest {
        hash_parent_portable(left, right)
    }

    #[inline]
    fn hash_leaves_serial(
        stage_id: u16,
        start_pos: u64,
        width: usize,
        rows: &[F128],
        out: &mut [Digest],
    ) {
        assert_eq!(rows.len(), out.len() * width);
        #[cfg(target_arch = "aarch64")]
        unsafe {
            arm::hash_leaves_neon(stage_id, start_pos, width, rows, out);
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            for (i, d) in out.iter_mut().enumerate() {
                *d = hash_leaf_portable(
                    stage_id,
                    start_pos + i as u64,
                    &rows[i * width..(i + 1) * width],
                );
            }
        }
    }

    #[inline]
    fn hash_level_serial(children: &[Digest], parents: &mut [Digest]) {
        assert_eq!(children.len(), 2 * parents.len());
        #[cfg(target_arch = "aarch64")]
        unsafe {
            arm::hash_level_neon(children, parents);
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            for (i, p) in parents.iter_mut().enumerate() {
                *p = hash_parent_portable(&children[2 * i], &children[2 * i + 1]);
            }
        }
    }

    #[inline]
    fn hash_subtree_group_siblings(
        stage_id: u16,
        sub_log: usize,
        width: usize,
        sub_ids: &[usize],
        grp_evals: &[F128],
        sib_stride: usize,
        out_sibs: &mut [Digest],
    ) {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            if arm::hash_4subtrees_siblings_neon(
                stage_id, sub_log, width, sub_ids, grp_evals, sib_stride, out_sibs,
            ) {
                return;
            }
        }
        super::hash_subtree_group_siblings_default::<Self>(
            stage_id, sub_log, width, sub_ids, grp_evals, sib_stride, out_sibs,
        );
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod tests {
    use super::*;

    #[test]
    fn encoded_caps_match_separate_subtrees() {
        // Exercise one or two remaining roots, full SIMD groups and multiple chunks.
        for (width, leaves, depth) in [
            (4, 64, 6),
            (16, 128, 6),
            (32, 1024, 1),
            (16, 2048, 6),
            (4, 2048, 10),
        ] {
            let values: Vec<_> = (0..width * leaves)
                .map(|i| F128::new(i as u64, !(i as u64)))
                .collect();
            let mut expected = vec![[0; 32]; leaves >> depth];
            let mut actual = expected.clone();
            super::super::hash_encoded_caps_default::<Blake3Merkle>(
                3,
                8192,
                width,
                depth,
                &values,
                &mut expected,
            );
            Blake3Merkle::hash_encoded_caps(3, 8192, width, depth, &values, &mut actual);
            assert_eq!(actual, expected);
        }
    }
}
