//! Position-bound BLAKE3 leaves, streaming reductions and sparse authentication.
pub mod blake3;
pub(crate) mod frontier;
use crate::field::F128;

pub use blake3::Blake3Merkle;

/// 32-byte Merkle digest.
pub type Digest = [u8; 32];

/// Pluggable 256-bit position-indexed leaf and binary Merkle parent hasher.
pub trait MerkleHasher: Copy + Send + Sync + 'static {
    /// Hash a single position-indexed `width`-element leaf.
    fn hash_leaf(stage_id: u16, leaf_pos: u64, leaf: &[F128]) -> Digest;

    /// Hash two 32-byte child digests into a parent digest.
    fn hash_parent(left: &Digest, right: &Digest) -> Digest;

    /// Hash `out.len()` contiguous `width`-element leaves starting at `start_pos` on one thread.
    fn hash_leaves_serial(
        stage_id: u16,
        start_pos: u64,
        width: usize,
        rows: &[F128],
        out: &mut [Digest],
    ) {
        assert_eq!(rows.len(), out.len() * width);
        for (i, d) in out.iter_mut().enumerate() {
            *d = Self::hash_leaf(
                stage_id,
                start_pos + i as u64,
                &rows[i * width..(i + 1) * width],
            );
        }
    }

    /// Hash `children` (`2 * parents.len()`) into `parents` on one thread.
    fn hash_level_serial(children: &[Digest], parents: &mut [Digest]) {
        assert_eq!(children.len(), 2 * parents.len());
        for (i, p) in parents.iter_mut().enumerate() {
            *p = Self::hash_parent(&children[2 * i], &children[2 * i + 1]);
        }
    }

    fn hash_encoded_caps(
        stage_id: u16,
        first: u64,
        width: usize,
        sub_log: usize,
        values: &[F128],
        roots: &mut [Digest],
    ) {
        let size = 1 << sub_log;
        assert_eq!(values.len(), roots.len() * size * width);
        if sub_log == 0 {
            return Self::hash_leaves_serial(stage_id, first, width, values, roots);
        }
        // Reduce adjacent subtrees together to keep SIMD lanes busy near
        // their roots. Bound scratch independently of the encoded block.
        let batch = (1024 / size).max(1);
        let mut scratch = vec![[0; 32]; 2 * size * batch.min(roots.len())];
        for (i, dst) in roots.chunks_mut(batch).enumerate() {
            let start = i * batch * size;
            let n = dst.len() * size;
            let src = &values[start * width..(start + n) * width];
            Self::hash_leaves_serial(
                stage_id,
                first + start as u64,
                width,
                src,
                &mut scratch[..n],
            );
            let top = build_levels::<Self>(&mut scratch, n, sub_log);
            dst.copy_from_slice(top);
        }
    }

    /// Populate lower-level digests `0 .. sub_log` (skipping the `sub_log` root) for a batch of
    /// `sub_ids.len()` (`1..=4`) reconstructed subtrees into `out_sibs` (`sib_stride` per subtree).
    fn hash_subtree_group_siblings(
        stage_id: u16,
        sub_log: usize,
        width: usize,
        sub_ids: &[usize],
        grp_evals: &[F128],
        sib_stride: usize,
        out_sibs: &mut [Digest],
    ) {
        if sub_log == 0 {
            return;
        }
        let size = 1 << sub_log;
        for (i, &id) in sub_ids.iter().enumerate() {
            let start = i * size * width;
            let src = &grp_evals[start..start + size * width];
            let dst = &mut out_sibs[i * sib_stride..(i + 1) * sib_stride];
            Self::hash_leaves_serial(stage_id, (id * size) as u64, width, src, &mut dst[..size]);
            build_levels::<Self>(dst, size, sub_log - 1);
        }
    }
}

// Levels are consecutive, widest first. Openings retain the lower levels,
// while commitment building copies only the final one.
fn build_levels<H: MerkleHasher>(
    mut nodes: &mut [Digest],
    mut n: usize,
    levels: usize,
) -> &[Digest] {
    for _ in 0..levels {
        let (children, rest) = nodes.split_at_mut(n);
        n /= 2;
        H::hash_level_serial(children, &mut rest[..n]);
        nodes = rest;
    }
    &nodes[..n]
}

/// At a given level, sorted queries for the same parent are consecutive.
/// A sibling is missing exactly when both ends of that run lie in one child.
pub(crate) fn missing_siblings(positions: &[usize], level: usize) -> impl Iterator<Item = usize> {
    positions
        .chunk_by(move |a, b| (a >> level) / 2 == (b >> level) / 2)
        .filter_map(move |group| {
            let child = group[0] >> level;
            (child == (group[group.len() - 1] >> level)).then_some(child ^ 1)
        })
}

/// Exact number of deduplicated bottom-up Merkle siblings for `sorted_positions`.
pub fn expected_sibling_count(log_n: usize, sorted_positions: &[usize]) -> usize {
    (0..log_n)
        .map(|level| missing_siblings(sorted_positions, level).count())
        .sum()
}

#[inline]
pub(crate) fn digest_eq(a: &Digest, b: &Digest) -> bool {
    let mut i = 0usize;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn check_sorted_positions(log_n: usize, positions: &[usize]) -> bool {
    if positions.is_empty() {
        return true;
    }
    let n = 1usize << log_n;
    let mut i = 0usize;
    while i + 1 < positions.len() {
        if positions[i] >= positions[i + 1] {
            return false;
        }
        i += 1;
    }
    positions[positions.len() - 1] < n
}

/// Verify a deduplicated binary Merkle multiproof over `sorted_positions` against `expected_root`.
#[allow(clippy::too_many_arguments)]
pub fn verify_multiproof<H: MerkleHasher>(
    stage_id: u16,
    log_n: usize,
    width: usize,
    expected_root: &Digest,
    sorted_positions: &[usize],
    leaves: &[F128],
    siblings: &[Digest],
) -> bool {
    if log_n >= usize::BITS as usize
        || width == 0
        || sorted_positions.len().checked_mul(width) != Some(leaves.len())
    {
        return false;
    }
    if sorted_positions.is_empty() {
        return siblings.is_empty();
    }
    if !check_sorted_positions(log_n, sorted_positions) {
        return false;
    }

    let mut nodes: Vec<_> = sorted_positions
        .iter()
        .zip(leaves.chunks_exact(width))
        .map(|(&pos, leaf)| (pos, H::hash_leaf(stage_id, pos as u64, leaf)))
        .collect();
    frontier::root(&mut nodes, log_n, siblings, H::hash_parent).as_ref() == Some(expected_root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_sparse_openings_of_small_dense_trees() {
        const STAGE: u16 = 2;
        const WIDTH: usize = 2;
        let values: Vec<_> = (1..=16).map(F128::from_gf64).collect();
        let leaves: Vec<_> = values
            .chunks_exact(WIDTH)
            .enumerate()
            .map(|(i, leaf)| Blake3Merkle::hash_leaf(STAGE, i as u64, leaf))
            .collect();

        for log_n in 0..=3 {
            let n = 1 << log_n;
            let mut levels = vec![leaves[..n].to_vec()];
            for h in 0..log_n {
                let parents = levels[h]
                    .chunks_exact(2)
                    .map(|p| Blake3Merkle::hash_parent(&p[0], &p[1]))
                    .collect();
                levels.push(parents);
            }
            let root = levels[log_n][0];
            for mask in 1usize..(1 << n) {
                let positions: Vec<_> = (0..n).filter(|i| mask & (1 << i) != 0).collect();
                let opened: Vec<_> = positions
                    .iter()
                    .flat_map(|&i| values[i * WIDTH..(i + 1) * WIDTH].iter().copied())
                    .collect();
                // Scan the full tree. A sibling is needed exactly when its
                // subtree is empty and the opposite subtree is queried.
                let mut siblings = Vec::new();
                for (h, level) in levels[..log_n].iter().enumerate() {
                    let live = |k| positions.iter().any(|&i| i >> h == k);
                    for (k, &digest) in level.iter().enumerate() {
                        if !live(k) && live(k ^ 1) {
                            siblings.push(digest);
                        }
                    }
                }
                let mut actual = Vec::new();
                for (h, level) in levels[..log_n].iter().enumerate() {
                    actual.extend(missing_siblings(&positions, h).map(|i| level[i]));
                }
                assert_eq!(actual, siblings);
                let verify = |positions: &[usize], siblings: &[Digest], root: &Digest| {
                    verify_multiproof::<Blake3Merkle>(
                        STAGE, log_n, WIDTH, root, positions, &opened, siblings,
                    )
                };
                assert_eq!(expected_sibling_count(log_n, &positions), siblings.len());
                assert!(verify(&positions, &siblings, &root));
                let mut wrong = root;
                wrong[0] ^= 1;
                assert!(!verify(&positions, &siblings, &wrong));
                if !siblings.is_empty() {
                    assert!(!verify(&positions, &siblings[1..], &root));
                    siblings[0][0] ^= 1;
                    assert!(!verify(&positions, &siblings, &root));
                    siblings[0][0] ^= 1;
                }
                let mut invalid = positions.clone();
                invalid[0] = n;
                assert!(!verify(&invalid, &siblings, &root));
                if positions.len() > 1 {
                    invalid[0] = positions[1];
                    assert!(!verify(&invalid, &siblings, &root));
                    invalid = positions.clone();
                    invalid.swap(0, 1);
                    assert!(!verify(&invalid, &siblings, &root));
                }
                siblings.push(root);
                assert!(!verify(&positions, &siblings, &root));
            }
        }
    }
}
