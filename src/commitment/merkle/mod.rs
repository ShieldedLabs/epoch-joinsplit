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
        hash_encoded_caps_default::<Self>(stage_id, first, width, sub_log, values, roots);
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
        hash_subtree_group_siblings_default::<Self>(
            stage_id, sub_log, width, sub_ids, grp_evals, sib_stride, out_sibs,
        );
    }
}

fn hash_encoded_caps_default<H: MerkleHasher>(
    stage_id: u16,
    first: u64,
    width: usize,
    sub_log: usize,
    values: &[F128],
    out_caps: &mut [Digest],
) {
    let sub_rows = 1usize << sub_log;
    assert_eq!(values.len(), out_caps.len() * sub_rows * width);
    if sub_log == 0 {
        H::hash_leaves_serial(stage_id, first, width, values, out_caps);
        return;
    }
    let mut lvl_a = vec![[0u8; 32]; sub_rows];
    let mut lvl_b = vec![[0u8; 32]; sub_rows >> 1];
    for (s, cap) in out_caps.iter_mut().enumerate() {
        let r0 = s * sub_rows;
        H::hash_leaves_serial(
            stage_id,
            first + r0 as u64,
            width,
            &values[r0 * width..(r0 + sub_rows) * width],
            &mut lvl_a,
        );
        H::hash_level_serial(&lvl_a, &mut lvl_b);
        let mut cur_len = sub_rows >> 1;
        for _ in 2..=sub_log {
            let next_len = cur_len >> 1;
            H::hash_level_serial(&lvl_b[..cur_len], &mut lvl_a[..next_len]);
            lvl_b[..next_len].copy_from_slice(&lvl_a[..next_len]);
            cur_len = next_len;
        }
        *cap = lvl_b[0];
    }
}

#[inline]
pub(crate) fn subtree_lvl_offset(sub_log: usize, lvl: usize) -> usize {
    (1usize << (sub_log + 1)) - (1usize << (sub_log + 1 - lvl))
}

pub(crate) fn hash_subtree_group_siblings_default<H: MerkleHasher>(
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
    let sub_rows = 1usize << sub_log;
    let sub_elems = sub_rows * width;
    for (bi, &sid) in sub_ids.iter().enumerate() {
        let sub_slice = &grp_evals[bi * sub_elems..(bi + 1) * sub_elems];
        let dst = &mut out_sibs[bi * sib_stride..(bi + 1) * sib_stride];
        H::hash_leaves_serial(
            stage_id,
            (sid << sub_log) as u64,
            width,
            sub_slice,
            &mut dst[..sub_rows],
        );
        for lvl in 1..sub_log {
            let prev_off = subtree_lvl_offset(sub_log, lvl - 1);
            let cur_off = subtree_lvl_offset(sub_log, lvl);
            let cur_len = sub_rows >> lvl;
            let (lo, hi) = dst.split_at_mut(cur_off);
            H::hash_level_serial(&lo[prev_off..prev_off + 2 * cur_len], &mut hi[..cur_len]);
        }
    }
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
