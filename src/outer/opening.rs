//! The verifier's opening after sampling positions and decoding field messages.
use super::leaf::{inverse_first_weight, reconstruct_leaf};
use crate::{
    F128,
    codec::WireReader,
    commitment::merkle::{
        Digest,
        blake3::{hash_leaf_with, hash_parent_with},
        digest_eq, frontier,
    },
    compression::CompressionOracle,
};

/// Fold challenges are shared across the batch. Only one restored leaf
/// needs to be live at a time. Each digest goes directly into the frontier.
fn batch<D: Copy>(
    folds: &[F128],
    positions: &[usize],
    values: &[F128],
    sent: &[F128],
    scratch: &mut [F128],
    nodes: &mut [(usize, D)],
    hash: impl Fn(usize, &[F128]) -> D,
) -> bool {
    let Some(inverse) = inverse_first_weight(folds) else {
        return false;
    };
    let stride = scratch.len() - 1;
    let mut i = 0;
    while i < values.len() {
        let start = i * stride;
        reconstruct_leaf(
            folds,
            inverse,
            values[i],
            &sent[start..start + stride],
            scratch,
        );
        let pos = positions[i];
        nodes[i] = (pos, hash(pos, scratch));
        i += 1;
    }
    true
}

/// Commit the cursor only after authentication. The returned prefix is
/// exactly the sequence of digest observations for the transcript.
#[allow(clippy::too_many_arguments)]
pub(super) fn authenticate<'a, D: Copy>(
    folds: &[F128],
    positions: &[usize],
    values: &[F128],
    sent: &[F128],
    scratch: &mut [F128],
    nodes: &mut [(usize, D)],
    levels: usize,
    window: &'a [D],
    reader: &mut WireReader<'_>,
    leaf: impl Fn(usize, &[F128]) -> D,
    parent: impl Fn(&D, &D) -> D + Copy,
    matches: impl Fn(&D) -> bool,
) -> Option<&'a [D]> {
    if !batch(folds, positions, values, sent, scratch, nodes, leaf) {
        return None;
    }
    let Some((root, used)) = frontier::prefix(nodes, levels, window, parent) else {
        return None;
    };
    if !matches(&root) || !reader.advance_digests(used) {
        return None;
    }
    Some(&window[..used])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn batch_with_oracle<O: CompressionOracle>(
    oracle: &mut O,
    stage_id: u16,
    folds: &[F128],
    positions: &[usize],
    values: &[F128],
    sent: &[F128],
    scratch: &mut [F128],
    nodes: &mut [(usize, Digest)],
) -> bool {
    let Some(inverse) = inverse_first_weight(folds) else {
        return false;
    };
    let stride = scratch.len() - 1;
    let mut i = 0usize;
    while i < values.len() {
        let start = i * stride;
        reconstruct_leaf(
            folds,
            inverse,
            values[i],
            &sent[start..start + stride],
            scratch,
        );
        let pos = positions[i];
        let digest = hash_leaf_with(oracle, stage_id, pos as u64, scratch);
        nodes[i] = (pos, digest);
        i += 1;
    }
    true
}

pub(crate) fn level_with_oracle<O: CompressionOracle>(
    oracle: &mut O,
    nodes: &mut [(usize, Digest)],
    active: usize,
    siblings: &[Digest],
    mut used: usize,
) -> Option<(usize, usize)> {
    let mut read = 0usize;
    let mut written = 0usize;
    while read < active {
        let index = nodes[read].0;
        let Some((left, right, next, cursor)) =
            frontier::children(nodes, active, read, siblings, used)
        else {
            return None;
        };
        let combined = hash_parent_with(oracle, left, right);
        read = next;
        used = cursor;
        nodes[written] = (index / 2, combined);
        written += 1;
    }
    Some((written, used))
}

pub(crate) fn prefix_with_oracle<O: CompressionOracle>(
    oracle: &mut O,
    nodes: &mut [(usize, Digest)],
    levels: usize,
    siblings: &[Digest],
) -> Option<(Digest, usize)> {
    let mut active = nodes.len();
    let mut used = 0usize;
    let mut height = 0usize;
    while height < levels {
        let Some((next_active, next_used)) =
            level_with_oracle(oracle, nodes, active, siblings, used)
        else {
            return None;
        };
        active = next_active;
        used = next_used;
        height += 1;
    }
    if active == 1 && nodes[0].0 == 0 {
        Some((nodes[0].1, used))
    } else {
        None
    }
}

pub(crate) fn copy_digest_prefix(window: &[Digest], used: usize) -> Vec<Digest> {
    let mut out = Vec::with_capacity(used);
    let mut i = 0usize;
    while i < used {
        out.push(window[i]);
        i += 1;
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn authenticate_with_oracle<O: CompressionOracle>(
    oracle: &mut O,
    stage_id: u16,
    folds: &[F128],
    positions: &[usize],
    values: &[F128],
    sent: &[F128],
    scratch: &mut [F128],
    nodes: &mut [(usize, Digest)],
    levels: usize,
    expected_root: &Digest,
    reader: &mut WireReader<'_>,
) -> Option<Vec<Digest>> {
    if !batch_with_oracle(
        oracle, stage_id, folds, positions, values, sent, scratch, nodes,
    ) {
        return None;
    }
    let window = reader.collect_digest_window();
    let Some((root, used)) = prefix_with_oracle(oracle, nodes, levels, &window) else {
        return None;
    };
    if !digest_eq(&root, expected_root) || !reader.advance_digests(used) {
        return None;
    }
    Some(copy_digest_prefix(&window, used))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        commitment::{Blake3Merkle as H, MerkleHasher, merkle::expected_sibling_count},
        eq::eq_table,
        outer::{STAGES, probes::dot},
    };

    #[test]
    fn opening_consumes_only_its_authenticated_siblings() {
        // Both lane widths, adjacent children, lone left and right children,
        // a nonzero starting offset, a complete later digest and a partial one.
        let positions = [0usize, 1, 3, 6];
        for (id, stage) in STAGES.iter().enumerate() {
            let width = stage.width();
            let folds: Vec<_> = (2..).take(stage.fresh.len()).map(F128::from_gf64).collect();
            let weights = eq_table(&folds);
            let fields: Vec<_> = (1..).take(width * 8).map(F128::from_gf64).collect();
            let hash = |i: usize, v: &[F128]| H::hash_leaf(id as u16, i as u64, v);
            let mut values = Vec::new();
            let mut sent = Vec::new();
            let mut leaves = Vec::new();
            for (i, v) in fields.chunks_exact(width).enumerate() {
                leaves.push(hash(i, v));
                if positions.contains(&i) {
                    values.push(dot(v, &weights));
                    sent.extend_from_slice(&v[1..]);
                }
            }
            let parents: Vec<_> = leaves
                .chunks_exact(2)
                .map(|p| H::hash_parent(&p[0], &p[1]))
                .collect();
            let root = H::hash_parent(
                &H::hash_parent(&parents[0], &parents[1]),
                &H::hash_parent(&parents[2], &parents[3]),
            );
            let siblings = [leaves[2], leaves[7], parents[2]];
            assert_eq!(siblings.len(), expected_sibling_count(3, &positions));
            let mut bytes = vec![0x55; 5];
            bytes.extend_from_slice(siblings.as_flattened());
            let end = bytes.len();
            bytes.extend_from_slice(&[0xaa; 47]);

            let check = |wire: &[u8], rs: &[F128], fields: &[F128], accept: bool| {
                let mut reader = WireReader::new(wire);
                reader.take(5).unwrap();
                let mut scratch = [F128::ONE; 32];
                let mut nodes = [(usize::MAX, [0; 32]); 4];
                let result = authenticate(
                    rs,
                    &positions,
                    &values,
                    fields,
                    &mut scratch[..width],
                    &mut nodes,
                    3,
                    reader.digest_window(),
                    &mut reader,
                    hash,
                    H::hash_parent,
                    |d| *d == root,
                );
                let cursor = if accept { end } else { 5 };
                assert_eq!(result, accept.then_some(siblings.as_slice()));
                assert_eq!(reader.take(wire.len() - cursor).unwrap(), &wire[cursor..]);
                reader.finish().unwrap();
            };
            for n in 5..=bytes.len() {
                check(&bytes[..n], &folds, &sent, n >= end);
            }
            check(&bytes, &vec![F128::ONE; folds.len()], &sent, false);
            bytes[5] ^= 1;
            check(&bytes, &folds, &sent, false);
            bytes[5] ^= 1;
            sent[width - 1] = sent[width - 1].xor(F128::ONE);
            check(&bytes, &folds, &sent, false);
        }
    }
}
