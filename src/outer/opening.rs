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

/// Reconstruct one leaf at a time, then authenticate directly against the
/// wire. Only the authenticated prefix advances the reader and enters the transcript.
#[allow(clippy::too_many_arguments)]
pub(super) fn authenticate<'a>(
    reader: &mut WireReader<'a>,
    oracle: &mut impl CompressionOracle,
    stage_id: u16,
    levels: usize,
    folds: &[F128],
    positions: &[usize],
    values: &[F128],
    sent: &[F128],
    expected_root: &Digest,
) -> Option<&'a [Digest]> {
    let inverse = inverse_first_weight(folds)?;
    let width = 1 << folds.len();
    let mut scratch = [F128::ZERO; 32];
    let leaf = &mut scratch[..width];
    let mut nodes = Vec::with_capacity(positions.len());
    for (i, &pos) in positions.iter().enumerate() {
        let start = i * (width - 1);
        reconstruct_leaf(
            folds,
            inverse,
            values[i],
            &sent[start..start + width - 1],
            leaf,
        );
        nodes.push((pos, hash_leaf_with(oracle, stage_id, pos as u64, leaf)));
    }
    let window = reader.digest_window();
    let (root, used) = frontier::prefix(&mut nodes, levels, window, |left, right| {
        hash_parent_with(oracle, left, right)
    })?;
    if !digest_eq(&root, expected_root) || !reader.advance_digests(used) {
        return None;
    }
    Some(&window[..used])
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
                let result = authenticate(
                    &mut reader,
                    &mut crate::compression::Blake3Compression,
                    id as u16,
                    3,
                    rs,
                    &positions,
                    &values,
                    fields,
                    &root,
                );
                if let Some(prefix) = result {
                    assert_eq!(prefix.as_flattened().as_ptr(), wire[5..].as_ptr());
                }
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
