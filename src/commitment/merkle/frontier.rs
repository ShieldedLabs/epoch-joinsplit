//! Sparse binary authentication, from the leaves up to the root.
use super::Digest;

/// Sorted live children compact in place. Consume a wire digest only for
/// an absent sibling. Any later messages in the same window stay unread.
pub(crate) fn prefix(
    nodes: &mut [(usize, Digest)],
    levels: usize,
    siblings: &[Digest],
    mut parent: impl FnMut(&Digest, &Digest) -> Digest,
) -> Option<(Digest, usize)> {
    let mut active = nodes.len();
    let mut path = siblings.iter();
    for _ in 0..levels {
        let mut read = 0;
        let mut written = 0;
        while read < active {
            let (i, child) = nodes[read];
            read += 1;
            let digest = if i % 2 == 1 {
                parent(path.next()?, &child)
            } else if read < active && nodes[read].0 == i + 1 {
                read += 1;
                parent(&child, &nodes[read - 1].1)
            } else {
                parent(&child, path.next()?)
            };
            nodes[written] = (i / 2, digest);
            written += 1;
        }
        active = written;
    }
    match &nodes[..active] {
        [(0, root)] => Some((*root, siblings.len() - path.len())),
        _ => None,
    }
}
