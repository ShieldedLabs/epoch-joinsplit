//! Sparse binary authentication, from the leaves up to the root.

/// Hash a parent while preserving state across the entire opening.
pub(crate) trait Parent<D> {
    fn hash_parent(&mut self, left: &D, right: &D) -> D;
}

/// Merge a queried pair when available, otherwise read exactly one
/// missing child. The returned cursors point to the next unread inputs.
fn children<'a, D>(
    nodes: &'a [(usize, D)],
    active: usize,
    read: usize,
    siblings: &'a [D],
    used: usize,
) -> Option<(&'a D, &'a D, usize, usize)> {
    let (index, ref digest) = nodes[read];
    let next = read + 1;
    if index % 2 == 0 && next < active && nodes[next].0 == index + 1 {
        return Some((digest, &nodes[next].1, next + 1, used));
    }
    if used == siblings.len() {
        return None;
    }
    let sibling = &siblings[used];
    let (left, right) = if index % 2 == 0 {
        (digest, sibling)
    } else {
        (sibling, digest)
    };
    Some((left, right, next, used + 1))
}

/// The live frontier is nodes[..active]. The write cursor cannot overtake
/// the read cursor. Only a missing child consumes a sibling digest.
fn level<D>(
    nodes: &mut [(usize, D)],
    active: usize,
    siblings: &[D],
    mut used: usize,
    parent: &mut impl Parent<D>,
) -> Option<(usize, usize)> {
    let mut read = 0;
    let mut written = 0;
    while read < active {
        let index = nodes[read].0;
        let Some((left, right, next, cursor)) = children(nodes, active, read, siblings, used)
        else {
            return None;
        };
        let combined = parent.hash_parent(left, right);
        read = next;
        used = cursor;
        nodes[written] = (index / 2, combined);
        written += 1;
    }
    Some((written, used))
}

/// Authenticate the shortest complete opening at the start of a wire.
/// Subsequent messages can occupy the remainder of the same slice.
pub(crate) fn prefix<D: Copy>(
    nodes: &mut [(usize, D)],
    levels: usize,
    siblings: &[D],
    parent: &mut impl Parent<D>,
) -> Option<(D, usize)> {
    let mut active = nodes.len();
    let mut used = 0;
    let mut height = 0;
    while height < levels {
        let Some(next) = level(nodes, active, siblings, used, parent) else {
            return None;
        };
        (active, used) = next;
        height += 1;
    }
    if active == 1 && nodes[0].0 == 0 {
        Some((nodes[0].1, used))
    } else {
        None
    }
}

pub(super) fn root<D: Copy>(
    nodes: &mut [(usize, D)],
    levels: usize,
    siblings: &[D],
    parent: impl Fn(&D, &D) -> D,
) -> Option<D> {
    struct Pure<F>(F);
    impl<D, F: Fn(&D, &D) -> D> Parent<D> for Pure<F> {
        fn hash_parent(&mut self, left: &D, right: &D) -> D {
            (self.0)(left, right)
        }
    }
    let Some((digest, used)) = prefix(nodes, levels, siblings, &mut Pure(parent)) else {
        return None;
    };
    if used == siblings.len() {
        Some(digest)
    } else {
        None
    }
}
