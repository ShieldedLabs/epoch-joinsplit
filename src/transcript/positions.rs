//! Maintain a sorted set of the positions already drawn.

// Lower bound on the sorted prefix. Using only indexed reads keeps the
// production search available to the verifier translation.
fn lower_bound(xs: &[usize], pos: usize) -> usize {
    let mut lo = 0;
    let mut hi = xs.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if xs[mid] < pos {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

pub(super) fn insert(xs: &mut Vec<usize>, pos: usize) {
    let i = lower_bound(xs, pos);
    if i == xs.len() {
        xs.push(pos);
    } else if xs[i] != pos {
        xs.insert(i, pos);
    }
}
