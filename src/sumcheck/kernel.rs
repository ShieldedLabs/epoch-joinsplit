//! Linear pair sums and in-place or out-of-place folding.

use rayon::prelude::*;

use super::fold_pair;

use crate::field::{F128, PrecompR, UnredAcc};

/// Unscaled subcube evaluations `(v_eval, g2)` for one `EQ`-factored quadratic sumcheck round:
/// - `g2 = \sum_k EQ(y_rest, k) * (a_{2k} ^ a_{2k+1}) * (b_{2k} ^ b_{2k+1})` (evaluation at `\infty`),
/// - `v_eval = G(1)` when `evaluated_at_one == true` (`y_cur != 1`), or `G(0)` when `y_cur == 1`.
#[derive(Clone, Copy, Debug)]
pub struct RoundEvalSums {
    pub v_eval: F128,
    pub g2: F128,
    pub evaluated_at_one: bool,
}

/// Evaluate quadratic polynomial `[p0, p1, p2]` for `<word(t), weights(t)>` over `k` pairs
/// (`word(t) = w_{2k} + t * (w_{2k} ^ w_{2k+1})`, using `(0, 1, \infty)` Karatsuba via `UnredAcc`).
pub fn sum_linear_pairs(word: &[F128], weights: &[F128], parallel: bool) -> [F128; 3] {
    assert_eq!(word.len(), weights.len());
    assert_eq!(word.len() & 1, 0);
    let pairs = word.len() >> 1;

    let eval_chunk = |w_sub: &[F128], l_sub: &[F128]| -> (F128, F128, F128) {
        let mut acc0 = UnredAcc::default();
        let mut acc1 = UnredAcc::default();
        let mut acc_inf = UnredAcc::default();
        for k in 0..(w_sub.len() >> 1) {
            let w0 = w_sub[2 * k];
            let w1 = w_sub[2 * k + 1];
            let l0 = l_sub[2 * k];
            let l1 = l_sub[2 * k + 1];
            acc0.mac(w0, l0);
            acc1.mac(w1, l1);
            acc_inf.mac(w0.xor(w1), l0.xor(l1));
        }
        (acc0.reduce(), acc1.reduce(), acc_inf.reduce())
    };

    let (v0, v1, p2) = if parallel && pairs >= 4096 && rayon::current_num_threads() > 1 {
        word.par_chunks(4096)
            .zip(weights.par_chunks(4096))
            .map(|(wc, lc)| eval_chunk(wc, lc))
            .reduce(
                || (F128::ZERO, F128::ZERO, F128::ZERO),
                |(a0, a1, a2), (b0, b1, b2)| (a0.xor(b0), a1.xor(b1), a2.xor(b2)),
            )
    } else {
        eval_chunk(word, weights)
    };
    [v0, v0.xor(v1).xor(p2), p2]
}

// Each contiguous source pair belongs to exactly one output. The serial
// path and each Rayon chunk use the same loop and precomputed challenge.
#[inline(always)]
fn fold_into_chunk(src: &[F128], dst: &mut [F128], pre: &PrecompR) {
    let mut i = 0;
    while i < dst.len() {
        dst[i] = fold_pair(src[2 * i], src[2 * i + 1], pre);
        i += 1;
    }
}

/// Standalone single-layer fold `dst[k] = src[2k] ^ r * (src[2k] ^ src[2k + 1])`.
pub fn fold_layer_into(src: &[F128], dst: &mut [F128], r: F128, parallel: bool) {
    assert_eq!(src.len(), 2 * dst.len());
    let pre = PrecompR::new(r);
    if parallel && dst.len() >= 4096 && rayon::current_num_threads() > 1 {
        dst.par_chunks_mut(2048)
            .zip(src.par_chunks(4096))
            .for_each(|(dst, src)| fold_into_chunk(src, dst, &pre));
    } else {
        fold_into_chunk(src, dst, &pre);
    }
}

/// Fold independent tiles in place, then concatenate their live prefixes.
pub fn fold_layer_in_place(values: &mut Vec<F128>, r: F128, parallel: bool) {
    let half = values.len() / 2;
    fold_layer_prefix(values, r, parallel);
    values.truncate(half);
    if values.capacity() - values.len() >= 1 << 17 {
        values.shrink_to_fit();
    }
}

// Increasing indices preserve the unread suffix starting at 2*i.
#[inline(always)]
fn fold_tile(tile: &mut [F128], pre: &PrecompR) {
    let mut i = 0;
    while i < tile.len() / 2 {
        tile[i] = fold_pair(tile[2 * i], tile[2 * i + 1], pre);
        i += 1;
    }
}

pub fn fold_layer_prefix(values: &mut [F128], r: F128, parallel: bool) {
    let pre = PrecompR::new(r);
    const TILE: usize = 8192;
    if parallel && values.len() > TILE && rayon::current_num_threads() > 1 {
        values
            .par_chunks_mut(TILE)
            .for_each(|tile| fold_tile(tile, &pre));
        compact_halves(values, TILE);
    } else {
        fold_tile(values, &pre);
    }
}

/// After all workers have finished reading, concatenate the first half of each tile.
pub(crate) fn compact_halves(values: &mut [F128], tile: usize) {
    for start in (tile..values.len()).step_by(tile) {
        let n = tile.min(values.len() - start) / 2;
        values.copy_within(start..start + n, start / 2);
    }
}
