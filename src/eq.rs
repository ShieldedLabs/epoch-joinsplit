//! Multilinear equality & `(0, \infty)` monomial partial-expansion primitives shared across
//! `inner` (zerocheck / sumcheck message aggregation) and `outer` (Reed–Solomon coordinates and OOD batching).
//!
//! # Two Dual Bases
//! 1. **`(0, \infty)` (Monomial) Basis (`(1, x_l)` per bit):**
//!    - Weight at index `i` is `scale * \prod_{l: bit_l(i)=1} x_l`.
//!    - Expanding `2^v` entries takes **`2^v - 1` `PrecompR` multiplications** (copying the low half
//!      is free; only the high half is multiplied by `x_l`), half the multiplications of `{0, 1}`.
//!    - Any Boolean `{0, 1}` point `y` (`y_l != 1`) converts to `(0, \infty)` in **1 single
//!      Montgomery batch inversion** via `x_l = y_l / (1 + y_l)` and `scale = \prod_l (1 + y_l)`:
//!      `EQ(y, i) = scale * \prod_{l: bit_l(i)=1} x_l`.
//!    - [`split_eq_0inf`] splits coordinates into 8-bit (`256`-entry = `4 KiB` L1D-hot) chunks so
//!      sumcheck prover message aggregation never materializes or folds a full `2^m` `eq` table!
//! 2. **`{0, 1}` (Boolean) Basis (`(1 + y_l, y_l)` per bit):**
//!    - [`eq_bit`], [`eq_eval`], [`eq_table`], [`eq_range`].

use rayon::prelude::*;

use crate::field::{F128, Gf64Reducer, PrecompGf64, PrecompR, UnredAcc, gf64_mul};

// ============================================================================
// 1. `(0, \infty)` Monomial & Partial-Chunked `EQ` Expansion
// ============================================================================

/// Expand `coords[0..v]` in the `(0, \infty)` basis with initial scalar `init`:
/// `out[i] = init * \prod_{l: bit_l(i)=1} coords[l]` (`2^v - 1` `PrecompR` multiplications).
pub fn monomial_weights_scaled(coords: &[F128], init: F128) -> Vec<F128> {
    let k = 1usize << coords.len();
    let mut weights = vec![F128::ZERO; k];
    if init == F128::ZERO {
        return weights;
    }
    weights[0] = init;
    for (l, &xl) in coords.iter().enumerate() {
        let half = 1usize << l;
        if xl == F128::ZERO {
            continue;
        }
        let pre = PrecompR::new(xl);
        let (lo, hi) = weights[..2 * half].split_at_mut(half);
        if half >= 16_384 && rayon::current_num_threads() > 1 {
            hi.par_chunks_mut(4096)
                .zip(lo.par_chunks(4096))
                .for_each(|(dst, src)| {
                    for (d, &s) in dst.iter_mut().zip(src) {
                        *d = pre.mul(s);
                    }
                });
        } else {
            for i in 0..half {
                hi[i] = pre.mul(lo[i]);
            }
        }
    }
    weights
}

/// Expand `coords[0..v]` in the `(0, \infty)` basis (`out[i] = \prod_{l: bit_l(i)=1} coords[l]`).
#[inline]
pub fn monomial_weights(coords: &[F128]) -> Vec<F128> {
    monomial_weights_scaled(coords, F128::ONE)
}

/// Convert Boolean `{0, 1}` coordinates `y[0..m]` (`y_l != 1`) to `(0, \infty)` ratios
/// `x_l = y_l / (1 + y_l)` and overall scale `D = \prod_l (1 + y_l)` using **1 single `F128::inv`**.
/// Returns `None` iff at least one coordinate equals `F128::ONE`.
pub fn boolean_to_0inf_coords(y: &[F128]) -> Option<(F128, Vec<F128>)> {
    if y.is_empty() {
        return Some((F128::ONE, Vec::new()));
    }
    let m = y.len();
    let mut one_plus = Vec::with_capacity(m);
    let mut pref = Vec::with_capacity(m);
    let mut acc = F128::ONE;
    for &yl in y {
        let d = F128::ONE.xor(yl);
        if d == F128::ZERO {
            return None;
        }
        acc = acc.mul(d);
        one_plus.push(d);
        pref.push(acc);
    }
    let d_total = acc;
    let mut inv_acc = d_total.inv()?;
    let mut x = vec![F128::ZERO; m];
    for l in (1..m).rev() {
        let inv_dl = inv_acc.mul(pref[l - 1]);
        inv_acc = inv_acc.mul(one_plus[l]);
        x[l] = y[l].mul(inv_dl);
    }
    x[0] = y[0].mul(inv_acc);
    Some((d_total, x))
}

/// Split Boolean `EQ(y_rest, ·)` into `(lo_bits, eq_lo, eq_hi)` (`lo_bits <= 8` -> `<= 4 KiB` in L1D)
/// via `(0, \infty)` monomial expansion (`1` `PrecompR` mul/entry + `1` batch inversion),
/// falling back seamlessly to `eq_table` if any coordinate equals `F128::ONE`.
#[inline]
pub fn split_eq_0inf(y_rest: &[F128]) -> (usize, Vec<F128>, Vec<F128>) {
    let rem = y_rest.len();
    let lo_bits = rem.min(8);
    if let Some((d_total, x)) = boolean_to_0inf_coords(y_rest) {
        let eq_lo = monomial_weights(&x[..lo_bits]);
        let eq_hi = monomial_weights_scaled(&x[lo_bits..], d_total);
        (lo_bits, eq_lo, eq_hi)
    } else {
        (
            lo_bits,
            eq_table(&y_rest[..lo_bits]),
            eq_table(&y_rest[lo_bits..]),
        )
    }
}

/// L1-tiled `(0, \infty)` accumulation `dst[i] ^= weight * \prod_{l: bit_l(i)=1} coords[l]`,
/// used by `outer` to batch OOD and stage-boundary evaluation claims into `lin_weights`
/// in a single cache-hot pass without allocating `2^v` temporary vectors!
pub fn accumulate_monomial_weights(
    dst: &mut [F128],
    coords: &[F128],
    weight: F128,
    parallel: bool,
) {
    let n = 1usize << coords.len();
    assert_eq!(dst.len(), n);
    if weight == F128::ZERO {
        return;
    }
    if coords.len() < 10 {
        let bw = monomial_weights_scaled(coords, weight);
        for (d, &b) in dst.iter_mut().zip(&bw) {
            *d = d.xor(b);
        }
        return;
    }

    let lo_dim = (coords.len() / 2).clamp(6, 10);
    let lo_len = 1usize << lo_dim;
    let bw_lo = monomial_weights(&coords[..lo_dim]);
    let bw_hi = monomial_weights_scaled(&coords[lo_dim..], weight);

    if parallel && n >= 4096 && rayon::current_num_threads() > 1 {
        dst.par_chunks_mut(lo_len)
            .zip(bw_hi.par_iter())
            .for_each(|(tile, &w_hi)| {
                if w_hi != F128::ZERO {
                    let pre = PrecompR::new(w_hi);
                    for (d, &b_lo) in tile.iter_mut().zip(&bw_lo) {
                        *d = d.xor(pre.mul(b_lo));
                    }
                }
            });
    } else {
        for (tile, &w_hi) in dst.chunks_mut(lo_len).zip(&bw_hi) {
            if w_hi != F128::ZERO {
                let pre = PrecompR::new(w_hi);
                for (d, &b_lo) in tile.iter_mut().zip(&bw_lo) {
                    *d = d.xor(pre.mul(b_lo));
                }
            }
        }
    }
}

/// Expand `coords[0..v]` (`GF(2^64)`) in the `(0, \infty)` basis:
/// `out[i] = \prod_{l: bit_l(i)=1} coords[l]` (`u64`s in `GF(2^64)`).
pub fn monomial_weights_gf64(coords: &[u64]) -> Vec<u64> {
    let k = 1usize << coords.len();
    let mut weights = Vec::with_capacity(k);
    let mut idx = 0usize;
    while idx < k {
        weights.push(0u64);
        idx += 1;
    }
    weights[0] = 1;
    let mut l = 0usize;
    while l < coords.len() {
        let xl = coords[l];
        let half = 1usize << l;
        if xl != 0 {
            let mut i = 0usize;
            while i < half {
                let w = gf64_mul(weights[i], xl);
                weights[half + i] = w;
                i += 1;
            }
        }
        l += 1;
    }
    weights
}

/// L1-tiled `(0, \infty)` accumulation for base-field `GF(2^64)` coordinates `coords_gf64[0..v]`:
/// `dst[i] ^= weight * \prod_{l: bit_l(i)=1} coords_gf64[l]` (`2x` faster than `F128` `coords` via `PrecompGf64`!).
pub fn accumulate_monomial_gf64(
    dst: &mut [F128],
    coords_gf64: &[u64],
    weight: F128,
    parallel: bool,
) {
    let n = 1usize << coords_gf64.len();
    assert_eq!(dst.len(), n);
    if weight == F128::ZERO {
        return;
    }
    if coords_gf64.len() < 10 {
        let bw = monomial_weights_gf64(coords_gf64);
        let red = Gf64Reducer::new();
        for (d, &b) in dst.iter_mut().zip(&bw) {
            if b != 0 {
                *d = red.xor_reduce(*d, PrecompGf64::new(b).mul_unred(weight));
            }
        }
        return;
    }

    let lo_dim = (coords_gf64.len() / 2).clamp(6, 10);
    let lo_len = 1usize << lo_dim;
    let bw_lo: Vec<PrecompGf64> = monomial_weights_gf64(&coords_gf64[..lo_dim])
        .into_iter()
        .map(PrecompGf64::new)
        .collect();
    let bw_hi: Vec<F128> = monomial_weights_gf64(&coords_gf64[lo_dim..])
        .into_iter()
        .map(|u| weight.mul_gf64(u))
        .collect();

    if parallel && n >= 4096 && rayon::current_num_threads() > 1 {
        dst.par_chunks_mut(lo_len)
            .zip(bw_hi.par_iter())
            .for_each(|(tile, &w_hi)| {
                if w_hi != F128::ZERO {
                    let red = Gf64Reducer::new();
                    for (d, p_lo) in tile.iter_mut().zip(&bw_lo) {
                        *d = red.xor_reduce(*d, p_lo.mul_unred(w_hi));
                    }
                }
            });
    } else {
        let red = Gf64Reducer::new();
        for (tile, &w_hi) in dst.chunks_mut(lo_len).zip(&bw_hi) {
            if w_hi != F128::ZERO {
                for (d, p_lo) in tile.iter_mut().zip(&bw_lo) {
                    *d = red.xor_reduce(*d, p_lo.mul_unred(w_hi));
                }
            }
        }
    }
}

/// Fused single-pass L1-tiled `(0, \infty)` accumulation for a batch of base-field `GF(2^64)`
/// monomial claims `(coords_gf64, weight)` (`stageLink` predecessor coset claims):
/// Accumulates all `claims.len()` unreduced `UnredGf64` products in L1D (`<= 16 KiB` tile buffer)
/// and executes **only 1 modular reduction and 1 read/write of `dst` per slot** instead of
/// `claims.len()` (`~45x` fewer modular reductions and memory sweeps!).
pub fn accumulate_monomial_gf64_batch(
    dst: &mut [F128],
    claims: &[(Vec<u64>, F128)],
    parallel: bool,
) {
    if claims.is_empty() {
        return;
    }
    let dim = claims[0].0.len();
    let n = 1usize << dim;
    assert_eq!(dst.len(), n);
    if claims.len() == 1 || dim < 6 {
        for (coords, w) in claims {
            accumulate_monomial_gf64(dst, coords, *w, parallel);
        }
        return;
    }

    const MAX_LO_LEN: usize = 512;
    let lo_dim = (dim / 2).clamp(3, 9);
    let lo_len = 1usize << lo_dim;
    debug_assert!(lo_len <= MAX_LO_LEN);

    let prepped: Vec<(Vec<PrecompGf64>, Vec<F128>)> = claims
        .iter()
        .filter(|&&(_, w)| w != F128::ZERO)
        .map(|&(ref coords, w)| {
            assert_eq!(coords.len(), dim);
            let bw_lo = monomial_weights_gf64(&coords[..lo_dim])
                .into_iter()
                .map(PrecompGf64::new)
                .collect();
            let bw_hi = monomial_weights_gf64(&coords[lo_dim..])
                .into_iter()
                .map(|u| w.mul_gf64(u))
                .collect();
            (bw_lo, bw_hi)
        })
        .collect();
    if prepped.is_empty() {
        return;
    }

    let update_tile = |hi_idx: usize, tile: &mut [F128]| {
        let red = Gf64Reducer::new();
        let zero_u = PrecompGf64::new(0).mul_unred(F128::ZERO);
        let mut acc = [zero_u; MAX_LO_LEN];
        for &(ref bw_lo, ref bw_hi) in &prepped {
            let w_hi = bw_hi[hi_idx];
            if w_hi != F128::ZERO {
                for i in 0..lo_len {
                    acc[i] = acc[i].add(bw_lo[i].mul_unred(w_hi));
                }
            }
        }
        for i in 0..lo_len {
            tile[i] = red.xor_reduce(tile[i], acc[i]);
        }
    };

    if parallel && n >= 2048 && rayon::current_num_threads() > 1 {
        dst.par_chunks_mut(lo_len)
            .enumerate()
            .for_each(|(hi_idx, tile)| update_tile(hi_idx, tile));
    } else {
        for (hi_idx, tile) in dst.chunks_mut(lo_len).enumerate() {
            update_tile(hi_idx, tile);
        }
    }
}

/// Single-pass L1-tiled `(0, \infty)` evaluation of `(evenHalf(table), oddHalf(table))` at `coords`
/// (`oneFoldRound` Move 2: `e_0 = novelMessagePoly(evenHalf).eval(z)`, `e_1 = novelMessagePoly(oddHalf).eval(z)`!).
pub fn eval_even_odd_monomial(table: &[F128], coords: &[F128], parallel: bool) -> (F128, F128) {
    let half = 1usize << coords.len();
    assert_eq!(table.len(), 2 * half);
    if coords.is_empty() {
        return (table[0], table[1]);
    }
    if coords.len() < 10 {
        let bw = monomial_weights(coords);
        let mut acc0 = UnredAcc::default();
        let mut acc1 = UnredAcc::default();
        for (i, &w) in bw.iter().enumerate() {
            acc0.mac(table[2 * i], w);
            acc1.mac(table[2 * i + 1], w);
        }
        return (acc0.reduce(), acc1.reduce());
    }

    let lo_dim = (coords.len() / 2).clamp(6, 10);
    let lo_len = 1usize << lo_dim;
    let pair_tile_len = 2 * lo_len;
    let bw_lo = monomial_weights(&coords[..lo_dim]);
    let bw_hi = monomial_weights(&coords[lo_dim..]);

    if parallel && half >= 4096 && rayon::current_num_threads() > 1 {
        table
            .par_chunks(pair_tile_len)
            .zip(bw_hi.par_iter())
            .with_min_len(16)
            .map(|(tile, &w_hi)| {
                if w_hi == F128::ZERO {
                    return (F128::ZERO, F128::ZERO);
                }
                let mut acc0 = UnredAcc::default();
                let mut acc1 = UnredAcc::default();
                for i in 0..lo_len {
                    let w = bw_lo[i];
                    acc0.mac(tile[2 * i], w);
                    acc1.mac(tile[2 * i + 1], w);
                }
                (acc0.reduce().mul(w_hi), acc1.reduce().mul(w_hi))
            })
            .reduce(
                || (F128::ZERO, F128::ZERO),
                |x, y| (x.0.xor(y.0), x.1.xor(y.1)),
            )
    } else {
        let mut tot0 = UnredAcc::default();
        let mut tot1 = UnredAcc::default();
        for (tile, &w_hi) in table.chunks(pair_tile_len).zip(&bw_hi) {
            if w_hi == F128::ZERO {
                continue;
            }
            let mut acc0 = UnredAcc::default();
            let mut acc1 = UnredAcc::default();
            for i in 0..lo_len {
                let w = bw_lo[i];
                acc0.mac(tile[2 * i], w);
                acc1.mac(tile[2 * i + 1], w);
            }
            tot0.mac(acc0.reduce(), w_hi);
            tot1.mac(acc1.reduce(), w_hi);
        }
        (tot0.reduce(), tot1.reduce())
    }
}

// ============================================================================
// 2. `{0, 1}` Boolean `EQ` Helpers
// ============================================================================

/// Characteristic-2 single-variable equality `EQ(x, y) = x * y + (1 + x) * (1 + y) = 1 + x + y`.
#[inline(always)]
pub fn eq_bit(x: F128, y: F128) -> F128 {
    F128::ONE.xor(x).xor(y)
}

/// Evaluate `EQ(x, y) = \prod_i (1 + x_i + y_i)` for two `m`-element points in `F128^m`.
#[inline]
pub fn eq_eval(x: &[F128], y: &[F128]) -> F128 {
    assert_eq!(x.len(), y.len());
    let mut acc = F128::ONE;
    let mut i = 0usize;
    while i < x.len() {
        acc = acc.mul(eq_bit(x[i], y[i]));
        i += 1;
    }
    acc
}

/// Direct `{0, 1}` Boolean-basis multilinear equality table `scale * EQ(point, i)`.
pub fn eq_table_boolean_scaled(point: &[F128], scale: F128) -> Vec<F128> {
    let mut tbl = Vec::with_capacity(1usize << point.len());
    tbl.push(scale);
    let mut k = 0usize;
    while k < point.len() {
        let r = point[k];
        let pre_r = PrecompR::new(r);
        let pre_one_plus_r = PrecompR::new(F128::ONE.xor(r));
        let cur_len = tbl.len();
        let mut i = 0usize;
        while i < cur_len {
            let v = tbl[i];
            tbl[i] = pre_one_plus_r.mul(v);
            tbl.push(pre_r.mul(v));
            i += 1;
        }
        k += 1;
    }
    tbl
}

/// Direct `{0, 1}` Boolean-basis multilinear equality table `EQ(point, i)`.
#[inline]
pub fn eq_table_boolean(point: &[F128]) -> Vec<F128> {
    eq_table_boolean_scaled(point, F128::ONE)
}

/// Multilinear equality table `scale * EQ(point, i)` for `i in 0 .. (1 << point.len())`.
/// Uses `(0, \infty)` monomial expansion (`2^m - 1` `PrecompR` muls + `1` batch inversion) when
/// `point.len() >= 4` and no coordinate equals `1`, halving multiplication count vs `{0, 1}` doubling.
pub fn eq_table_scaled(point: &[F128], scale: F128) -> Vec<F128> {
    if scale == F128::ZERO {
        return vec![F128::ZERO; 1usize << point.len()];
    }
    if point.len() >= 4
        && let Some((d_total, x)) = boolean_to_0inf_coords(point)
    {
        return monomial_weights_scaled(&x, scale.mul(d_total));
    }
    eq_table_boolean_scaled(point, scale)
}

/// Multilinear equality table `EQ(point, i)` for `i in 0 .. (1 << point.len())`.
#[inline]
pub fn eq_table(point: &[F128]) -> Vec<F128> {
    eq_table_scaled(point, F128::ONE)
}

/// Evaluate `EQ(point, i)` ONLY on the contiguous sub-range `start .. start + len` in
/// `O(len + point.len())` field multiplications and `O(len)` memory.
pub fn eq_range(point: &[F128], start: usize, len: usize) -> Vec<F128> {
    if len == 0 {
        return Vec::new();
    }
    let total = 1usize << point.len();
    assert!(start + len <= total);
    if len * 2 >= total {
        let full = eq_table(point);
        return full[start..start + len].to_vec();
    }
    let mut out = vec![F128::ZERO; len];
    fn rec(
        point: &[F128],
        depth: usize,
        node_start: usize,
        weight: F128,
        q_start: usize,
        q_end: usize,
        out: &mut [F128],
    ) {
        if depth == 0 {
            out[node_start - q_start] = weight;
            return;
        }
        let half = 1usize << (depth - 1);
        let mid = node_start + half;
        let r = point[depth - 1];
        if q_start < mid {
            rec(
                point,
                depth - 1,
                node_start,
                weight.mul(F128::ONE.xor(r)),
                q_start,
                q_end,
                out,
            );
        }
        if q_end > mid {
            rec(point, depth - 1, mid, weight.mul(r), q_start, q_end, out);
        }
    }
    rec(
        point,
        point.len(),
        0,
        F128::ONE,
        start,
        start + len,
        &mut out,
    );
    out
}
