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
        const TILE: usize = 4096;
        update_tiles(hi, TILE, half >= 4 * TILE, |i, dst| {
            for (d, &s) in dst.iter_mut().zip(&lo[i * TILE..]) {
                *d = pre.mul(s);
            }
        });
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
    // Save each prefix *before* its factor, then reuse that slot for the ratio.
    let mut scale = F128::ONE;
    let mut ratios = Vec::with_capacity(y.len());
    for &coord in y {
        ratios.push(scale);
        scale = scale.mul(F128::ONE.xor(coord));
    }
    let mut inv = scale.inv()?;
    for (prefix, &coord) in ratios.iter_mut().zip(y).rev() {
        // In characteristic two, y/(1+y) = 1 + 1/(1+y).
        *prefix = F128::ONE.xor(inv.mul(*prefix));
        inv = inv.mul(F128::ONE.xor(coord));
    }
    Some((scale, ratios))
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

/// Each tile has its own output slice and shares the input weights.
fn update_tiles(
    dst: &mut [F128],
    width: usize,
    parallel: bool,
    update: impl Fn(usize, &mut [F128]) + Sync,
) {
    if parallel && rayon::current_num_threads() > 1 {
        dst.par_chunks_mut(width)
            .enumerate()
            .for_each(|(i, tile)| update(i, tile));
    } else {
        for (i, tile) in dst.chunks_mut(width).enumerate() {
            update(i, tile);
        }
    }
}

/// The low coordinates select an entry within a tile, the high ones scale the tile.
/// A small table fits entirely in one tile.
fn tile_bits(dim: usize) -> usize {
    if dim < 10 {
        dim
    } else {
        (dim / 2).clamp(6, 10)
    }
}

/// Add the scaled monomial weights to `dst` without building a full temporary table.
pub fn accumulate_monomial_weights(
    dst: &mut [F128],
    coords: &[F128],
    weight: F128,
    parallel: bool,
) {
    assert_eq!(dst.len(), 1usize << coords.len());
    if weight == F128::ZERO {
        return;
    }
    let (lo, hi) = coords.split_at(tile_bits(coords.len()));
    let low = monomial_weights(lo);
    let high = monomial_weights_scaled(hi, weight);
    update_tiles(dst, low.len(), parallel && coords.len() >= 12, |i, tile| {
        if high[i] != F128::ZERO {
            let pre = PrecompR::new(high[i]);
            for (d, &w) in tile.iter_mut().zip(&low) {
                *d = d.xor(pre.mul(w));
            }
        }
    });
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

/// Add one scaled base-field monomial claim.
pub fn accumulate_monomial_gf64(
    dst: &mut [F128],
    coords_gf64: &[u64],
    weight: F128,
    parallel: bool,
) {
    accumulate_claims(dst, [(coords_gf64, weight)], parallel);
}

/// Accumulate all products in a tile before reducing each destination once.
pub fn accumulate_monomial_gf64_batch(
    dst: &mut [F128],
    claims: &[(Vec<u64>, F128)],
    parallel: bool,
) {
    accumulate_claims(
        dst,
        claims.iter().map(|(p, w)| (p.as_slice(), *w)),
        parallel,
    );
}

fn accumulate_claims<'a>(
    dst: &mut [F128],
    claims: impl IntoIterator<Item = (&'a [u64], F128)>,
    parallel: bool,
) {
    const MAX_LO_BITS: usize = 9;
    // Every nonempty batch has a power-of-two destination.
    let dim = dst.len().trailing_zeros() as usize;
    let bits = (dim / 2).clamp(3, MAX_LO_BITS).min(dim);
    let mut tables = Vec::new();
    for (point, weight) in claims {
        assert_eq!(dst.len(), 1usize << point.len());
        if weight == F128::ZERO {
            continue;
        }
        let (lo, hi) = point.split_at(bits);
        let low: Vec<_> = monomial_weights_gf64(lo)
            .into_iter()
            .map(PrecompGf64::new)
            .collect();
        let high: Vec<_> = monomial_weights_gf64(hi)
            .into_iter()
            .map(|x| weight.mul_gf64(x))
            .collect();
        tables.push((low, high));
    }
    if tables.is_empty() {
        return;
    }
    update_tiles(dst, 1 << bits, parallel && dim >= 11, |i, tile| {
        let red = Gf64Reducer::new();
        let zero = PrecompGf64::new(0).mul_unred(F128::ZERO);
        let mut acc = [zero; 1 << MAX_LO_BITS];
        for (low, high) in &tables {
            if high[i] != F128::ZERO {
                for (a, w) in acc.iter_mut().zip(low) {
                    *a = a.add(w.mul_unred(high[i]));
                }
            }
        }
        for (d, &a) in tile.iter_mut().zip(&acc) {
            *d = red.xor_reduce(*d, a);
        }
    });
}

/// Evaluate the even and odd coefficients together, reusing the same weights.
pub fn eval_even_odd_monomial(table: &[F128], coords: &[F128], parallel: bool) -> (F128, F128) {
    assert_eq!(table.len(), 2usize << coords.len());
    let (lo, hi) = coords.split_at(tile_bits(coords.len()));
    let low = monomial_weights(lo);
    let high = monomial_weights(hi);
    let width = 2 * low.len();
    let zero = (F128::ZERO, F128::ZERO);
    let add = |x: (F128, F128), y: (F128, F128)| (x.0.xor(y.0), x.1.xor(y.1));
    let eval = |(tile, &scale): (&[F128], &F128)| {
        if scale == F128::ZERO {
            return zero;
        }
        let mut even = UnredAcc::default();
        let mut odd = UnredAcc::default();
        for (pair, &weight) in tile.chunks_exact(2).zip(&low) {
            even.mac(pair[0], weight);
            odd.mac(pair[1], weight);
        }
        (even.reduce().mul(scale), odd.reduce().mul(scale))
    };
    if parallel && coords.len() >= 12 && rayon::current_num_threads() > 1 {
        table
            .par_chunks(width)
            .zip(&high)
            .with_min_len(16)
            .map(eval)
            .reduce(|| zero, add)
    } else {
        table.chunks(width).zip(&high).map(eval).fold(zero, add)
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
    // `start` is relative to this subtree. Only recurse into the portion
    // covered by the output slice, including when it straddles the midpoint.
    fn fill(point: &[F128], start: usize, out: &mut [F128], weight: F128) {
        let Some((&r, rest)) = point.split_last() else {
            out[0] = weight;
            return;
        };
        let half = 1usize << rest.len();
        let (lo, hi) = out.split_at_mut(half.saturating_sub(start).min(out.len()));
        let right = weight.mul(r);
        if !lo.is_empty() {
            fill(rest, start, lo, weight.xor(right));
        }
        if !hi.is_empty() {
            fill(rest, start.saturating_sub(half), hi, right);
        }
    }
    let mut out = vec![F128::ZERO; len];
    fill(point, start, &mut out, F128::ONE);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_and_ratios_match_direct_boolean_expansion() {
        let mut point = Vec::new();
        for k in 0..=7 {
            let full = eq_table_boolean(&point);
            let (scale, ratios) = boolean_to_0inf_coords(&point).unwrap();
            assert_eq!(monomial_weights_scaled(&ratios, scale), full);
            for start in 0..=full.len() {
                for end in start..=full.len() {
                    assert_eq!(eq_range(&point, start, end - start), full[start..end]);
                }
            }
            point.push(F128::new(k, k * k));
        }
        point[3] = F128::ONE;
        assert!(boolean_to_0inf_coords(&point).is_none());
        assert_eq!(eq_table(&point), eq_table_boolean(&point));
    }

    #[test]
    fn tiled_operations_match_explicit_weights() {
        let weight = F128::new(5, 9);
        for dim in [0, 1, 3, 5, 6, 9, 10, 11, 12, 15] {
            let point: Vec<_> = (0..dim).map(|i| F128::new(i + 2, 2 * i + 1)).collect();
            let weights = monomial_weights(&point);
            let table: Vec<_> = (0..2 * weights.len() as u64)
                .map(|i| F128::new(i, i * i + 1))
                .collect();
            let sum = |parity: usize| {
                weights.iter().enumerate().fold(F128::ZERO, |acc, (i, &w)| {
                    acc.xor(w.mul(table[2 * i + parity]))
                })
            };
            let coords: Vec<_> = (0..dim).map(|i| 7 * i + 3).collect();
            let other: Vec<_> = (0..dim).collect();
            let claims = [
                (coords.clone(), weight),
                (other.clone(), F128::ONE),
                (coords.clone(), F128::ZERO),
            ];
            let scaled = |p: &[u64], w| {
                monomial_weights_scaled(
                    &p.iter().copied().map(F128::from_gf64).collect::<Vec<_>>(),
                    w,
                )
            };
            let initial = vec![weight; weights.len()];
            let accumulate = |a: &[F128], b: Vec<F128>| {
                a.iter().zip(b).map(|(x, y)| x.xor(y)).collect::<Vec<_>>()
            };
            let single = accumulate(&initial, scaled(&coords, weight));
            let both = accumulate(&single, scaled(&other, F128::ONE));
            for parallel in [false, true] {
                assert_eq!(
                    eval_even_odd_monomial(&table, &point, parallel),
                    (sum(0), sum(1))
                );
                let mut dst = initial.clone();
                accumulate_monomial_weights(&mut dst, &point, weight, parallel);
                assert_eq!(
                    dst,
                    accumulate(&initial, monomial_weights_scaled(&point, weight))
                );
                let mut dst = initial.clone();
                accumulate_monomial_gf64(&mut dst, &coords, weight, parallel);
                assert_eq!(dst, single);
                let mut dst = initial.clone();
                accumulate_monomial_gf64_batch(&mut dst, &[], parallel);
                assert_eq!(dst, initial);
                accumulate_monomial_gf64_batch(&mut dst, &claims, parallel);
                assert_eq!(dst, both);
            }
        }
    }
}
