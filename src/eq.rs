//! Multilinear weights for the inner sumcheck and outer evaluation claims.
//! Monomials split a weight w into (w, wr). Boolean equality splits it
//! into (w + wr, wr). Both take a single multiplication in characteristic two.
//! The verifier keeps its direct expansion in [`eq_table_boolean_scaled`].

use rayon::prelude::*;

use crate::field::{F128, Gf64Reducer, PrecompGf64, PrecompR, UnredAcc, gf64_mul};

/// Expand `coords[0..v]` in the `(0, \infty)` basis with initial scalar `init`:
/// `out[i] = init * \prod_{l: bit_l(i)=1} coords[l]` (`2^v - 1` `PrecompR` multiplications).
pub fn monomial_weights_scaled(coords: &[F128], init: F128) -> Vec<F128> {
    expand::<false>(coords, init)
}

fn expand<const BOOLEAN: bool>(coords: &[F128], init: F128) -> Vec<F128> {
    let mut weights = vec![F128::ZERO; 1usize << coords.len()];
    if init == F128::ZERO {
        return weights;
    }
    weights[0] = init;
    for (l, &r) in coords.iter().enumerate() {
        if r == F128::ZERO {
            continue;
        }
        let pre = PrecompR::new(r);
        let half = 1usize << l;
        let (lo, hi) = weights[..2 * half].split_at_mut(half);
        let split = |(lo, hi): (&mut [F128], &mut [F128])| {
            for (left, right) in lo.iter_mut().zip(hi) {
                *right = pre.mul(*left);
                if BOOLEAN {
                    *left = left.xor(*right);
                }
            }
        };
        const TILE: usize = 4096;
        if half >= 4 * TILE && rayon::current_num_threads() > 1 {
            lo.par_chunks_mut(TILE)
                .zip(hi.par_chunks_mut(TILE))
                .for_each(split);
        } else {
            split((lo, hi));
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
/// `x_l = y_l / (1 + y_l)` and overall scale `D = \prod_l (1 + y_l)` with one field inversion.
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

/// The inner sumcheck splits off at most eight low bits. Preserve its
/// normalized low monomials when all coordinate ratios are defined.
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
    accumulate_weights(dst, coords, weight, parallel, monomial_weights_scaled)
}

pub(crate) fn accumulate_weights(
    dst: &mut [F128],
    coords: &[F128],
    weight: F128,
    parallel: bool,
    table: impl Fn(&[F128], F128) -> Vec<F128>,
) {
    assert_eq!(dst.len(), 1usize << coords.len());
    if weight == F128::ZERO {
        return;
    }
    let (lo, hi) = coords.split_at(tile_bits(coords.len()));
    let low = table(lo, F128::ONE);
    let high = table(hi, weight);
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
    eval_even_odd(table, coords, parallel, monomial_weights)
}

pub(crate) fn eval_even_odd(
    table: &[F128],
    coords: &[F128],
    parallel: bool,
    weights: impl Fn(&[F128]) -> Vec<F128>,
) -> (F128, F128) {
    assert_eq!(table.len(), 2usize << coords.len());
    let (lo, hi) = coords.split_at(tile_bits(coords.len()));
    let low = weights(lo);
    let high = weights(hi);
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
pub fn eq_table_scaled(point: &[F128], scale: F128) -> Vec<F128> {
    expand::<true>(point, scale)
}

/// Multilinear equality table `EQ(point, i)` for `i in 0 .. (1 << point.len())`.
#[inline]
pub fn eq_table(point: &[F128]) -> Vec<F128> {
    eq_table_scaled(point, F128::ONE)
}

/// Evaluate `EQ(point, i)` on the contiguous range `start .. start + len` in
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
    fn split_weights_reconstruct_the_boolean_table() {
        let point: Vec<_> = (0..11).map(|i| F128::new(i + 3, i + 7)).collect();
        // Exercise ordinary ratios and a zero denominator in either half.
        for index in [None, Some(0), Some(10)] {
            let mut input = point.clone();
            if let Some(i) = index {
                input[i] = F128::ONE;
            }
            let (bits, low, high) = split_eq_0inf(&input);
            assert_eq!(low.len(), 1 << bits);
            assert_eq!(high.len(), 1 << (input.len() - bits));
            for (i, value) in eq_table_boolean(&input).into_iter().enumerate() {
                assert_eq!(high[i >> bits].mul(low[i % low.len()]), value);
            }
        }
    }

    #[test]
    fn boolean_tiles_match_the_verifier_even_at_zero_and_one() {
        for dim in [0, 1, 9, 12, 15, 17] {
            let mut point: Vec<_> = (0..dim).map(|i| F128::new(i + 5, i + 2)).collect();
            let scale = F128::new(29, 47);
            for exceptional in [false, true] {
                if exceptional && dim > 0 {
                    point[0] = F128::ZERO;
                    point[dim as usize - 1] = F128::ONE;
                }
                let expected = eq_table_boolean_scaled(&point, scale);
                assert_eq!(eq_table_scaled(&point, scale), expected);
                let mut dst = vec![F128::ONE; expected.len()];
                accumulate_weights(&mut dst, &point, scale, true, eq_table_scaled);
                assert!(
                    dst.iter()
                        .zip(&expected)
                        .all(|(d, &w)| *d == w.xor(F128::ONE))
                );

                let table: Vec<_> = (0..2 * expected.len() as u64)
                    .map(|i| F128::new(i, i * i + 3))
                    .collect();
                let (even, odd) = eval_even_odd(&table, &point, true, eq_table);
                let direct = |j| {
                    expected
                        .iter()
                        .enumerate()
                        .fold(F128::ZERO, |acc, (i, &w)| acc.xor(w.mul(table[2 * i + j])))
                };
                assert_eq!([even.mul(scale), odd.mul(scale)], [direct(0), direct(1)]);
            }
        }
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
