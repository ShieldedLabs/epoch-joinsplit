//! Accumulate repeated frame instances in six-bit buckets. Each batch
//! shares the same invocation weights across up to four local words.
use super::Tile;
use super::algebra::{FrobTables, slice_6bit, subset_sum_6b_pairs, tower_poly_mul};
use crate::field::F128;

type Batch = [F128; 4];
const ZERO: Batch = [F128::ZERO; 4];

#[inline(always)]
fn add(dst: &mut Batch, values: Batch) {
    for i in 0..4 {
        dst[i] = dst[i].xor(values[i]);
    }
}

thread_local! {
    static BUCKETS: std::cell::RefCell<Box<[[Batch; 64]; 21]>> =
        std::cell::RefCell::new(Box::new([[ZERO; 64]; 21]));
}

// Sum the upper half for each bit, then combine both halves for the next bit.
// Clear the large buckets as we read them so the next batch can reuse them.
fn reduce(buckets: &mut [Batch; 64]) -> [Batch; 6] {
    let mut sums = [ZERO; 6];
    let mut low = [ZERO; 32];
    for i in 0..32 {
        let hi = std::mem::replace(&mut buckets[i + 32], ZERO);
        low[i] = std::mem::replace(&mut buckets[i], ZERO);
        add(&mut sums[5], hi);
        add(&mut low[i], hi);
    }
    for bit in (2..5).rev() {
        let half = 1 << bit;
        for i in 0..half {
            let hi = low[i + half];
            add(&mut sums[bit], hi);
            add(&mut low[i], hi);
        }
    }
    sums[0] = low[1];
    sums[1] = low[2];
    add(&mut sums[0], low[3]);
    add(&mut sums[1], low[3]);
    sums
}

pub(super) fn prepare_factored_slice(
    ft: &FrobTables,
    pair: impl Fn(usize, usize) -> F128,
    alpha: &[F128],
    chunk: &mut [Tile],
) -> [F128; 128] {
    let mut h_part = [F128::ZERO; 128];
    let mut accumulate = |tile: &mut Tile, sums: &[F128; 128]| {
        tile.1 = ft.dual_bit_columns(&tile.1);
        h_part = super::xor_columns(h_part, tower_poly_mul(sums, &tile.1));
    };
    if alpha.len() < 24 {
        for tile in chunk {
            let sums =
                subset_sum_6b_pairs(alpha.iter().enumerate().map(|(f, &a)| (a, pair(f, tile.0))));
            accumulate(tile, &sums);
        }
        return h_part;
    }

    let slices: Vec<_> = alpha.iter().copied().map(slice_6bit).collect();
    BUCKETS.with_borrow_mut(|buckets| {
        for batch in chunk.chunks_mut(4) {
            let mut top = [ZERO; 4];
            for (f, digits) in slices.iter().enumerate() {
                let words =
                    std::array::from_fn(|i| batch.get(i).map_or(F128::ZERO, |t| pair(f, t.0)));
                for (window, &d) in buckets.iter_mut().zip(digits) {
                    add(&mut window[d as usize], words);
                }
                add(&mut top[digits[21] as usize], words);
            }
            let mut sums = [[F128::ZERO; 128]; 4];
            for (c, window) in buckets.iter_mut().enumerate() {
                for (b, values) in reduce(window).into_iter().enumerate() {
                    for j in 0..4 {
                        sums[j][6 * c + b] = values[j];
                    }
                }
            }
            for (j, tile) in batch.iter_mut().enumerate() {
                sums[j][126] = top[1][j].xor(top[3][j]);
                sums[j][127] = top[2][j].xor(top[3][j]);
                accumulate(tile, &sums[j]);
            }
        }
    });
    h_part
}

#[test]
fn batches_and_partial_batches_match_individual_subset_sums() {
    let ft = FrobTables::global();
    let value = |x: usize| F128::new((x as u64).wrapping_mul(0x9e3779b97f4a7c15), !(x as u64));
    let pair = |f, p| value(17 * f + p);
    for n in [23, 24, 127] {
        let alpha: Vec<_> = (0..n).map(value).collect();
        for width in 4..8 {
            let mut tiles: Vec<_> = (0..width)
                .map(|p| (p, std::array::from_fn(|i| value(128 * p + i))))
                .collect();
            let mut reference = tiles.clone();
            let mut expected = [F128::ZERO; 128];
            for (p, columns) in &mut reference {
                let sums =
                    subset_sum_6b_pairs(alpha.iter().enumerate().map(|(f, &a)| (a, pair(f, *p))));
                *columns = ft.dual_bit_columns(columns);
                expected = super::xor_columns(expected, tower_poly_mul(&sums, columns));
            }
            assert_eq!(
                prepare_factored_slice(ft, pair, &alpha, &mut tiles),
                expected
            );
            assert_eq!(tiles, reference);
        }
    }
}
