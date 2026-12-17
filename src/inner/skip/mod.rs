//! A packet interpolates 64 Boolean lanes on S. The weighted polynomial A·B + C
//! has degree at most 126 and vanishes on S for an honest witness. Its 64 values
//! on the disjoint coset sum to zero, so 63 suffice. Seven fixed packet
//! coordinates let the kernel accumulate 128 packets per block in the field tower.

mod kernel;

use crate::field::F128;
pub use kernel::{SkipTables, eval_abc_coset_blocks};

/// Number of gate variables folded in Round 1 (`2^6 = 64` lanes per `u64` packet).
pub const SKIP_BITS: usize = 6;
/// Number of gate lanes per `u64` packet (`|S| = |\Lambda| = 64`).
pub const SKIP_LANES: usize = 1 << SKIP_BITS;
/// Number of friendly inner packet variables per block (`2^7 = 128` packets = `8,192` gates/block).
pub const INNER_PKT_BITS: usize = 7;
/// Number of `u64` packets per Stage-1 block (`128`).
pub const BLOCK_PACKETS: usize = 1 << INNER_PKT_BITS;
/// Size of the combined evaluation subspace `U_7 = S \sqcup \Lambda` (`128` points).
pub const SUBSPACE_U7_LEN: usize = 2 * SKIP_LANES;

/// Return the 7 deterministic friendly boolean `EQ` coordinates `y_friendly[k] = g_k / (1 + g_k)`.
#[inline]
pub fn friendly_eq_coords() -> [F128; INNER_PKT_BITS] {
    crate::field::gf8::friendly_coords()
}

/// Build the full `m`-coordinate standard boolean `EQ` point `[y_friendly[0..7], y_outer[0..m-7]]`.
pub fn full_packet_point(y_outer: &[F128]) -> Vec<F128> {
    let mut out = Vec::with_capacity(INNER_PKT_BITS + y_outer.len());
    out.extend_from_slice(&friendly_eq_coords());
    out.extend_from_slice(y_outer);
    out
}

fn point(i: usize) -> F128 {
    F128::new(crate::field::gf8::phi8_byte(i as u8), 0)
}

pub fn is_in_skip_domain_s(z: F128) -> bool {
    z.hi() == 0 && (0..SKIP_LANES).any(|i| z == point(i))
}

/// Lagrange weights on the first N tower points, an additive subspace.
/// Translation by any point permutes the subspace, so every denominator
/// is the product of its nonzero points. Prefix and suffix products omit
/// one factor without dividing by z + point(i), even at a domain point.
fn lagrange<const N: usize>(z: F128) -> [F128; N] {
    let points: [F128; N] = std::array::from_fn(point);
    let denominator = points[1..].iter().copied().fold(F128::ONE, F128::mul);
    let mut prefix = denominator.inv().expect("distinct tower points");
    let mut weights = points.map(|p| {
        let w = prefix;
        prefix = prefix.mul(z.xor(p));
        w
    });
    let mut suffix = F128::ONE;
    for i in (0..N).rev() {
        weights[i] = weights[i].mul(suffix);
        suffix = suffix.mul(z.xor(points[i]));
    }
    weights
}

/// P vanishes on S. On the other half of U7, P at the omitted point
/// equals the sum of the 63 transmitted values. Add its weight to each.
pub fn coset63_weights_and_lanes(z: F128) -> ([F128; SKIP_LANES - 1], [F128; SKIP_LANES]) {
    let full = lagrange::<SUBSPACE_U7_LEN>(z);
    let beta = std::array::from_fn(|i| full[SKIP_LANES].xor(full[SKIP_LANES + 1 + i]));
    (beta, lagrange(z))
}

/// Build `D_friendly * EQ(y_outer, blk)` for `blk in 0 .. (1 << y_outer.len())` at zero extra mul cost.
pub fn scaled_outer_eq_table(y_outer: &[F128]) -> Vec<F128> {
    crate::eq::eq_table_scaled(y_outer, SkipTables::global().d_friendly)
}

#[cfg(test)]
mod tests;
