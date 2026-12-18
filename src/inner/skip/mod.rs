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

/// True iff `z` lies in the 64-point skip domain `S \subset phi_8(GF(2^8)) \subset F128`.
#[inline]
pub fn is_in_skip_domain_s(z: F128) -> bool {
    if z.hi() != 0 {
        return false;
    }
    let lo = z.lo();
    let mut u = 0usize;
    while u < SKIP_LANES {
        if crate::field::gf8::phi8_byte(u as u8) == lo {
            return true;
        }
        u += 1;
    }
    false
}

/// Total inverse in `GF(2^128)` mapping `0 -> 0` (matching Mathlib `Field` `0⁻¹ = 0`).
#[inline]
pub fn inv_or_zero(x: F128) -> F128 {
    match x.inv() {
        Some(v) => v,
        None => F128::ZERO,
    }
}

/// Compute the 63 linear Barycentric coset weights `\beta_{\Lambda, u}(z)` (`u = 0..63`,
/// corresponding to `\Lambda_u = \phi_8(64 \oplus (u + 1))` with `\phi_8(64)` omitted)
/// together with the 64 Lagrange lane weights `L_k^S(z)` (`k = 0..64`) for any `z \notin S`.
pub fn coset63_weights_and_lanes(z: F128) -> ([F128; SKIP_LANES - 1], [F128; SKIP_LANES]) {
    let mut pts_u7 = [F128::ZERO; SUBSPACE_U7_LEN];
    let mut u = 0usize;
    while u < SUBSPACE_U7_LEN {
        pts_u7[u] = F128::new(crate::field::gf8::phi8_byte(u as u8), 0);
        u += 1;
    }

    let mut c_s = F128::ONE;
    let mut k = 1usize;
    while k < SKIP_LANES {
        c_s = c_s.mul(pts_u7[k]);
        k += 1;
    }
    let mut z_s = F128::ONE;
    let mut k = 0usize;
    while k < SKIP_LANES {
        z_s = z_s.mul(z.xor(pts_u7[k]));
        k += 1;
    }
    let scale_s = z_s.mul(inv_or_zero(c_s));
    let mut lane_weights = [F128::ZERO; SKIP_LANES];
    let mut k = 0usize;
    while k < SKIP_LANES {
        lane_weights[k] = scale_s.mul(inv_or_zero(z.xor(pts_u7[k])));
        k += 1;
    }

    let mut coset_hit: Option<usize> = None;
    let mut pt = 0usize;
    while pt < SKIP_LANES {
        if z == pts_u7[SKIP_LANES + pt] {
            coset_hit = Some(pt);
            break;
        }
        pt += 1;
    }

    let mut beta = [F128::ZERO; SKIP_LANES - 1];
    if let Some(pt) = coset_hit {
        let mut idx = 0usize;
        while idx < SKIP_LANES - 1 {
            beta[idx] = if pt == 0 || pt == idx + 1 {
                F128::ONE
            } else {
                F128::ZERO
            };
            idx += 1;
        }
    } else {
        let mut c_u7 = F128::ONE;
        let mut u = 1usize;
        while u < SUBSPACE_U7_LEN {
            c_u7 = c_u7.mul(pts_u7[u]);
            u += 1;
        }
        let mut z_u7 = F128::ONE;
        let mut u = 0usize;
        while u < SUBSPACE_U7_LEN {
            z_u7 = z_u7.mul(z.xor(pts_u7[u]));
            u += 1;
        }
        let scale_u7 = z_u7.mul(inv_or_zero(c_u7));
        let inv_first = inv_or_zero(z.xor(pts_u7[SKIP_LANES]));
        let mut idx = 0usize;
        while idx < SKIP_LANES - 1 {
            let inv_pt = inv_or_zero(z.xor(pts_u7[SKIP_LANES + 1 + idx]));
            beta[idx] = scale_u7.mul(inv_pt.xor(inv_first));
            idx += 1;
        }
    }

    (beta, lane_weights)
}

/// Build `D_friendly * EQ(y_outer, blk)` for `blk in 0 .. (1 << y_outer.len())` at zero extra mul cost.
pub fn scaled_outer_eq_table(y_outer: &[F128]) -> Vec<F128> {
    crate::eq::eq_table_scaled(y_outer, SkipTables::global().tower.d_friendly)
}

#[cfg(test)]
mod tests;
