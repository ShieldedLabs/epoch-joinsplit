//! Packed constraints for one BLAKE3 compression frame.
//! The witness writer uses the same pairing of the two 32-bit operations.

use crate::compression::{IV, MSG_SCHEDULE};

pub(in crate::r1cs) const MIX_PAIRS: [(
    (usize, usize, usize, usize),
    (usize, usize, usize, usize),
); 4] = [
    ((0, 4, 8, 12), (1, 5, 9, 13)),
    ((2, 6, 10, 14), (3, 7, 11, 15)),
    ((0, 5, 10, 15), (1, 6, 11, 12)),
    ((2, 7, 8, 13), (3, 4, 9, 14)),
];

#[inline(always)]
fn eval_add_pair_pkt(
    x0: u32,
    y0: u32,
    s0: u32,
    x1: u32,
    y1: u32,
    s1: u32,
    u: u32,
) -> (u64, u64, u64) {
    let xys0 = x0 ^ y0 ^ s0;
    let a0 = u | (((x0 ^ y0) & 0x7FFF_FFFF) << 1);
    let b0 = (xys0 & 1) | (((y0 ^ s0) & 0x7FFF_FFFF) << 1);
    let c0 = ((x0 & 0x7FFF_FFFF) ^ (xys0 >> 1)) << 1;

    let xys1 = x1 ^ y1 ^ s1;
    let a1 = u | (((x1 ^ y1) & 0x7FFF_FFFF) << 1);
    let b1 = (xys1 & 1) | (((y1 ^ s1) & 0x7FFF_FFFF) << 1);
    let c1 = ((x1 & 0x7FFF_FFFF) ^ (xys1 >> 1)) << 1;

    (
        (a0 as u64) | ((a1 as u64) << 32),
        (b0 as u64) | ((b1 as u64) << 32),
        (c0 as u64) | ((c1 as u64) << 32),
    )
}

/// Exact word-parallel `Az, Bz, Cz` packet evaluator for `blake3Compress` (`172` active packets),
/// bit-for-bit identical to generic `CSR` evaluation for **all** `w: &[u64; 186]` and `unit ∈ {0, 1}`.
#[inline]
pub fn eval_blake3_abc_inv(
    w: &[u64],
    unit: u64,
    a_out: &mut [u64],
    b_out: &mut [u64],
    c_out: &mut [u64],
) {
    let u32_bit = (unit & 1) as u32;
    let iv_mask = if u32_bit != 0 { 0xFFFF_FFFF } else { 0 };

    let mut inp32 = [0u32; 28];
    for j in 0..14 {
        let word = w[j];
        inp32[2 * j] = word as u32;
        inp32[2 * j + 1] = (word >> 32) as u32;
    }

    let mut state = [
        inp32[0],
        inp32[1],
        inp32[2],
        inp32[3],
        inp32[4],
        inp32[5],
        inp32[6],
        inp32[7],
        IV[0] & iv_mask,
        IV[1] & iv_mask,
        IV[2] & iv_mask,
        IV[3] & iv_mask,
        inp32[24],
        inp32[25],
        inp32[26],
        inp32[27],
    ];
    let msg = &inp32[8..24];
    let mut pkt = 0usize;

    for msg_idx in &MSG_SCHEDULE {
        for (pair_idx, &(g0, g1)) in MIX_PAIRS.iter().enumerate() {
            let (a0, b0, c0, d0) = g0;
            let (a1, b1, c1, d1) = g1;
            for (parity, dr, br) in [(0usize, 16u32, 12u32), (1usize, 8u32, 7u32)] {
                let m0 = msg[msg_idx[4 * pair_idx + parity]];
                let m1 = msg[msg_idx[4 * pair_idx + 2 + parity]];

                let raw_p = w[14 + pkt];
                let p0 = raw_p as u32;
                let p1 = (raw_p >> 32) as u32;
                let (pa, pb, pc) =
                    eval_add_pair_pkt(state[a0], state[b0], p0, state[a1], state[b1], p1, u32_bit);
                a_out[pkt] = pa;
                b_out[pkt] = pb;
                c_out[pkt] = pc;

                let raw_na = w[14 + pkt + 1];
                let dx0 = raw_na as u32;
                let dx1 = (raw_na >> 32) as u32;
                let na0 = dx0 ^ state[d0];
                let na1 = dx1 ^ state[d1];
                let (na_a, na_b, na_c) = eval_add_pair_pkt(p0, m0, na0, p1, m1, na1, u32_bit);
                a_out[pkt + 1] = na_a;
                b_out[pkt + 1] = na_b;
                c_out[pkt + 1] = na_c;
                let nd0 = dx0.rotate_right(dr);
                let nd1 = dx1.rotate_right(dr);

                let raw_nc = w[14 + pkt + 2];
                let bx0 = raw_nc as u32;
                let bx1 = (raw_nc >> 32) as u32;
                let nc0 = bx0 ^ state[b0];
                let nc1 = bx1 ^ state[b1];
                let (nc_a, nc_b, nc_c) =
                    eval_add_pair_pkt(state[c0], nd0, nc0, state[c1], nd1, nc1, u32_bit);
                a_out[pkt + 2] = nc_a;
                b_out[pkt + 2] = nc_b;
                c_out[pkt + 2] = nc_c;
                let nb0 = bx0.rotate_right(br);
                let nb1 = bx1.rotate_right(br);

                pkt += 3;
                state[a0] = na0;
                state[b0] = nb0;
                state[c0] = nc0;
                state[d0] = nd0;
                state[a1] = na1;
                state[b1] = nb1;
                state[c1] = nc1;
                state[d1] = nd1;
            }
        }
    }

    let unit_mask64 = if u32_bit != 0 { u64::MAX } else { 0 };
    for j in 0..4 {
        let exp_lo = state[2 * j] ^ state[2 * j + 8];
        let exp_hi = state[2 * j + 1] ^ state[2 * j + 9];
        let exp64 = (exp_lo as u64) | ((exp_hi as u64) << 32);
        a_out[168 + j] = unit_mask64;
        b_out[168 + j] = w[182 + j] ^ exp64;
        c_out[168 + j] = 0;
    }
}
