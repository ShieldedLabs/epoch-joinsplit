//! `128×128` NEON bit-transpose, `F_2`-linear byte lookup tables,
//! trace-dual basis `tau`, and fast Galois Frobenius action `x -> x^(2^k)` over `F128`.

#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;
use std::sync::OnceLock;

use super::F128;

#[inline]
pub fn fill_byte_table(basis: &[F128; 128], tbl: &mut [[F128; 256]; 16]) {
    for byte_idx in 0..16 {
        tbl[byte_idx][0] = F128::ZERO;
        let b = &basis[8 * byte_idx..8 * byte_idx + 8];
        for i in 0..8 {
            let bit = 1usize << i;
            let bi = b[i];
            for m in 0..bit {
                tbl[byte_idx][bit | m] = tbl[byte_idx][m].xor(bi);
            }
        }
    }
}

pub fn build_byte_table(basis: &[F128; 128]) -> Box<[[F128; 256]; 16]> {
    let mut tbl = Box::new([[F128::ZERO; 256]; 16]);
    fill_byte_table(basis, &mut tbl);
    tbl
}

#[inline]
pub fn fill_u64_byte_table(basis: &[F128; 64], tbl: &mut [[F128; 256]; 8]) {
    for byte_idx in 0..8 {
        tbl[byte_idx][0] = F128::ZERO;
        let b = &basis[8 * byte_idx..8 * byte_idx + 8];
        for i in 0..8 {
            let bit = 1usize << i;
            let bi = b[i];
            for m in 0..bit {
                tbl[byte_idx][bit | m] = tbl[byte_idx][m].xor(bi);
            }
        }
    }
}

pub fn build_u64_byte_table(basis: &[F128; 64]) -> Box<[[F128; 256]; 8]> {
    let mut tbl = Box::new([[F128::ZERO; 256]; 8]);
    fill_u64_byte_table(basis, &mut tbl);
    tbl
}

#[inline(always)]
pub fn apply_u64_byte_table(tbl: &[[F128; 256]; 8], mask: u64) -> F128 {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        let bytes = mask.to_le_bytes();
        let load = |g: usize| tbl[g][bytes[g] as usize].0;
        let a0 = veor3q_u64(load(0), load(1), load(2));
        let a1 = veor3q_u64(load(3), load(4), load(5));
        F128(veor3q_u64(a0, a1, veorq_u64(load(6), load(7))))
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut acc = F128::ZERO;
        let bytes = mask.to_le_bytes();
        for g in 0..8 {
            acc = acc.xor(tbl[g][bytes[g] as usize]);
        }
        acc
    }
}

#[inline(always)]
pub fn apply_byte_table(tbl: &[[F128; 256]; 16], x: F128) -> F128 {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        let bytes: [u8; 16] = std::mem::transmute(x.0);
        let load = |g: usize| tbl[g][bytes[g] as usize].0;
        let a0 = veor3q_u64(load(0), load(1), load(2));
        let a1 = veor3q_u64(load(3), load(4), load(5));
        let a2 = veor3q_u64(load(6), load(7), load(8));
        let a3 = veor3q_u64(load(9), load(10), load(11));
        let a4 = veor3q_u64(load(12), load(13), load(14));
        let b0 = veor3q_u64(a0, a1, a2);
        F128(veor3q_u64(b0, a3, veorq_u64(a4, load(15))))
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut acc = F128::ZERO;
        let lo = x.lo.to_le_bytes();
        let hi = x.hi.to_le_bytes();
        for g in 0..8 {
            acc = acc.xor(tbl[g][lo[g] as usize]);
            acc = acc.xor(tbl[8 + g][hi[g] as usize]);
        }
        acc
    }
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub unsafe fn transpose_128x128(inp: &[F128; 128], out: &mut [F128; 128]) {
    unsafe {
        let mut temp = [[vdupq_n_u64(0); 16]; 8];
        macro_rules! swap_bits {
            ($a:expr, $b:expr, $s:literal, $mask:expr) => {{
                let m = vdupq_n_u64($mask);
                let t = vandq_u64(veorq_u64(vshrq_n_u64::<$s>($a), $b), m);
                ($a, $b) = (veorq_u64($a, vshlq_n_u64::<$s>(t)), veorq_u64($b, t));
            }};
        }
        for g in 0..16 {
            let mut v: [uint64x2_t; 8] = std::array::from_fn(|r| inp[8 * g + r].0);
            for start in (0..8).step_by(2) {
                swap_bits!(v[start], v[start + 1], 1, 0x5555_5555_5555_5555);
            }
            for start in (0..8).step_by(4) {
                for j in 0..2 {
                    swap_bits!(v[start + j], v[start + j + 2], 2, 0x3333_3333_3333_3333);
                }
            }
            for j in 0..4 {
                swap_bits!(v[j], v[j + 4], 4, 0x0f0f_0f0f_0f0f_0f0f);
            }
            for b in 0..8 {
                temp[b][g] = v[b];
            }
        }
        macro_rules! trn_stage {
            ($r:ident, $s:literal, $ty:ty, $trn1:ident, $trn2:ident) => {
                for base in (0..16).step_by(2 * $s) {
                    for j in 0..$s {
                        let x: $ty = std::mem::transmute($r[base + j]);
                        let y: $ty = std::mem::transmute($r[base + j + $s]);
                        $r[base + j] = std::mem::transmute($trn1(x, y));
                        $r[base + j + $s] = std::mem::transmute($trn2(x, y));
                    }
                }
            };
        }
        for (b, mut r) in temp.into_iter().enumerate() {
            trn_stage!(r, 1, uint8x16_t, vtrn1q_u8, vtrn2q_u8);
            trn_stage!(r, 2, uint16x8_t, vtrn1q_u16, vtrn2q_u16);
            trn_stage!(r, 4, uint32x4_t, vtrn1q_u32, vtrn2q_u32);
            trn_stage!(r, 8, uint64x2_t, vtrn1q_u64, vtrn2q_u64);
            for byte_idx in 0..16 {
                out[8 * byte_idx + b] = F128(r[byte_idx]);
            }
        }
    }
}

/// Trace-dual basis `tau` (`Tr(tau[j] * e[l]) == delta_{j,l}`) and Galois automorphism tables
/// `frob_e[k][b] = e_b^(2^k)` over `GF(2^128) / GF(2)`.
pub struct GaloisTables {
    pub tau: [F128; 128],
    pub tau_byte_tbl: Box<[[F128; 256]; 16]>,
    pub frob_e: Box<[[F128; 128]; 128]>,
    pub frob_inv_e: Box<[[F128; 128]; 128]>,
}

impl GaloisTables {
    pub fn global() -> &'static Self {
        static TABLES: OnceLock<GaloisTables> = OnceLock::new();
        TABLES.get_or_init(Self::build)
    }

    fn build() -> Self {
        let mut lhs = [0u128; 128];
        let mut rhs = [0u128; 128];
        for m in 0..128 {
            let em = F128::basis(m);
            let mut row = 0u128;
            for l in 0..128 {
                if em.mul(F128::basis(l)).trace() != 0 {
                    row |= 1u128 << l;
                }
            }
            lhs[m] = row;
            rhs[m] = 1u128 << m;
        }
        for col in 0..128 {
            let piv = (col..128)
                .find(|&r| ((lhs[r] >> col) & 1) != 0)
                .expect("invertible trace");
            lhs.swap(col, piv);
            rhs.swap(col, piv);
            for r in 0..128 {
                if r != col && ((lhs[r] >> col) & 1) != 0 {
                    lhs[r] ^= lhs[col];
                    rhs[r] ^= rhs[col];
                }
            }
        }
        let tau: [F128; 128] = std::array::from_fn(|j| {
            let bits = rhs[j];
            F128::new(bits as u64, (bits >> 64) as u64)
        });
        let tau_byte_tbl = build_byte_table(&tau);
        let mut frob_e = Box::new([[F128::ZERO; 128]; 128]);
        let mut frob_inv_e = Box::new([[F128::ZERO; 128]; 128]);
        frob_e[0] = std::array::from_fn(F128::basis);
        for k in 1..128 {
            frob_e[k] = frob_e[k - 1].map(F128::sq);
        }
        for k in 0..128 {
            frob_inv_e[k] = frob_e[(128 - k) & 127];
        }
        Self {
            tau,
            tau_byte_tbl,
            frob_e,
            frob_inv_e,
        }
    }

    /// Map `d[0..128]` to `H_local[b] = \sum_j tau[j] * [d[j]]_b` for `b = 0..128`.
    #[inline]
    pub fn dual_bit_columns(&self, d: &[F128; 128]) -> [F128; 128] {
        Self::weighted_bit_columns(d, &self.tau_byte_tbl)
    }

    pub(crate) fn weighted_bit_columns(
        d: &[F128; 128],
        weights: &[[F128; 256]; 16],
    ) -> [F128; 128] {
        let mut cols = [F128::ZERO; 128];
        #[cfg(target_arch = "aarch64")]
        unsafe {
            transpose_128x128(d, &mut cols);
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            for j in 0..128 {
                for b in 0..128 {
                    if d[j].bit(b) != 0 {
                        if j < 64 {
                            cols[b].lo |= 1u64 << j;
                        } else {
                            cols[b].hi |= 1u64 << (j - 64);
                        }
                    }
                }
            }
        }
        std::array::from_fn(|b| apply_byte_table(weights, cols[b]))
    }

    /// Fast Galois power `x^(2^k)` via `frob_e[k]` basis lookup.
    #[inline]
    pub fn frob(&self, x: F128, k: usize) -> F128 {
        let row = &self.frob_e[k & 127];
        let mut acc = F128::ZERO;
        let mut lo = x.lo();
        while lo != 0 {
            let b = lo.trailing_zeros() as usize;
            acc = acc.xor(row[b]);
            lo &= lo - 1;
        }
        let mut hi = x.hi();
        while hi != 0 {
            let b = hi.trailing_zeros() as usize;
            acc = acc.xor(row[64 + b]);
            hi &= hi - 1;
        }
        acc
    }

    #[inline]
    pub fn frob_inv(&self, x: F128, k: usize) -> F128 {
        self.frob(x, (128 - (k & 127)) & 127)
    }
}
