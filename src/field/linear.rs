//! `128×128` NEON bit-transpose, `F_2`-linear byte lookup tables,
//! trace-dual basis `tau`, and fast Galois Frobenius action `x -> x^(2^k)` over `F128`.

#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;
use std::sync::OnceLock;

use super::F128;

// Each byte contributes the sum of the basis elements selected by its bits.
// Doubling the initialized prefix adds one new bit at a time.
#[inline]
fn fill_byte<const B: usize>(basis: &[F128; B], start: usize, out: &mut [F128; 256]) {
    out[0] = F128::ZERO;
    let mut i = 0;
    while i < 8 {
        let bit = 1usize << i;
        let bi = basis[start + i];
        let mut m = 0;
        while m < bit {
            out[bit + m] = out[m].xor(bi);
            m += 1;
        }
        i += 1;
    }
}

#[inline]
fn fill<const B: usize, const N: usize>(basis: &[F128; B], tbl: &mut [[F128; 256]; N]) {
    let mut g = 0;
    while g < N {
        fill_byte(basis, 8 * g, &mut tbl[g]);
        g += 1;
    }
}

#[inline]
pub fn fill_byte_table(basis: &[F128; 128], tbl: &mut [[F128; 256]; 16]) {
    fill(basis, tbl);
}

pub fn build_byte_table(basis: &[F128; 128]) -> Box<[[F128; 256]; 16]> {
    let mut tbl = Box::new([[F128::ZERO; 256]; 16]);
    fill_byte_table(basis, &mut tbl);
    tbl
}

#[inline]
pub fn fill_u64_byte_table(basis: &[F128; 64], tbl: &mut [[F128; 256]; 8]) {
    fill(basis, tbl);
}

pub fn build_u64_byte_table(basis: &[F128; 64]) -> Box<[[F128; 256]; 8]> {
    let mut tbl = Box::new([[F128::ZERO; 256]; 8]);
    fill_u64_byte_table(basis, &mut tbl);
    tbl
}

#[inline(always)]
fn apply_limb<const N: usize>(tbl: &[[F128; 256]; N], start: usize, mask: u64) -> F128 {
    let bytes = mask.to_le_bytes();
    let mut acc = F128::ZERO;
    let mut g = 0;
    while g < 8 {
        acc = acc.xor(tbl[start + g][bytes[g] as usize]);
        g += 1;
    }
    acc
}

#[inline(always)]
pub fn apply_u64_byte_table(tbl: &[[F128; 256]; 8], mask: u64) -> F128 {
    apply_limb(tbl, 0, mask)
}

#[inline(always)]
pub fn apply_byte_table(tbl: &[[F128; 256]; 16], x: F128) -> F128 {
    apply_limb(tbl, 0, x.lo()).xor(apply_limb(tbl, 8, x.hi()))
}

/// Transpose a packed binary matrix in place. Bit j of word i becomes bit i of word j.
pub(crate) fn transpose_64x64(a: &mut [u64; 64]) {
    let mut j = 32;
    let mut m: u64 = 0x0000_0000_FFFF_FFFF;
    while j != 0 {
        let mut k = 0;
        while k < 64 {
            let t = ((a[k] >> j) ^ a[k + j]) & m;
            a[k] ^= t << j;
            a[k + j] ^= t;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Split groups of eight input words into bit planes within each byte.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub(crate) unsafe fn transpose_bits<const N: usize>(
    input: impl Fn(usize) -> uint64x2_t,
) -> [[uint64x2_t; N]; 8] {
    unsafe {
        let mut temp = [[vdupq_n_u64(0); N]; 8];
        for (g, base) in (0..8 * N).step_by(8).enumerate() {
            let mut v: [uint64x2_t; 8] = std::array::from_fn(|i| input(base + i));
            // The immediate shift is part of the NEON instruction.
            macro_rules! swap_bits {
                ($s:literal, $mask:expr) => {{
                    let mask = vdupq_n_u64($mask);
                    for pair in v.chunks_exact_mut(2 * $s) {
                        for i in 0..$s {
                            let (a, b) = (pair[i], pair[i + $s]);
                            let t = vandq_u64(veorq_u64(vshrq_n_u64::<$s>(a), b), mask);
                            pair[i] = veorq_u64(a, vshlq_n_u64::<$s>(t));
                            pair[i + $s] = veorq_u64(b, t);
                        }
                    }
                }};
            }
            swap_bits!(1, 0x5555_5555_5555_5555);
            swap_bits!(2, 0x3333_3333_3333_3333);
            swap_bits!(4, 0x0f0f_0f0f_0f0f_0f0f);
            for b in 0..8 {
                temp[b][g] = v[b];
            }
        }
        temp
    }
}

/// Transpose bytes across either eight or sixteen NEON registers. For
/// eight registers the two 64-bit halves are independent transposes.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub(crate) unsafe fn transpose_bytes<const N: usize>(mut r: [uint64x2_t; N]) -> [uint64x2_t; N] {
    assert!(N == 8 || N == 16);
    unsafe {
        macro_rules! stage {
            ($step:literal, $read:ident, $trn:ident, $write:ident) => {
                for group in r.chunks_exact_mut(2 * $step) {
                    for i in 0..$step {
                        let pair = $trn($read(group[i]), $read(group[i + $step]));
                        group[i] = $write(pair.0);
                        group[i + $step] = $write(pair.1);
                    }
                }
            };
        }
        stage!(1, vreinterpretq_u8_u64, vtrnq_u8, vreinterpretq_u64_u8);
        stage!(2, vreinterpretq_u16_u64, vtrnq_u16, vreinterpretq_u64_u16);
        stage!(4, vreinterpretq_u32_u64, vtrnq_u32, vreinterpretq_u64_u32);
        if N == 16 {
            for i in 0..8 {
                let (a, b) = (r[i], r[i + 8]);
                r[i] = vtrn1q_u64(a, b);
                r[i + 8] = vtrn2q_u64(a, b);
            }
        }
        r
    }
}

/// Transpose a binary matrix with one field element per input and output vector.
///
/// # Safety
/// The CPU must support NEON.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub unsafe fn transpose_128x128(inp: &[F128; 128], out: &mut [F128; 128]) {
    unsafe {
        let temp = transpose_bits::<16>(|i| inp[i].0);
        for (b, group) in temp.into_iter().enumerate() {
            let r = transpose_bytes(group);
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
        Self::from_dual(Self::trace_dual())
    }

    /// For f(X) = X^64 + X^4 + X^3 + X + 1, the trace dual is the
    /// coefficient vector of f(T)/(T + X), divided by f'(X) = X^2 + 1.
    /// The quadratic extension contributes (Y + X)/X and 1/X. Fold
    /// that extra denominator into the initial scale.
    fn trace_dual() -> [F128; 128] {
        let x = F128::basis(1);
        let y = F128::basis(64);
        let scale = x.mul(x.sq().xor(F128::ONE)).inv().expect("separable tower");
        let mut dual = [F128::ZERO; 128];
        let mut t = scale;
        let mut j = 64;
        while j > 0 {
            j -= 1;
            dual[j] = t.mul(y.xor(x));
            dual[64 + j] = t;
            t = t.mul(x);
            if j == 4 || j == 3 || j == 1 {
                t = t.xor(scale);
            }
        }
        dual
    }

    fn word_basis() -> [F128; 128] {
        let mut out = [F128::ZERO; 128];
        let mut j = 0;
        while j < 128 {
            out[j] = F128::basis(j);
            j += 1;
        }
        out
    }

    fn square_basis(mut image: [F128; 128]) -> [F128; 128] {
        let mut j = 0;
        while j < 128 {
            image[j] = image[j].sq();
            j += 1;
        }
        image
    }

    fn from_dual(tau: [F128; 128]) -> Self {
        let tau_byte_tbl = build_byte_table(&tau);
        let mut frob_e = Box::new([[F128::ZERO; 128]; 128]);
        let mut frob_inv_e = Box::new([[F128::ZERO; 128]; 128]);
        let mut image = Self::word_basis();
        let mut k = 0;
        while k < 128 {
            frob_e[k] = image;
            frob_inv_e[(128 - k) & 127] = image;
            image = Self::square_basis(image);
            k += 1;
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

#[test]
fn trace_dual_pairs_with_the_word_basis() {
    for (j, &dual) in GaloisTables::global().tau.iter().enumerate() {
        for i in 0..128 {
            assert_eq!(dual.mul(F128::basis(i)).trace(), u8::from(i == j));
        }
    }
}
