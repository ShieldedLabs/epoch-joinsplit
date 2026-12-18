//! Core `Monbijou` binary tower arithmetic over `GF(2^64) = F_2[X]/(X^64 + X^4 + X^3 + X + 1)`
//! and `GF(2^128) = GF(2^64)[Y]/(Y^2 + X*Y + 1)`.
//!
//! The portable and AArch64 implementations share one extraction boundary.
//!
//! - [`F128`]: Packed 128-bit extension field element (`uint64x2_t` on `aarch64`).
//! - [`PrecompR`]: Fixed-challenge sumcheck folder (`4 PMULL`s per fold, zero `mul_x_128` shifts).
//! - [`UnredAcc`]: Deferred Karatsuba inner-product accumulator (`3 PMULL`s per MAC).
//! - [`PrecompGf64`], [`UnredGf64`], [`Gf64Reducer`]: Subfield `GF(2^64) × F128` unreduced
//!   multiply & fused reduction (`2 PMULL`s per product; `14 PMULL`s per 4 `F128`s across 2 butterfly layers).

#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;

pub const MONBIJOU_POLY: u64 = 0x1B;
#[cfg(target_arch = "aarch64")]
const MONBIJOU_POLY_HI: u128 = 0x1B << 64;

// Byte i is ((i ⊗ 0x1b) >> 4) ⊗ 0x1b for carryless product ⊗.
// The verifier proof checks all 16 entries against polynomial reduction.
#[cfg(target_arch = "aarch64")]
const DIRECT_SPILL_TBL: u128 = 0xc3d8_eef5_9982_b4af_6c77_415a_362d_1b00;

#[inline(always)]
fn clmul64_portable(a: u64, b: u64) -> u128 {
    let mut r = 0u128;
    let mut i = 0usize;
    while i < 64 {
        if ((b >> i) & 1) != 0 {
            r ^= (a as u128) << i;
        }
        i += 1;
    }
    r
}

#[inline(always)]
pub fn clmul64(a: u64, b: u64) -> u128 {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        vmull_p64(a, b)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        clmul64_portable(a, b)
    }
}

#[inline(always)]
pub fn reduce_monbijou_u128(u: u128) -> u64 {
    let lo = u as u64;
    let hi = (u >> 64) as u64;
    let r1 = clmul64(hi, MONBIJOU_POLY);
    let r2 = clmul64((r1 >> 64) as u64, MONBIJOU_POLY) as u64;
    lo ^ (r1 as u64) ^ r2
}

/// Multiply by the polynomial generator, folding bit 63 modulo X^64 + 0x1b.
#[inline(always)]
fn mul_x(a: u64) -> u64 {
    (a << 1) ^ (if (a >> 63) != 0 { MONBIJOU_POLY } else { 0 })
}

#[inline(always)]
pub fn gf64_mul(a: u64, b: u64) -> u64 {
    reduce_monbijou_u128(clmul64(a, b))
}

#[inline]
pub fn gf64_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = gf64_mul(acc, base);
        }
        base = gf64_mul(base, base);
        exp >>= 1;
    }
    acc
}

#[inline]
pub fn gf64_inv(a: u64) -> Option<u64> {
    if a == 0 {
        return None;
    }
    #[inline(always)]
    fn sq_n(mut x: u64, n: usize) -> u64 {
        let mut i = 0;
        while i < n {
            x = gf64_mul(x, x);
            i += 1;
        }
        x
    }
    let x1 = a;
    let x2 = gf64_mul(sq_n(x1, 1), x1);
    let x3 = gf64_mul(sq_n(x2, 1), x1);
    let x6 = gf64_mul(sq_n(x3, 3), x3);
    let x7 = gf64_mul(sq_n(x6, 1), x1);
    let x14 = gf64_mul(sq_n(x7, 7), x7);
    let x15 = gf64_mul(sq_n(x14, 1), x1);
    let x30 = gf64_mul(sq_n(x15, 15), x15);
    let x31 = gf64_mul(sq_n(x30, 1), x1);
    let x62 = gf64_mul(sq_n(x31, 31), x31);
    let x63 = gf64_mul(sq_n(x62, 1), x1);
    Some(sq_n(x63, 1))
}

#[cfg(target_arch = "aarch64")]
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct F128(pub uint64x2_t);

#[cfg(not(target_arch = "aarch64"))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C, align(16))]
pub struct F128 {
    pub lo: u64,
    pub hi: u64,
}

#[cfg(target_arch = "aarch64")]
impl Default for F128 {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

#[cfg(target_arch = "aarch64")]
impl PartialEq for F128 {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        unsafe {
            let diff = self.xor(*other);
            vmaxvq_u32(vreinterpretq_u32_p64(diff.to_neon())) == 0
        }
    }
}

#[cfg(target_arch = "aarch64")]
impl Eq for F128 {}

#[cfg(target_arch = "aarch64")]
impl std::fmt::Debug for F128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("F128")
            .field("lo", &self.lo())
            .field("hi", &self.hi())
            .finish()
    }
}

impl F128 {
    #[cfg(target_arch = "aarch64")]
    pub const ZERO: Self = unsafe { std::mem::transmute([0u64, 0u64]) };
    #[cfg(target_arch = "aarch64")]
    pub const ONE: Self = unsafe { std::mem::transmute([1u64, 0u64]) };

    #[cfg(not(target_arch = "aarch64"))]
    pub const ZERO: Self = Self { lo: 0, hi: 0 };
    #[cfg(not(target_arch = "aarch64"))]
    pub const ONE: Self = Self { lo: 1, hi: 0 };

    #[inline(always)]
    pub const fn new(lo: u64, hi: u64) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            std::mem::transmute([lo, hi])
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self { lo, hi }
        }
    }

    /// The packed binary witness stores each field element as consecutive low/high words.
    pub(crate) fn words(values: &[Self]) -> &[u64] {
        // Both representations above are two consecutive u64 lanes, without padding.
        unsafe { std::slice::from_raw_parts(values.as_ptr().cast(), values.len() * 2) }
    }

    pub(crate) fn words_mut(values: &mut [Self]) -> &mut [u64] {
        // Every lane bit pattern is valid, and the reborrow is exclusive.
        unsafe { std::slice::from_raw_parts_mut(values.as_mut_ptr().cast(), values.len() * 2) }
    }

    #[inline(always)]
    pub fn lo(self) -> u64 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            vgetq_lane_p64::<0>(self.to_neon())
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            self.lo
        }
    }

    #[inline(always)]
    pub fn hi(self) -> u64 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            vgetq_lane_p64::<1>(self.to_neon())
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            self.hi
        }
    }

    #[inline(always)]
    pub fn xor(self, rhs: Self) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            Self::from_neon(vaddq_p64(self.to_neon(), rhs.to_neon()))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self {
                lo: self.lo ^ rhs.lo,
                hi: self.hi ^ rhs.hi,
            }
        }
    }

    #[inline(always)]
    pub fn bit(self, j: usize) -> u8 {
        if j < 64 {
            ((self.lo() >> j) & 1) as u8
        } else {
            ((self.hi() >> (j - 64)) & 1) as u8
        }
    }

    #[inline(always)]
    pub fn basis(j: usize) -> Self {
        if j < 64 {
            Self::new(1u64 << j, 0)
        } else {
            Self::new(0, 1u64 << (j - 64))
        }
    }

    /// Interpret the two limbs as polynomial lanes.
    ///
    /// # Safety
    /// The CPU must support NEON.
    #[cfg(target_arch = "aarch64")]
    #[inline(always)]
    pub unsafe fn to_neon(self) -> poly64x2_t {
        unsafe { vreinterpretq_p64_u64(self.0) }
    }

    /// Interpret two polynomial lanes as field limbs.
    ///
    /// # Safety
    /// The CPU must support NEON.
    #[cfg(target_arch = "aarch64")]
    #[inline(always)]
    pub unsafe fn from_neon(v: poly64x2_t) -> Self {
        unsafe { Self(vreinterpretq_u64_p64(v)) }
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let tbl = vreinterpretq_u8_p128(DIRECT_SPILL_TBL);
            let x = self.to_neon();
            let y = rhs.to_neon();
            let y_swapped = vextq_p64::<1>(y, y);
            let p00 =
                vreinterpretq_p64_p128(vmull_p64(vgetq_lane_p64::<0>(x), vgetq_lane_p64::<0>(y)));
            let p11 = vreinterpretq_p64_p128(vmull_high_p64(x, y));
            let p01 = vreinterpretq_p64_p128(vmull_p64(
                vgetq_lane_p64::<0>(x),
                vgetq_lane_p64::<0>(y_swapped),
            ));
            let p10 = vreinterpretq_p64_p128(vmull_high_p64(x, y_swapped));
            let term0 = vaddq_p64(p00, p11);
            let p11_u = vreinterpretq_u64_p64(p11);
            let carry = vextq_u64::<1>(vdupq_n_u64(0), vshrq_n_u64::<63>(p11_u));
            let mul_x_p11 = vreinterpretq_p64_u64(veorq_u64(vshlq_n_u64::<1>(p11_u), carry));
            let term1 = vreinterpretq_p64_u64(veor3q_u64(
                vreinterpretq_u64_p64(p01),
                vreinterpretq_u64_p64(p10),
                vreinterpretq_u64_p64(mul_x_p11),
            ));
            Self::from_neon(fast_monbijou_reduce_neon([term0, term1], tbl))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let mut acc = UnredAcc::default();
            acc.mac(self, rhs);
            acc.reduce()
        }
    }

    /// Canonical subfield embedding `GF(2^64) -> GF(2^128)`:
    /// The low limb holds the subfield element and the high limb is zero.
    #[inline(always)]
    pub fn from_gf64(t: u64) -> Self {
        Self::new(t, 0)
    }

    /// Multiply `self` in `GF(2^128)` by a `GF(2^64)` subfield element `t` (`2` data `PMULL`s + `ParTBL` reduce).
    #[inline(always)]
    pub fn mul_gf64(self, t: u64) -> Self {
        let red = Gf64Reducer::new();
        let pt = PrecompGf64::new(t);
        red.reduce(pt.mul_unred(self))
    }

    #[inline(always)]
    pub fn sq(self) -> Self {
        self.mul(self)
    }

    /// Multiplicative inverse in `GF(2^128)`.
    #[inline]
    pub fn inv(self) -> Option<Self> {
        let a0 = self.lo();
        let a1 = self.hi();
        if (a0 | a1) == 0 {
            return None;
        }
        let xa1 = mul_x(a1);
        let conj_lo = a0 ^ xa1;
        let norm = gf64_mul(a0, conj_lo) ^ gf64_mul(a1, a1);
        let Some(d) = gf64_inv(norm) else {
            return None;
        };
        Some(Self::new(gf64_mul(conj_lo, d), gf64_mul(a1, d)))
    }

    pub fn frob(mut self, k: usize) -> Self {
        // Keep the portable reference visible to the AArch64 translation.
        let _ = clmul64_portable;
        for _ in 0..(k & 127) {
            self = self.sq();
        }
        self
    }

    pub fn trace(self) -> u8 {
        let mut s = Self::ZERO;
        let mut cur = self;
        for _ in 0..128 {
            s = s.xor(cur);
            cur = cur.sq();
        }
        debug_assert!(s.hi() == 0 && s.lo() <= 1);
        s.lo() as u8
    }
}

// Return the low coefficients and the two reduction folds separately.
// The encoder can XOR a base into the first sum while the PMULLs finish.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn monbijou_terms(
    [p0, p1]: [poly64x2_t; 2],
    tbl: uint8x16_t,
) -> (uint64x2_t, uint64x2_t, uint64x2_t) {
    unsafe {
        let poly_hi = vreinterpretq_p64_p128(MONBIJOU_POLY_HI);
        let f0 = vreinterpretq_u64_p128(vmull_high_p64(p0, poly_hi));
        let f1 = vreinterpretq_u64_p128(vmull_high_p64(p1, poly_hi));
        let u0 = vreinterpretq_u64_p64(p0);
        let u1 = vreinterpretq_u64_p64(p1);
        let lo = vzip1q_u64(u0, u1);
        let hi = vzip2q_u64(u0, u1);
        let top_nib = vreinterpretq_u8_u64(vshrq_n_u64::<60>(hi));
        let fold2 = vreinterpretq_u64_u8(vqtbl1q_u8(tbl, top_nib));
        let flo = vzip1q_u64(f0, f1);
        (lo, flo, fold2)
    }
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn fast_monbijou_reduce_neon(pair: [poly64x2_t; 2], tbl: uint8x16_t) -> poly64x2_t {
    unsafe {
        let (lo, flo, fold2) = monbijou_terms(pair, tbl);
        vreinterpretq_p64_u64(veor3q_u64(lo, flo, fold2))
    }
}

// The encoder multiplies by subfield scalars and defers reduction across layers.

/// Hoisted `GF(2^64)` scalar multiplier for `F128` elements (`2 PMULL`s, `0` shuffles in `Monbijou`).
#[derive(Clone, Copy)]
pub struct PrecompGf64 {
    #[cfg(target_arch = "aarch64")]
    tv: poly64x2_t,
    #[cfg(not(target_arch = "aarch64"))]
    t: u64,
}

/// Unreduced `[lo_128, hi_128]` `GF(2^64) × F128` product supporting linear accumulation
/// before modular reduction (e.g. `3` reductions for `4` products = `14 PMULL`s in a radix-four butterfly).
#[derive(Clone, Copy)]
pub struct UnredGf64 {
    #[cfg(target_arch = "aarch64")]
    pair: [poly64x2_t; 2],
    #[cfg(not(target_arch = "aarch64"))]
    lo: u128,
    #[cfg(not(target_arch = "aarch64"))]
    hi: u128,
}

/// Spill table shared across a butterfly or subfield loop.
#[derive(Clone, Copy)]
pub struct Gf64Reducer {
    #[cfg(target_arch = "aarch64")]
    spill_tbl: uint8x16_t,
}

impl PrecompGf64 {
    #[inline(always)]
    pub fn new(t: u64) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            Self {
                tv: vreinterpretq_p64_u64(vdupq_n_u64(t)),
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self { t }
        }
    }

    #[inline(always)]
    pub fn mul_unred(self, x: F128) -> UnredGf64 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let x = x.to_neon();
            let p0 = vreinterpretq_p64_p128(vmull_p64(
                vgetq_lane_p64::<0>(x),
                vgetq_lane_p64::<0>(self.tv),
            ));
            let p1 = vreinterpretq_p64_p128(vmull_high_p64(x, self.tv));
            UnredGf64 { pair: [p0, p1] }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            UnredGf64 {
                lo: clmul64(x.lo, self.t),
                hi: clmul64(x.hi, self.t),
            }
        }
    }
}

impl UnredGf64 {
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            Self {
                pair: [
                    vaddq_p64(self.pair[0], rhs.pair[0]),
                    vaddq_p64(self.pair[1], rhs.pair[1]),
                ],
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self {
                lo: self.lo ^ rhs.lo,
                hi: self.hi ^ rhs.hi,
            }
        }
    }
}

impl Default for Gf64Reducer {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}

impl Gf64Reducer {
    #[inline(always)]
    pub fn new() -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            Self {
                spill_tbl: vreinterpretq_u8_p128(DIRECT_SPILL_TBL),
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self {}
        }
    }

    #[inline(always)]
    pub fn reduce(self, prod: UnredGf64) -> F128 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            F128::from_neon(fast_monbijou_reduce_neon(prod.pair, self.spill_tbl))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            F128 {
                lo: reduce_monbijou_u128(prod.lo),
                hi: reduce_monbijou_u128(prod.hi),
            }
        }
    }

    /// Compute `base ^ self.reduce(prod)`, scheduling `EOR3` in parallel with reduction folds
    /// so XORing `base` adds zero latency to the critical path.
    #[inline(always)]
    pub fn xor_reduce(self, base: F128, prod: UnredGf64) -> F128 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let (lo, flo, fold2) = monbijou_terms(prod.pair, self.spill_tbl);
            let pre = veor3q_u64(vreinterpretq_u64_p64(base.to_neon()), lo, fold2);
            F128::from_neon(vreinterpretq_p64_u64(veorq_u64(pre, flo)))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            base.xor(self.reduce(prod))
        }
    }
}

// Sumcheck folds reuse one challenge across each pair of input slices.

/// Precomputed fixed-challenge multiplier `PrecompR` (`4` `PMULL`s + `fast_monbijou_reduce_neon`,
/// deleting `mul_x_128` completely for sumcheck array folding `a ^ r * (a ^ b)`).
#[derive(Clone, Copy)]
pub struct PrecompR {
    #[cfg(target_arch = "aarch64")]
    r_diag: poly64x2_t,
    #[cfg(target_arch = "aarch64")]
    r_off: poly64x2_t,
    #[cfg(target_arch = "aarch64")]
    spill_tbl: uint8x16_t,
    #[cfg(not(target_arch = "aarch64"))]
    r: F128,
}

impl PrecompR {
    #[inline]
    pub fn new(r: F128) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let r_lo = r.lo();
            let r_hi = r.hi();
            let xr1 = mul_x(r_hi);
            let r0_xr1 = r_lo ^ xr1;
            Self {
                r_diag: vreinterpretq_p64_u64(vcombine_u64(vcreate_u64(r_lo), vcreate_u64(r0_xr1))),
                r_off: vreinterpretq_p64_u64(vdupq_n_u64(r_hi)),
                spill_tbl: vreinterpretq_u8_p128(DIRECT_SPILL_TBL),
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self { r }
        }
    }

    #[inline(always)]
    pub fn mul(&self, x: F128) -> F128 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let xv = x.to_neon();
            let xs = vextq_p64::<1>(xv, xv);
            let d0 = vreinterpretq_p64_p128(vmull_p64(
                vgetq_lane_p64::<0>(xv),
                vgetq_lane_p64::<0>(self.r_diag),
            ));
            let d1 = vreinterpretq_p64_p128(vmull_high_p64(xv, self.r_diag));
            let o0 = vreinterpretq_p64_p128(vmull_p64(
                vgetq_lane_p64::<0>(xs),
                vgetq_lane_p64::<0>(self.r_off),
            ));
            let o1 = vreinterpretq_p64_p128(vmull_high_p64(xs, self.r_off));
            F128::from_neon(fast_monbijou_reduce_neon(
                [vaddq_p64(d0, o0), vaddq_p64(d1, o1)],
                self.spill_tbl,
            ))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            self.r.mul(x)
        }
    }

    /// Characteristic-2 multilinear fold `(1 + r) * v0 + r * v1 = v0 ^ r * (v0 ^ v1)`.
    #[inline(always)]
    pub fn fold(&self, v0: F128, v1: F128) -> F128 {
        v0.xor(self.mul(v0.xor(v1)))
    }
}

#[derive(Clone, Copy)]
pub struct UnredAcc {
    #[cfg(target_arch = "aarch64")]
    pub v: [poly64x2_t; 3],
    #[cfg(not(target_arch = "aarch64"))]
    pub p00: u128,
    #[cfg(not(target_arch = "aarch64"))]
    pub p11: u128,
    #[cfg(not(target_arch = "aarch64"))]
    pub pmid: u128,
}

impl Default for UnredAcc {
    #[inline(always)]
    fn default() -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let zero = vreinterpretq_p64_p128(0);
            Self {
                v: [zero, zero, zero],
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self {
                p00: 0,
                p11: 0,
                pmid: 0,
            }
        }
    }
}

impl UnredAcc {
    #[inline(always)]
    pub fn mac(&mut self, a: F128, b: F128) {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let av = a.to_neon();
            let bv = b.to_neon();
            let af = vaddq_p64(av, vextq_p64::<1>(av, av));
            let bf = vaddq_p64(bv, vextq_p64::<1>(bv, bv));
            self.v[0] = vaddq_p64(
                self.v[0],
                vreinterpretq_p64_p128(vmull_p64(vgetq_lane_p64::<0>(av), vgetq_lane_p64::<0>(bv))),
            );
            self.v[1] = vaddq_p64(
                self.v[1],
                vreinterpretq_p64_p128(vmull_p64(vgetq_lane_p64::<0>(af), vgetq_lane_p64::<0>(bf))),
            );
            self.v[2] = vaddq_p64(self.v[2], vreinterpretq_p64_p128(vmull_high_p64(av, bv)));
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            self.p00 ^= clmul64(a.lo, b.lo);
            self.p11 ^= clmul64(a.hi, b.hi);
            self.pmid ^= clmul64(a.lo ^ a.hi, b.lo ^ b.hi);
        }
    }

    /// Accumulate w * x with precomputed `w_fold = w_lo ^ w_hi`.
    #[inline(always)]
    pub fn mac_fixed(&mut self, w_lo: u64, w_hi: u64, w_fold: u64, x_lo: u64, x_hi: u64) {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            self.v[0] = vaddq_p64(self.v[0], vreinterpretq_p64_p128(vmull_p64(w_lo, x_lo)));
            self.v[1] = vaddq_p64(
                self.v[1],
                vreinterpretq_p64_p128(vmull_p64(w_fold, x_lo ^ x_hi)),
            );
            self.v[2] = vaddq_p64(self.v[2], vreinterpretq_p64_p128(vmull_p64(w_hi, x_hi)));
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            self.p00 ^= clmul64(w_lo, x_lo);
            self.pmid ^= clmul64(w_fold, x_lo ^ x_hi);
            self.p11 ^= clmul64(w_hi, x_hi);
        }
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            Self {
                v: [
                    vaddq_p64(self.v[0], rhs.v[0]),
                    vaddq_p64(self.v[1], rhs.v[1]),
                    vaddq_p64(self.v[2], rhs.v[2]),
                ],
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self {
                p00: self.p00 ^ rhs.p00,
                p11: self.p11 ^ rhs.p11,
                pmid: self.pmid ^ rhs.pmid,
            }
        }
    }

    #[inline(always)]
    pub fn reduce(self) -> F128 {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            let tbl = vreinterpretq_u8_p128(DIRECT_SPILL_TBL);
            let [t0, t1, t2] = self.v;
            let t2u = vreinterpretq_u64_p64(t2);
            let carry = vextq_u64::<1>(vdupq_n_u64(0), vshrq_n_u64::<63>(t2u));
            let xt2 = vreinterpretq_p64_u64(veorq_u64(vshlq_n_u64::<1>(t2u), carry));
            let term0 = vaddq_p64(t0, t2);
            let term1 = vreinterpretq_p64_u64(veor3q_u64(
                vreinterpretq_u64_p64(t1),
                vreinterpretq_u64_p64(term0),
                vreinterpretq_u64_p64(xt2),
            ));
            F128::from_neon(fast_monbijou_reduce_neon([term0, term1], tbl))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let p_mid = self.pmid ^ self.p00 ^ self.p11;
            let p11_lo = self.p11 as u64;
            let p11_hi = (self.p11 >> 64) as u64;
            let xp11_lo = p11_lo << 1;
            let xp11_hi = (p11_hi << 1) | (p11_lo >> 63);
            let xp11_top = p11_hi >> 63;
            let lo_unred = self.p00 ^ self.p11;
            let mut hi_unred = p_mid ^ ((xp11_lo as u128) | ((xp11_hi as u128) << 64));
            if xp11_top != 0 {
                hi_unred ^= 0x1bu128 << 64;
            }
            F128 {
                lo: reduce_monbijou_u128(lo_unred),
                hi: reduce_monbijou_u128(hi_unred),
            }
        }
    }
}

/// Equal-length inner product with one reduction after the last pair.
#[inline]
pub(crate) fn dot(x: &[F128], y: &[F128]) -> F128 {
    assert_eq!(x.len(), y.len());
    let mut acc = UnredAcc::default();
    let mut i = 0;
    while i < x.len() {
        acc.mac(x[i], y[i]);
        i += 1;
    }
    acc.reduce()
}

#[cfg(test)]
mod tests;
