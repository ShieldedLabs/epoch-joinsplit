//! Bottom `Monbijou` tower rung `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)` (`0x11b`),
//! canonical ring embedding `phi_8 : GF(2^8) -> GF(2^64) \subset GF(2^128)`, friendly `EQ`
//! tower basis `{alpha_8^a * X^b * Y^t}`, and NEON `PMULL8 + TBL + EOR3` kernels.

#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;
use std::sync::OnceLock;

use super::{F128, gf64_mul, gf64_pow};

/// Multiply in `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)` (`0x11b`).
#[inline]
pub const fn gf8_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    let mut i = 0;
    while i < 8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let carry = a >> 7;
        a <<= 1;
        if carry != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
        i += 1;
    }
    p
}

/// Multiplicative inverse in `GF(2^8)` (`0` maps to `0`).
#[inline]
pub const fn gf8_inv(a: u8) -> u8 {
    if a == 0 {
        return 0;
    }
    let mut r = 1u8;
    let mut base = a;
    let mut e = 254u8;
    while e > 0 {
        if (e & 1) != 0 {
            r = gf8_mul(r, base);
        }
        base = gf8_mul(base, base);
        e >>= 1;
    }
    r
}

/// NEON `TBL` nibble table reducing bits `8..11` modulo `x^8 + x^4 + x^3 + x + 1`.
pub const GF8_RED_LO_TBL: [u8; 16] = {
    let mut t = [0u8; 16];
    let mut n = 0usize;
    while n < 16 {
        let mut v = (n as u16) << 8;
        let mut bit = 14isize;
        while bit >= 8 {
            if ((v >> bit) & 1) != 0 {
                v ^= 0x11bu16 << (bit - 8);
            }
            bit -= 1;
        }
        t[n] = v as u8;
        n += 1;
    }
    t
};

/// NEON `TBL` nibble table reducing bits `12..15` modulo `x^8 + x^4 + x^3 + x + 1`.
pub const GF8_RED_HI_TBL: [u8; 16] = {
    let mut t = [0u8; 16];
    let mut n = 0usize;
    while n < 16 {
        let mut v = (n as u16) << 12;
        let mut bit = 15isize;
        while bit >= 8 {
            if ((v >> bit) & 1) != 0 {
                v ^= 0x11bu16 << (bit - 8);
            }
            bit -= 1;
        }
        t[n] = v as u8;
        n += 1;
    }
    t
};

/// NEON `TBL` low-nibble table multiplying by `x^2` (`0x04`) in `GF(2^8)`.
pub const GF8_X2_LO_TBL: [u8; 16] = {
    let mut t = [0u8; 16];
    let mut n = 0usize;
    while n < 16 {
        t[n] = gf8_mul(n as u8, 0x04);
        n += 1;
    }
    t
};

/// NEON `TBL` high-nibble table multiplying by `x^2` (`0x04`) in `GF(2^8)`.
pub const GF8_X2_HI_TBL: [u8; 16] = {
    let mut t = [0u8; 16];
    let mut n = 0usize;
    while n < 16 {
        t[n] = gf8_mul((n as u8) << 4, 0x04);
        n += 1;
    }
    t
};

#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub unsafe fn veor3_u8(a: uint8x16_t, b: uint8x16_t, c: uint8x16_t) -> uint8x16_t {
    unsafe {
        vreinterpretq_u8_u64(veor3q_u64(
            vreinterpretq_u64_u8(a),
            vreinterpretq_u64_u8(b),
            vreinterpretq_u64_u8(c),
        ))
    }
}

/// Pairwise unreduced `u16` fusion: computes `(a0 * b0) + x * (a1 * b1)` in `GF(2^8)` across
/// 16 lanes with **one** `TBL` modular reduction instead of two (`deg(p1 << 1) <= 15`).
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub unsafe fn gf8x16_mul_pair(
    a0: uint8x16_t,
    b0: uint8x16_t,
    a1: uint8x16_t,
    b1: uint8x16_t,
    tbl_lo: uint8x16_t,
    tbl_hi: uint8x16_t,
    mask0f: uint8x16_t,
) -> uint8x16_t {
    unsafe {
        let a0p = vreinterpretq_p8_u8(a0);
        let b0p = vreinterpretq_p8_u8(b0);
        let a1p = vreinterpretq_p8_u8(a1);
        let b1p = vreinterpretq_p8_u8(b1);

        let p0_lo = vreinterpretq_u16_p16(vmull_p8(vget_low_p8(a0p), vget_low_p8(b0p)));
        let p0_hi = vreinterpretq_u16_p16(vmull_high_p8(a0p, b0p));
        let p1_lo = vreinterpretq_u16_p16(vmull_p8(vget_low_p8(a1p), vget_low_p8(b1p)));
        let p1_hi = vreinterpretq_u16_p16(vmull_high_p8(a1p, b1p));

        let c_lo = vreinterpretq_u8_u16(veorq_u16(p0_lo, vshlq_n_u16::<1>(p1_lo)));
        let c_hi = vreinterpretq_u8_u16(veorq_u16(p0_hi, vshlq_n_u16::<1>(p1_hi)));

        let lo = vuzp1q_u8(c_lo, c_hi);
        let hi = vuzp2q_u8(c_lo, c_hi);
        let r_lo = vqtbl1q_u8(tbl_lo, vandq_u8(hi, mask0f));
        let r_hi = vqtbl1q_u8(tbl_hi, vshrq_n_u8::<4>(hi));
        veor3_u8(lo, r_lo, r_hi)
    }
}

/// 16-lane `x^2`-Horner step `add + x^2 * acc` in `GF(2^8)` via parallel nibble `TBL` + `EOR3`.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub unsafe fn gf8_x2_horner(
    acc: uint8x16_t,
    add: uint8x16_t,
    x2_lo: uint8x16_t,
    x2_hi: uint8x16_t,
    mask0f: uint8x16_t,
) -> uint8x16_t {
    unsafe {
        let m_lo = vqtbl1q_u8(x2_lo, vandq_u8(acc, mask0f));
        let m_hi = vqtbl1q_u8(x2_hi, vshrq_n_u8::<4>(acc));
        veor3_u8(add, m_lo, m_hi)
    }
}

/// Canonical (numerically smallest `u64`) root of `T^8 + T^4 + T^3 + T + 1 = 0` in `GF(2^64)`.
pub const ALPHA_8: u64 = 0x033c_e8be_ddc8_a656;

/// Canonical ring embedding `phi_8 : GF(2^8) -> GF(2^64)` sending `x |-> ALPHA_8`.
#[inline]
pub fn phi8_byte(v: u8) -> u64 {
    let mut acc = 0u64;
    let mut cur = 1u64;
    let mut bit = 0usize;
    while bit < 8 {
        if ((v >> bit) & 1) != 0 {
            acc ^= cur;
        }
        cur = gf64_mul(cur, ALPHA_8);
        bit += 1;
    }
    acc
}

/// Friendly boolean `EQ` coordinates `y_friendly[k] = g_k / (1 + g_k)` (`k in 0..7`) for
/// `g = [alpha_8, alpha_8^2, alpha_8^4, X, X^2, X^4, Y]`.
pub fn friendly_coords() -> [F128; 7] {
    let a1 = ALPHA_8;
    let a2 = gf64_mul(a1, a1);
    let a4 = gf64_mul(a2, a2);
    let gens = [
        F128::from_gf64(a1),
        F128::from_gf64(a2),
        F128::from_gf64(a4),
        F128::from_gf64(1u64 << 1),
        F128::from_gf64(1u64 << 2),
        F128::from_gf64(1u64 << 4),
        F128::new(0, 1),
    ];
    let mut out = [F128::ZERO; 7];
    let mut k = 0usize;
    while k < 7 {
        let gk = gens[k];
        let inv = F128::ONE.xor(gk).inv().expect("1 + g_k != 0");
        out[k] = gk.mul(inv);
        k += 1;
    }
    out
}

/// Find the canonical (numerically smallest `u64`) root of `T^8 + T^4 + T^3 + T + 1 = 0` in `GF(2^64)`.
pub fn canonical_gf8_root_in_gf64() -> u64 {
    let step = u64::MAX / 255;
    let mut root0 = 0u64;
    for cand in 2u64..512 {
        let h = gf64_pow(cand, step);
        for pow in 1..255u64 {
            let r = gf64_pow(h, pow);
            let r2 = gf64_mul(r, r);
            let r3 = gf64_mul(r2, r);
            let r4 = gf64_mul(r2, r2);
            let r8 = gf64_mul(r4, r4);
            if (r8 ^ r4 ^ r3 ^ r ^ 1) == 0 {
                root0 = r;
                break;
            }
        }
        if root0 != 0 {
            break;
        }
    }
    assert_ne!(
        root0, 0,
        "failed to find GF(2^8) root inside Monbijou GF(2^64)"
    );

    let mut min_root = root0;
    let mut cur = root0;
    for _ in 0..8 {
        min_root = min_root.min(cur);
        cur = gf64_mul(cur, cur);
    }
    min_root
}

/// Canonical `Monbijou` tower embedding `phi_8 : GF(2^8) -> GF(2^64) \subset GF(2^128)` and
/// 7-variable friendly `EQ` basis `{alpha_8^a * X^b * Y^t}` (`a < 8, b < 8, t < 2`).
pub struct Gf8Tower {
    /// Canonical generator `alpha_8 = phi_8(x)` in `GF(2^64)`.
    pub alpha_8: u64,
    /// Powers `[1, alpha_8, ..., alpha_8^7]` in `GF(2^64)`.
    pub basis8: [u64; 8],
    /// Full ring homomorphism table `phi8[v] = phi_8(v)` (`v in 0..256`).
    pub phi8: [u64; 256],
    /// Sub-block collapse table `conv64[m][v] = X^m * phi_8(v)` (`m in 0..8, v in 0..256`).
    pub conv64: [[u64; 256]; 8],
    /// Friendly boolean `EQ` coordinates `y_friendly[k] = g_k / (1 + g_k)` (`k in 0..7`) for
    /// `g = [alpha_8, alpha_8^2, alpha_8^4, X, X^2, X^4, Y]`.
    pub y_friendly: [F128; 7],
    /// Normalization factor `d_friendly = \prod_{k=0}^6 (1 + y_friendly[k])`.
    pub d_friendly: F128,
}

impl Gf8Tower {
    pub fn global() -> &'static Self {
        static TOWER: OnceLock<Gf8Tower> = OnceLock::new();
        TOWER.get_or_init(Self::build)
    }

    fn build() -> Self {
        let alpha_8 = canonical_gf8_root_in_gf64();
        assert_eq!(alpha_8, ALPHA_8);
        let mut basis8 = [0u64; 8];
        let mut cur = 1u64;
        for b in &mut basis8 {
            *b = cur;
            cur = gf64_mul(cur, alpha_8);
        }
        let phi8 = std::array::from_fn(|v| phi8_byte(v as u8));
        let mut conv64 = [[0u64; 256]; 8];
        let mut x_pow = 1u64;
        for m in 0..8usize {
            for v in 0..256usize {
                conv64[m][v] = gf64_mul(x_pow, phi8[v]);
            }
            x_pow = gf64_mul(x_pow, 2);
        }

        let y_friendly = friendly_coords();
        let d_friendly = y_friendly
            .iter()
            .fold(F128::ONE, |acc, &yk| acc.mul(F128::ONE.xor(yk)));

        Self {
            alpha_8,
            basis8,
            phi8,
            conv64,
            y_friendly,
            d_friendly,
        }
    }
}
