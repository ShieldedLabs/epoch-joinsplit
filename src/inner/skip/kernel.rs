//! Low-level `Tower-Collapsed` Round-1 skip tables, Barycentric subspace evaluator,
//! Apple Silicon NEON (`PMULL8` + `TBL` + `EOR3`) scan kernels, and portable fallback.
//!
//! All `GF(2^8) ⊂ GF(2^64) ⊂ GF(2^128)` tower arithmetic and NEON `GF(2^8)` reduction
//! primitives come directly from [`crate::field::gf8`].

#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::*;
use std::sync::OnceLock;

#[cfg(target_arch = "aarch64")]
use crate::field::gf8::{
    GF8_RED_HI_TBL, GF8_RED_LO_TBL, GF8_X2_HI_TBL, GF8_X2_LO_TBL, gf8_x2_horner, gf8x16_mul_pair,
    veor3_u8,
};
use crate::field::gf8::{Gf8Tower, gf8_inv, gf8_mul};
use crate::field::{F128, Gf64Reducer, PrecompGf64, UnredAcc};
use rayon::prelude::*;

#[cfg(test)]
use super::SUBSPACE_U7_LEN;
use super::{BLOCK_PACKETS, SKIP_LANES};

/// Evaluate the `j`-th Lagrange basis polynomial `L_j^S(w)` of `S = {0..64} \subset GF(2^8)` at `w`.
const fn gf8_lagrange_s64(j: u8, w: u8) -> u8 {
    let mut num = 1u8;
    let mut den = 1u8;
    let mut m = 0u8;
    while m < 64 {
        if m != j {
            num = gf8_mul(num, w ^ m);
            den = gf8_mul(den, j ^ m);
        }
        m += 1;
    }
    gf8_mul(num, gf8_inv(den))
}

/// Precomputed L1D-resident (`48 KiB`) skip tables and Barycentric subspace constants.
#[repr(align(64))]
pub struct SkipTables {
    #[cfg(target_arch = "aarch64")]
    tabs_neon: [[[uint8x16_t; 4]; 256]; 2],
    coset_lde_bytes: Box<[[[u8; SKIP_LANES]; 256]; 2]>,
    pub(crate) conv64: [[u64; 256]; 8],
    pub(crate) phi8: [u64; 256],
    #[cfg(test)]
    pub(crate) pts_u7: [F128; SUBSPACE_U7_LEN],
    pub(crate) d_friendly: F128,
    #[cfg(test)]
    inv_c_s: F128,
}

impl SkipTables {
    pub fn global() -> &'static Self {
        static TABLES: OnceLock<SkipTables> = OnceLock::new();
        TABLES.get_or_init(Self::build)
    }

    fn build() -> Self {
        // 1. Parity-compressed coset LDE tables (`S -> \Lambda = 64 \oplus S`):
        let mut coset_lde_bytes = Box::new([[[0u8; SKIP_LANES]; 256]; 2]);
        for parity in 0..2usize {
            let mut unit = [[0u8; SKIP_LANES]; 8];
            for bit in 0..8usize {
                let j = (8 * parity + bit) as u8;
                for pt in 0..SKIP_LANES {
                    unit[bit][pt] = gf8_lagrange_s64(j, 64 ^ (pt as u8));
                }
            }
            for val in 1..256usize {
                let prev = coset_lde_bytes[parity][val & (val - 1)];
                let b = val.trailing_zeros() as usize;
                for pt in 0..SKIP_LANES {
                    coset_lde_bytes[parity][val][pt] = prev[pt] ^ unit[b][pt];
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        let tabs_neon = unsafe {
            let z = vdupq_n_u8(0);
            let mut tn = [[[z; 4]; 256]; 2];
            for parity in 0..2 {
                for val in 0..256 {
                    for reg in 0..4 {
                        tn[parity][val][reg] =
                            vld1q_u8(coset_lde_bytes[parity][val].as_ptr().add(16 * reg));
                    }
                }
            }
            tn
        };

        // 2. Pull canonical `GF(2^8) ⊂ GF(2^64) ⊂ GF(2^128)` tower embedding from the field module:
        let t8 = Gf8Tower::global();
        let phi8 = t8.phi8;
        let conv64 = t8.conv64;
        let d_friendly = t8.d_friendly;

        #[cfg(test)]
        let pts_u7: [F128; SUBSPACE_U7_LEN] = std::array::from_fn(|u| F128::new(phi8[u], 0));
        #[cfg(test)]
        let inv_c_s = (1..SKIP_LANES)
            .fold(F128::ONE, |acc, u| acc.mul(pts_u7[u]))
            .inv()
            .expect("non-zero subspace derivative c_S");

        Self {
            #[cfg(target_arch = "aarch64")]
            tabs_neon,
            coset_lde_bytes,
            conv64,
            phi8,
            #[cfg(test)]
            pts_u7,
            d_friendly,
            #[cfg(test)]
            inv_c_s,
        }
    }

    /// Return `Some(u)` (`u in 0..128`) if `z == pts_u7[u]`, else `None`.
    #[cfg(test)]
    #[inline]
    pub(crate) fn index_in_u7(&self, z: F128) -> Option<usize> {
        if z.hi() != 0 {
            return None;
        }
        let lo = z.lo();
        (0..SUBSPACE_U7_LEN).find(|&u| self.pts_u7[u].lo() == lo)
    }

    /// Compute the 64 Lagrange basis weights `[L_0^S(z), ..., L_{63}^S(z)]` at any `z in F128`.
    #[cfg(test)]
    pub fn lagrange_weights_s(&self, z: F128) -> [F128; SKIP_LANES] {
        if let Some(u) = self.index_in_u7(z) {
            if u < SKIP_LANES {
                return std::array::from_fn(|k| if k == u { F128::ONE } else { F128::ZERO });
            }
            let pt = u - SKIP_LANES;
            return std::array::from_fn(|k| {
                let b = self.coset_lde_bytes[(k >> 3) & 1][1usize << (k & 7)]
                    [pt ^ (16 * ((k >> 4) & 3))];
                F128::new(self.phi8[b as usize], 0)
            });
        }
        let d: [F128; SKIP_LANES] = std::array::from_fn(|k| z.xor(self.pts_u7[k]));
        let mut pref = [F128::ZERO; SKIP_LANES];
        pref[0] = d[0];
        for k in 1..SKIP_LANES {
            pref[k] = pref[k - 1].mul(d[k]);
        }
        let z_s = pref[SKIP_LANES - 1];
        let mut inv_acc = z_s.inv().expect("z not in S");
        let scale_s = z_s.mul(self.inv_c_s);
        let mut out = [F128::ZERO; SKIP_LANES];
        for k in (1..SKIP_LANES).rev() {
            let inv_dk = inv_acc.mul(pref[k - 1]);
            inv_acc = inv_acc.mul(d[k]);
            out[k] = scale_s.mul(inv_dk);
        }
        out[0] = scale_s.mul(inv_acc);
        out
    }

    /// Lift 64 lane sums `on_s` on `S = {0..64} \subset GF(2^8)` to the 64 evaluations on
    /// `\Lambda = 64 \oplus S` (`\hat{C}(\phi_8(64 \oplus pt))` for `pt in 0..64`),
    /// using deferred `UnredGf64` accumulation (`64` modular reductions instead of `4,096`).
    pub fn lde_s_to_coset_f128(&self, on_s: &[F128; SKIP_LANES]) -> [F128; SKIP_LANES] {
        let red = Gf64Reducer::new();
        let zero_unred = PrecompGf64::new(0).mul_unred(F128::ZERO);
        std::array::from_fn(|pt| {
            let mut acc = zero_unred;
            for k in 0..SKIP_LANES {
                if on_s[k] != F128::ZERO {
                    let b = self.coset_lde_bytes[(k >> 3) & 1][1usize << (k & 7)]
                        [pt ^ (16 * ((k >> 4) & 3))];
                    acc = acc.add(PrecompGf64::new(self.phi8[b as usize]).mul_unred(on_s[k]));
                }
            }
            red.reduce(acc)
        })
    }

    /// Compute the 63 linear Barycentric weights `\beta_{\Lambda, u}(z)` (`u = 0..63`,
    /// corresponding to `\Lambda_u = \phi_8(64 \oplus (u + 1))` with `\phi_8(64)` omitted,
    /// matching `LaneSkip.lean`) for any degree-`<= 126` polynomial vanishing on `S`
    /// (`P(\phi_8(64)) = \bigoplus_{u=0}^{62} P(\Lambda_u)`), together with the 64 lane
    /// weights `L_k^S(z)` (`k = 0..64`), in **1 single field inversion**!
    #[cfg(test)]
    pub fn coset63_weights_and_lanes(
        &self,
        z: F128,
    ) -> ([F128; SKIP_LANES - 1], [F128; SKIP_LANES]) {
        assert!(!super::is_in_skip_domain_s(z), "z must not lie in S");
        super::coset63_weights_and_lanes(z)
    }

    #[inline(always)]
    fn map_u64_to_gf64(&self, pack: u64) -> u64 {
        let b = pack.to_le_bytes();
        ((self.conv64[0][b[0] as usize] ^ self.conv64[1][b[1] as usize])
            ^ (self.conv64[2][b[2] as usize] ^ self.conv64[3][b[3] as usize]))
            ^ ((self.conv64[4][b[4] as usize] ^ self.conv64[5][b[5] as usize])
                ^ (self.conv64[6][b[6] as usize] ^ self.conv64[7][b[7] as usize]))
    }

    #[cfg(any(test, not(target_arch = "aarch64")))]
    #[inline]
    fn lde_word_portable(&self, w: u64) -> [u8; SKIP_LANES] {
        let b = w.to_le_bytes();
        let mut out = [0u8; SKIP_LANES];
        for m in 0..8usize {
            let row = &self.coset_lde_bytes[m & 1][b[m] as usize];
            let reg_xor = (m >> 1) * 16;
            for pt in 0..SKIP_LANES {
                out[pt] ^= row[pt ^ reg_xor];
            }
        }
        out
    }
}

// ============================================================================
// Portable Scalar Reference / Non-ARM64 Kernel
// ============================================================================

#[cfg(any(test, not(target_arch = "aarch64")))]
fn eval_ab_coset_portable(
    a_words: &[u64],
    b_words: &[u64],
    eq_outer: &[F128],
    blocks: std::ops::Range<usize>,
) -> [F128; SKIP_LANES] {
    let st = SkipTables::global();
    let mut ab_acc = [UnredAcc::default(); SKIP_LANES];

    for blk in blocks {
        let w = eq_outer[blk];
        let (w_lo, w_hi) = (w.lo(), w.hi());
        let w_fold = w_lo ^ w_hi;
        let base_w = blk * BLOCK_PACKETS;

        let eval_half = |half_off: usize| -> [u64; SKIP_LANES] {
            let mut m_rows = [[0u8; SKIP_LANES]; 8];
            for m in 0..8usize {
                let sub = base_w + half_off + 8 * m;
                let mut acc = [0u8; SKIP_LANES];
                for k in (0..8usize).rev() {
                    let la = st.lde_word_portable(a_words[sub + k]);
                    let lb = st.lde_word_portable(b_words[sub + k]);
                    for pt in 0..SKIP_LANES {
                        acc[pt] = gf8_mul(acc[pt], 0x02) ^ gf8_mul(la[pt], lb[pt]);
                    }
                }
                m_rows[m] = acc;
            }
            std::array::from_fn(|pt| {
                let mut g = 0u64;
                for m in 0..8usize {
                    g ^= st.conv64[m][m_rows[m][pt] as usize];
                }
                g
            })
        };

        let gf64_lo = eval_half(0);
        let gf64_hi = eval_half(64);
        for pt in 0..SKIP_LANES {
            ab_acc[pt].mac_fixed(w_lo, w_hi, w_fold, gf64_lo[pt], gf64_hi[pt]);
        }
    }

    ab_acc.map(UnredAcc::reduce)
}

#[cfg(any(test, not(target_arch = "aarch64")))]
pub(super) fn run_abc_blocks_portable(
    a_words: &[u64],
    b_words: &[u64],
    c_words: &[u64],
    eq_outer: &[F128],
    blocks: std::ops::Range<usize>,
) -> ([F128; SKIP_LANES], [F128; SKIP_LANES]) {
    let st = SkipTables::global();
    let on_coset = eval_ab_coset_portable(a_words, b_words, eq_outer, blocks.clone());
    let mut s_acc = [UnredAcc::default(); SKIP_LANES];

    for blk in blocks {
        let w = eq_outer[blk];
        let (w_lo, w_hi) = (w.lo(), w.hi());
        let w_fold = w_lo ^ w_hi;
        let base_w = blk * BLOCK_PACKETS;

        let mut lane_lo = [0u64; SKIP_LANES];
        let mut lane_hi = [0u64; SKIP_LANES];
        for q in 0..64usize {
            let c0 = c_words[base_w + q];
            let c1 = c_words[base_w + 64 + q];
            let bit = 1u64 << q;
            let mut m0 = c0;
            while m0 != 0 {
                let k = m0.trailing_zeros() as usize;
                lane_lo[k] |= bit;
                m0 &= m0 - 1;
            }
            let mut m1 = c1;
            while m1 != 0 {
                let k = m1.trailing_zeros() as usize;
                lane_hi[k] |= bit;
                m1 &= m1 - 1;
            }
        }
        for k in 0..SKIP_LANES {
            let g0 = st.map_u64_to_gf64(lane_lo[k]);
            let g1 = st.map_u64_to_gf64(lane_hi[k]);
            s_acc[k].mac_fixed(w_lo, w_hi, w_fold, g0, g1);
        }
    }

    (on_coset, s_acc.map(UnredAcc::reduce))
}

// ============================================================================
// Apple Silicon NEON `Tower-Collapsed` Kernel (`PMULL8` + `TBL` + `EOR3`)
// ============================================================================

#[cfg(target_arch = "aarch64")]
impl SkipTables {
    #[inline(always)]
    unsafe fn lde_word_neon(&self, w: u64) -> [uint8x16_t; 4] {
        unsafe {
            let b = w.to_le_bytes();
            let t0 = &self.tabs_neon[0][b[0] as usize];
            let t1 = &self.tabs_neon[1][b[1] as usize];
            let t2 = &self.tabs_neon[0][b[2] as usize];
            let t3 = &self.tabs_neon[1][b[3] as usize];
            let t4 = &self.tabs_neon[0][b[4] as usize];
            let t5 = &self.tabs_neon[1][b[5] as usize];
            let t6 = &self.tabs_neon[0][b[6] as usize];
            let t7 = &self.tabs_neon[1][b[7] as usize];
            let xor8 = |a0, a1, a2, a3, a4, a5, a6, a7| {
                let x = veor3_u8(a0, a1, a2);
                let y = veor3_u8(a3, a4, a5);
                let z = veorq_u8(a6, a7);
                veor3_u8(x, y, z)
            };
            [
                xor8(t0[0], t1[0], t2[1], t3[1], t4[2], t5[2], t6[3], t7[3]),
                xor8(t0[1], t1[1], t2[0], t3[0], t4[3], t5[3], t6[2], t7[2]),
                xor8(t0[2], t1[2], t2[3], t3[3], t4[0], t5[0], t6[1], t7[1]),
                xor8(t0[3], t1[3], t2[2], t3[2], t4[1], t5[1], t6[0], t7[0]),
            ]
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    unsafe fn eval_8_packets_neon(
        &self,
        a_words: &[u64],
        b_words: &[u64],
        sub: usize,
        tbl_lo: uint8x16_t,
        tbl_hi: uint8x16_t,
        x2_lo: uint8x16_t,
        x2_hi: uint8x16_t,
        mask0f: uint8x16_t,
    ) -> [uint8x16_t; 4] {
        unsafe {
            let a6 = self.lde_word_neon(a_words[sub + 6]);
            let b6 = self.lde_word_neon(b_words[sub + 6]);
            let a7 = self.lde_word_neon(a_words[sub + 7]);
            let b7 = self.lde_word_neon(b_words[sub + 7]);
            let mut acc = [
                gf8x16_mul_pair(a6[0], b6[0], a7[0], b7[0], tbl_lo, tbl_hi, mask0f),
                gf8x16_mul_pair(a6[1], b6[1], a7[1], b7[1], tbl_lo, tbl_hi, mask0f),
                gf8x16_mul_pair(a6[2], b6[2], a7[2], b7[2], tbl_lo, tbl_hi, mask0f),
                gf8x16_mul_pair(a6[3], b6[3], a7[3], b7[3], tbl_lo, tbl_hi, mask0f),
            ];
            for pair in (0..3usize).rev() {
                let ae = self.lde_word_neon(a_words[sub + 2 * pair]);
                let be = self.lde_word_neon(b_words[sub + 2 * pair]);
                let ao = self.lde_word_neon(a_words[sub + 2 * pair + 1]);
                let bo = self.lde_word_neon(b_words[sub + 2 * pair + 1]);
                for r in 0..4 {
                    let p = gf8x16_mul_pair(ae[r], be[r], ao[r], bo[r], tbl_lo, tbl_hi, mask0f);
                    acc[r] = gf8_x2_horner(acc[r], p, x2_lo, x2_hi, mask0f);
                }
            }
            acc
        }
    }

    /// In-register `8 x 16` NEON byte transpose + `conv64` collapse into `[u64; 16]` in `GF(2^64)`.
    #[inline(always)]
    unsafe fn collapse_quarter_in_regs(&self, mut r8: [uint8x16_t; 8], out: &mut [u64; 16]) {
        unsafe {
            for i in (0..8).step_by(2) {
                let (x, y) = (r8[i], r8[i + 1]);
                r8[i] = vtrn1q_u8(x, y);
                r8[i + 1] = vtrn2q_u8(x, y);
            }
            for &i in &[0usize, 1, 4, 5] {
                let x = vreinterpretq_u16_u8(r8[i]);
                let y = vreinterpretq_u16_u8(r8[i + 2]);
                r8[i] = vreinterpretq_u8_u16(vtrn1q_u16(x, y));
                r8[i + 2] = vreinterpretq_u8_u16(vtrn2q_u16(x, y));
            }
            for i in 0..4usize {
                let x = vreinterpretq_u32_u8(r8[i]);
                let y = vreinterpretq_u32_u8(r8[i + 4]);
                let p_lo = vreinterpretq_u64_u32(vtrn1q_u32(x, y));
                let p_hi = vreinterpretq_u64_u32(vtrn2q_u32(x, y));
                out[i] = self.map_u64_to_gf64(vgetq_lane_u64::<0>(p_lo));
                out[i + 8] = self.map_u64_to_gf64(vgetq_lane_u64::<1>(p_lo));
                out[i + 4] = self.map_u64_to_gf64(vgetq_lane_u64::<0>(p_hi));
                out[i + 12] = self.map_u64_to_gf64(vgetq_lane_u64::<1>(p_hi));
            }
        }
    }

    #[inline(always)]
    unsafe fn accum_single_s_block_neon(
        &self,
        c_words: &[u64],
        base_w: usize,
        w_lo: u64,
        w_hi: u64,
        w_fold: u64,
        s_acc: &mut [UnredAcc; SKIP_LANES],
    ) {
        unsafe {
            let mut temp = [[vdupq_n_u8(0); 8]; 8];
            macro_rules! swap_bits {
                ($a:expr, $b:expr, $s:literal, $mask:expr) => {{
                    let m = vdupq_n_u64($mask);
                    let t = vandq_u64(veorq_u64(vshrq_n_u64::<$s>($a), $b), m);
                    ($a, $b) = (veorq_u64($a, vshlq_n_u64::<$s>(t)), veorq_u64($b, t));
                }};
            }
            for g in 0..8usize {
                let p0 = base_w + 8 * g;
                let p1 = p0 + 64;
                let mut v = [vdupq_n_u64(0); 8];
                for pair in 0..4usize {
                    let lo2 = vld1q_u64(c_words.as_ptr().add(p0 + 2 * pair));
                    let hi2 = vld1q_u64(c_words.as_ptr().add(p1 + 2 * pair));
                    v[2 * pair] = vzip1q_u64(lo2, hi2);
                    v[2 * pair + 1] = vzip2q_u64(lo2, hi2);
                }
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
                    temp[b][g] = vreinterpretq_u8_u64(v[b]);
                }
            }
            let mut out16 = [0u64; 16];
            for b in 0..8usize {
                self.collapse_quarter_in_regs(temp[b], &mut out16);
                for j in 0..8usize {
                    s_acc[8 * j + b].mac_fixed(w_lo, w_hi, w_fold, out16[j], out16[8 + j]);
                }
            }
        }
    }

    unsafe fn run_abc_blocks_neon(
        &self,
        a_words: &[u64],
        b_words: &[u64],
        c_words: &[u64],
        eq_outer: &[F128],
        blocks: std::ops::Range<usize>,
    ) -> ([F128; SKIP_LANES], [F128; SKIP_LANES]) {
        unsafe {
            let tbl_lo = vld1q_u8(GF8_RED_LO_TBL.as_ptr());
            let tbl_hi = vld1q_u8(GF8_RED_HI_TBL.as_ptr());
            let x2_lo = vld1q_u8(GF8_X2_LO_TBL.as_ptr());
            let x2_hi = vld1q_u8(GF8_X2_HI_TBL.as_ptr());
            let mask0f = vdupq_n_u8(0x0f);
            let z = vdupq_n_u8(0);

            let mut ab_acc = [UnredAcc::default(); SKIP_LANES];
            let mut c_s_acc = [UnredAcc::default(); SKIP_LANES];
            let mut reg_lo = [[z; 8]; 4];
            let mut reg_hi = [[z; 8]; 4];
            let mut gf64_lo = [0u64; SKIP_LANES];
            let mut gf64_hi = [0u64; SKIP_LANES];

            for blk in blocks {
                assert!(blk < eq_outer.len());
                let base_w = blk * BLOCK_PACKETS;
                assert!(base_w + BLOCK_PACKETS <= a_words.len());
                assert!(base_w + BLOCK_PACKETS <= b_words.len());
                assert!(base_w + BLOCK_PACKETS <= c_words.len());
                let w = eq_outer[blk];
                let (w_lo, w_hi) = (w.lo(), w.hi());
                let w_fold = w_lo ^ w_hi;

                for m in 0..8usize {
                    let r_lo = self.eval_8_packets_neon(
                        a_words,
                        b_words,
                        base_w + 8 * m,
                        tbl_lo,
                        tbl_hi,
                        x2_lo,
                        x2_hi,
                        mask0f,
                    );
                    let r_hi = self.eval_8_packets_neon(
                        a_words,
                        b_words,
                        base_w + 64 + 8 * m,
                        tbl_lo,
                        tbl_hi,
                        x2_lo,
                        x2_hi,
                        mask0f,
                    );
                    for r in 0..4 {
                        reg_lo[r][m] = r_lo[r];
                        reg_hi[r][m] = r_hi[r];
                    }
                }

                for r in 0..4usize {
                    self.collapse_quarter_in_regs(
                        reg_lo[r],
                        (&mut gf64_lo[16 * r..16 * (r + 1)]).try_into().unwrap(),
                    );
                    self.collapse_quarter_in_regs(
                        reg_hi[r],
                        (&mut gf64_hi[16 * r..16 * (r + 1)]).try_into().unwrap(),
                    );
                }

                for pt in 0..SKIP_LANES {
                    ab_acc[pt].mac_fixed(w_lo, w_hi, w_fold, gf64_lo[pt], gf64_hi[pt]);
                }

                self.accum_single_s_block_neon(c_words, base_w, w_lo, w_hi, w_fold, &mut c_s_acc);
            }

            (ab_acc.map(UnredAcc::reduce), c_s_acc.map(UnredAcc::reduce))
        }
    }
}

/// Evaluate `P_{AB \oplus C}(Z) = \sum_r EQ(y_pkt, r) (\hat{A}_r(Z) \hat{B}_r(Z) \oplus \hat{C}_r(Z))`
/// on `\Lambda = 64 \oplus S` (`64` points) over `blocks` in a single fused parallel sweep.
///
/// Whenever `a_words[r] & b_words[r] == c_words[r]` for all `r`, `P_{AB \oplus C}|_S \equiv 0` and
/// `\bigoplus_{pt=0}^{63} out[pt] == 0`, so `out[1..64]` (`63` scalars, omitting `out[0]` at `\phi_8(64)`)
/// determines `P_{AB \oplus C}` uniquely.
pub fn eval_abc_coset_blocks(
    [a, b, c]: [&[u64]; 3],
    eq_outer: &[F128],
    parallel: bool,
) -> [F128; SKIP_LANES] {
    let blocks = eq_outer.len();
    assert!(
        [a, b, c]
            .iter()
            .all(|words| words.len() >= blocks * BLOCK_PACKETS)
    );
    let tables = SkipTables::global();
    let run = |range| {
        #[cfg(target_arch = "aarch64")]
        // All blocks are complete packets within the checked input slices.
        unsafe {
            tables.run_abc_blocks_neon(a, b, c, eq_outer, range)
        }
        #[cfg(not(target_arch = "aarch64"))]
        run_abc_blocks_portable(a, b, c, eq_outer, range)
    };
    let (ab_coset, c_on_s) = if parallel && blocks >= 8 {
        // Let faster cores take more of the scan.
        let chunk = blocks.div_ceil(4 * rayon::current_num_threads());
        (0..blocks)
            .into_par_iter()
            .step_by(chunk)
            .map(|start| run(start..(start + chunk).min(blocks)))
            .reduce(
                || ([F128::ZERO; SKIP_LANES], [F128::ZERO; SKIP_LANES]),
                |(mut ab, mut c), (other_ab, other_c)| {
                    for k in 0..SKIP_LANES {
                        ab[k] = ab[k].xor(other_ab[k]);
                        c[k] = c[k].xor(other_c[k]);
                    }
                    (ab, c)
                },
            )
    } else {
        run(0..blocks)
    };
    let c_coset = tables.lde_s_to_coset_f128(&c_on_s);
    std::array::from_fn(|pt| ab_coset[pt].xor(c_coset[pt]))
}
