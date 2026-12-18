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

/// 32 KiB of coset values and a reference to the shared field tables.
#[repr(align(64))]
pub struct SkipTables {
    coset_lde_bytes: [[[u8; SKIP_LANES]; 256]; 2],
    pub(super) tower: &'static Gf8Tower,
    #[cfg(test)]
    pub(crate) pts_u7: [F128; SUBSPACE_U7_LEN],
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
        let mut coset_lde_bytes = [[[0u8; SKIP_LANES]; 256]; 2];
        for (parity, table) in coset_lde_bytes.iter_mut().enumerate() {
            let unit: [[u8; SKIP_LANES]; 8] = std::array::from_fn(|bit| {
                let j = (8 * parity + bit) as u8;
                std::array::from_fn(|pt| gf8_lagrange_s64(j, 64 ^ pt as u8))
            });
            for val in 1..256usize {
                let prev = table[val & (val - 1)];
                let added = unit[val.trailing_zeros() as usize];
                table[val] = std::array::from_fn(|pt| prev[pt] ^ added[pt]);
            }
        }

        // 2. Pull canonical `GF(2^8) ⊂ GF(2^64) ⊂ GF(2^128)` tower embedding from the field module:
        let tower = Gf8Tower::global();
        #[cfg(test)]
        let pts_u7: [F128; SUBSPACE_U7_LEN] = std::array::from_fn(|u| F128::new(tower.phi8[u], 0));
        #[cfg(test)]
        let inv_c_s = (1..SKIP_LANES)
            .fold(F128::ONE, |acc, u| acc.mul(pts_u7[u]))
            .inv()
            .expect("non-zero subspace derivative c_S");

        Self {
            coset_lde_bytes,
            tower,
            #[cfg(test)]
            pts_u7,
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
                F128::new(self.tower.phi8[b as usize], 0)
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
                    acc = acc.add(PrecompGf64::new(self.tower.phi8[b as usize]).mul_unred(on_s[k]));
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
        let table = &self.tower.conv64;
        let b = pack.to_le_bytes();
        ((table[0][b[0] as usize] ^ table[1][b[1] as usize])
            ^ (table[2][b[2] as usize] ^ table[3][b[3] as usize]))
            ^ ((table[4][b[4] as usize] ^ table[5][b[5] as usize])
                ^ (table[6][b[6] as usize] ^ table[7][b[7] as usize]))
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
pub(super) fn eval_half_portable(
    st: &SkipTables,
    a_words: &[u64; 64],
    b_words: &[u64; 64],
) -> [u64; SKIP_LANES] {
    let mut m_rows = [[0u8; SKIP_LANES]; 8];
    for m in 0..8usize {
        let sub = 8 * m;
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
            g ^= st.tower.conv64[m][m_rows[m][pt] as usize];
        }
        g
    })
}

// Each block contributes one weighted value per lane. Products are evaluated
// on the coset. C is accumulated on S and interpolated once after reduction.
pub(super) fn run_blocks(
    st: &SkipTables,
    [a, b, c]: [&[u64]; 3],
    weights: &[F128],
    blocks: std::ops::Range<usize>,
    product: impl Fn(&SkipTables, &[u64; 64], &[u64; 64]) -> [u64; SKIP_LANES],
    accumulate: impl Fn(&SkipTables, &[u64], F128, &mut [UnredAcc; SKIP_LANES]),
) -> ([F128; SKIP_LANES], [F128; SKIP_LANES]) {
    let a = a.as_chunks::<SKIP_LANES>().0;
    let b = b.as_chunks::<SKIP_LANES>().0;
    let mut ab_acc = [UnredAcc::default(); SKIP_LANES];
    let mut c_acc = [UnredAcc::default(); SKIP_LANES];
    for block in blocks {
        let weight = weights[block];
        let (lo, hi) = (weight.lo(), weight.hi());
        let base = block * BLOCK_PACKETS;
        let i = 2 * block;
        let ab0 = product(st, &a[i], &b[i]);
        let ab1 = product(st, &a[i + 1], &b[i + 1]);
        for k in 0..SKIP_LANES {
            ab_acc[k].mac_fixed(lo, hi, lo ^ hi, ab0[k], ab1[k]);
        }
        accumulate(st, &c[base..base + BLOCK_PACKETS], weight, &mut c_acc);
    }
    (ab_acc.map(UnredAcc::reduce), c_acc.map(UnredAcc::reduce))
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
            // Each successive pair of bytes translates the four groups
            // of sixteen points by XOR with the pair index.
            std::array::from_fn(|group| {
                let load = |i: usize| {
                    let bytes = &self.coset_lde_bytes[i % 2][b[i] as usize];
                    vld1q_u8(bytes.as_ptr().add(16 * (group ^ (i / 2))))
                };
                let x = veor3_u8(load(0), load(1), load(2));
                let y = veor3_u8(load(3), load(4), load(5));
                veor3_u8(x, y, veorq_u8(load(6), load(7)))
            })
        }
    }

    /// Two packet products per reduction. Keep the four groups in registers.
    #[inline(always)]
    unsafe fn pair(&self, a: &[u64; 64], b: &[u64; 64], k: usize) -> [uint8x16_t; 4] {
        unsafe {
            let lo = vld1q_u8(GF8_RED_LO_TBL.as_ptr());
            let hi = vld1q_u8(GF8_RED_HI_TBL.as_ptr());
            let ae = self.lde_word_neon(a[k]);
            let be = self.lde_word_neon(b[k]);
            let ao = self.lde_word_neon(a[k + 1]);
            let bo = self.lde_word_neon(b[k + 1]);
            std::array::from_fn(|r| {
                gf8x16_mul_pair(ae[r], be[r], ao[r], bo[r], lo, hi, vdupq_n_u8(15))
            })
        }
    }

    #[inline(always)]
    fn eval_half_neon(&self, a: &[u64; 64], b: &[u64; 64]) -> [u64; SKIP_LANES] {
        unsafe {
            let x2_lo = vld1q_u8(GF8_X2_LO_TBL.as_ptr());
            let x2_hi = vld1q_u8(GF8_X2_HI_TBL.as_ptr());
            let mask = vdupq_n_u8(0x0f);
            let mut regs = [[vdupq_n_u8(0); 8]; 4];
            for (m, base) in (0..SKIP_LANES).step_by(8).enumerate() {
                let mut acc = self.pair(a, b, base + 6);
                for i in (0..3).rev() {
                    let p = self.pair(a, b, base + 2 * i);
                    for r in 0..4 {
                        acc[r] = gf8_x2_horner(acc[r], p[r], x2_lo, x2_hi, mask);
                    }
                }
                for r in 0..4 {
                    regs[r][m] = acc[r];
                }
            }
            let mut out = [0; SKIP_LANES];
            for (group, dst) in regs.into_iter().zip(out.as_chunks_mut::<16>().0) {
                self.collapse_quarter_in_regs(group, dst);
            }
            out
        }
    }

    #[inline(always)]
    unsafe fn collapse_quarter_in_regs(&self, group: [uint8x16_t; 8], out: &mut [u64; 16]) {
        unsafe {
            let words =
                crate::field::linear::transpose_bytes(group.map(|v| vreinterpretq_u64_u8(v)));
            for (i, pair) in words.into_iter().enumerate() {
                out[i] = self.map_u64_to_gf64(vgetq_lane_u64::<0>(pair));
                out[i + 8] = self.map_u64_to_gf64(vgetq_lane_u64::<1>(pair));
            }
        }
    }
    #[inline(always)]
    fn accumulate_c(&self, c: &[u64], w: F128, acc: &mut [UnredAcc; SKIP_LANES]) {
        unsafe {
            let groups =
                crate::field::linear::transpose_bits::<8>(|i| F128::new(c[i], c[i + 64]).0);
            for (b, group) in groups.into_iter().enumerate() {
                let mut out = [0; 16];
                self.collapse_quarter_in_regs(group.map(|v| vreinterpretq_u8_u64(v)), &mut out);
                for j in 0..8 {
                    acc[8 * j + b].mac_fixed(w.lo(), w.hi(), w.lo() ^ w.hi(), out[j], out[8 + j]);
                }
            }
        }
    }
}

#[cfg(any(test, not(target_arch = "aarch64")))]
impl SkipTables {
    pub(super) fn accumulate_c_portable(
        &self,
        c: &[u64],
        w: F128,
        acc: &mut [UnredAcc; SKIP_LANES],
    ) {
        let half = |input: &[u64]| {
            let mut block: [u64; 64] = input.try_into().unwrap();
            crate::field::linear::transpose_64x64(&mut block);
            block.map(|x| self.map_u64_to_gf64(x))
        };
        let lo = half(&c[..64]);
        let hi = half(&c[64..]);
        for i in 0..64 {
            acc[i].mac_fixed(w.lo(), w.hi(), w.lo() ^ w.hi(), lo[i], hi[i]);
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
    #[cfg(target_arch = "aarch64")]
    let (product, accumulate) = (SkipTables::eval_half_neon, SkipTables::accumulate_c);
    #[cfg(not(target_arch = "aarch64"))]
    let (product, accumulate) = (eval_half_portable, SkipTables::accumulate_c_portable);
    let run = |range| run_blocks(tables, [a, b, c], eq_outer, range, product, accumulate);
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
