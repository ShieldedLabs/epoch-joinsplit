//! Interleave two batches of four independent subtrees. Load transposed
//! message words on demand so that the compression states can stay in registers.

use super::{
    CHUNK_END, CHUNK_START, Digest, F128, PARENT, hash_leaf_portable, hash_parent_portable,
};
use crate::compression::{
    IV,
    arm::{rounds4, rounds8},
};
use std::arch::aarch64::*;

#[repr(C, align(16))]
struct MsgBlock4([[u32; 4]; 16]);

#[inline(always)]
unsafe fn ld_m(mp: *const u32, idx: usize) -> uint32x4_t {
    unsafe { vld1q_u32(mp.add(idx * 4)) }
}

#[inline(always)]
unsafe fn iv_regs() -> [uint32x4_t; 8] {
    unsafe { std::array::from_fn(|j| vdupq_n_u32(IV[j])) }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn compress8(
    cva: &mut [uint32x4_t; 8],
    ma_blk: &MsgBlock4,
    cnta_lo: uint32x4_t,
    cnta_hi: uint32x4_t,
    cvb: &mut [uint32x4_t; 8],
    mb_blk: &MsgBlock4,
    cntb_lo: uint32x4_t,
    cntb_hi: uint32x4_t,
    block_len: u32,
    flags: u32,
) {
    unsafe {
        let ma = ma_blk.0.as_ptr().cast::<u32>();
        let mb = mb_blk.0.as_ptr().cast::<u32>();
        let iv0 = vdupq_n_u32(IV[0]);
        let iv1 = vdupq_n_u32(IV[1]);
        let iv2 = vdupq_n_u32(IV[2]);
        let iv3 = vdupq_n_u32(IV[3]);
        let bl = vdupq_n_u32(block_len);
        let fl = vdupq_n_u32(flags);

        let mut sa = [
            cva[0], cva[1], cva[2], cva[3], cva[4], cva[5], cva[6], cva[7], iv0, iv1, iv2, iv3,
            cnta_lo, cnta_hi, bl, fl,
        ];
        let mut sb = [
            cvb[0], cvb[1], cvb[2], cvb[3], cvb[4], cvb[5], cvb[6], cvb[7], iv0, iv1, iv2, iv3,
            cntb_lo, cntb_hi, bl, fl,
        ];

        rounds8(&mut sa, &mut sb, |i| ld_m(ma, i), |i| ld_m(mb, i));

        for i in 0..8 {
            cva[i] = veorq_u32(sa[i], sa[i + 8]);
            cvb[i] = veorq_u32(sb[i], sb[i + 8]);
        }
    }
}

#[inline(always)]
unsafe fn compress4(
    cv: &[uint32x4_t; 8],
    m: &[uint32x4_t; 16],
    cnt_lo: uint32x4_t,
    cnt_hi: uint32x4_t,
    block_len: u32,
    flags: u32,
) -> [uint32x4_t; 8] {
    unsafe {
        let mut s = [
            cv[0],
            cv[1],
            cv[2],
            cv[3],
            cv[4],
            cv[5],
            cv[6],
            cv[7],
            vdupq_n_u32(IV[0]),
            vdupq_n_u32(IV[1]),
            vdupq_n_u32(IV[2]),
            vdupq_n_u32(IV[3]),
            cnt_lo,
            cnt_hi,
            vdupq_n_u32(block_len),
            vdupq_n_u32(flags),
        ];
        rounds4(&mut s, |i| m[i]);
        std::array::from_fn(|i| veorq_u32(s[i], s[i + 8]))
    }
}

#[inline(always)]
unsafe fn transpose_4x4(
    r0: uint32x4_t,
    r1: uint32x4_t,
    r2: uint32x4_t,
    r3: uint32x4_t,
) -> [uint32x4_t; 4] {
    unsafe {
        let t0 = vtrn1q_u32(r0, r1);
        let t1 = vtrn2q_u32(r0, r1);
        let t2 = vtrn1q_u32(r2, r3);
        let t3 = vtrn2q_u32(r2, r3);
        [
            vreinterpretq_u32_u64(vtrn1q_u64(
                vreinterpretq_u64_u32(t0),
                vreinterpretq_u64_u32(t2),
            )),
            vreinterpretq_u32_u64(vtrn1q_u64(
                vreinterpretq_u64_u32(t1),
                vreinterpretq_u64_u32(t3),
            )),
            vreinterpretq_u32_u64(vtrn2q_u64(
                vreinterpretq_u64_u32(t0),
                vreinterpretq_u64_u32(t2),
            )),
            vreinterpretq_u32_u64(vtrn2q_u64(
                vreinterpretq_u64_u32(t1),
                vreinterpretq_u64_u32(t3),
            )),
        ]
    }
}

#[inline(always)]
unsafe fn load_block4_transposed(
    p0: *const u32,
    p1: *const u32,
    p2: *const u32,
    p3: *const u32,
) -> [uint32x4_t; 16] {
    unsafe {
        let [m0, m1, m2, m3] =
            transpose_4x4(vld1q_u32(p0), vld1q_u32(p1), vld1q_u32(p2), vld1q_u32(p3));
        let [m4, m5, m6, m7] = transpose_4x4(
            vld1q_u32(p0.add(4)),
            vld1q_u32(p1.add(4)),
            vld1q_u32(p2.add(4)),
            vld1q_u32(p3.add(4)),
        );
        let [m8, m9, m10, m11] = transpose_4x4(
            vld1q_u32(p0.add(8)),
            vld1q_u32(p1.add(8)),
            vld1q_u32(p2.add(8)),
            vld1q_u32(p3.add(8)),
        );
        let [m12, m13, m14, m15] = transpose_4x4(
            vld1q_u32(p0.add(12)),
            vld1q_u32(p1.add(12)),
            vld1q_u32(p2.add(12)),
            vld1q_u32(p3.add(12)),
        );
        [
            m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15,
        ]
    }
}

#[inline(always)]
unsafe fn store_block4_transposed(
    p0: *const u32,
    p1: *const u32,
    p2: *const u32,
    p3: *const u32,
    dst: &mut MsgBlock4,
) {
    unsafe {
        let dp = dst.0.as_mut_ptr().cast::<u32>();
        for g in 0..4 {
            let off = g * 4;
            let t = transpose_4x4(
                vld1q_u32(p0.add(off)),
                vld1q_u32(p1.add(off)),
                vld1q_u32(p2.add(off)),
                vld1q_u32(p3.add(off)),
            );
            vst1q_u32(dp.add(off * 4), t[0]);
            vst1q_u32(dp.add(off * 4 + 4), t[1]);
            vst1q_u32(dp.add(off * 4 + 8), t[2]);
            vst1q_u32(dp.add(off * 4 + 12), t[3]);
        }
    }
}

#[inline(always)]
unsafe fn store_cv4(cv: &[uint32x4_t; 8], out: &mut [Digest]) {
    unsafe {
        let a = transpose_4x4(cv[0], cv[1], cv[2], cv[3]);
        let b = transpose_4x4(cv[4], cv[5], cv[6], cv[7]);
        for lane in 0..4 {
            let dst = out[lane].as_mut_ptr().cast::<u32>();
            vst1q_u32(dst, a[lane]);
            vst1q_u32(dst.add(4), b[lane]);
        }
    }
}

#[inline(always)]
unsafe fn pack_pairs_to_msg(cv_a: &[uint32x4_t; 8], cv_b: &[uint32x4_t; 8], dst: &mut MsgBlock4) {
    unsafe {
        let dp = dst.0.as_mut_ptr().cast::<u32>();
        for k in 0..8 {
            vst1q_u32(dp.add(k * 4), vuzp1q_u32(cv_a[k], cv_b[k]));
            vst1q_u32(dp.add((k + 8) * 4), vuzp2q_u32(cv_a[k], cv_b[k]));
        }
    }
}

#[inline(always)]
unsafe fn pack_pairs_in_regs(cv_a: &[uint32x4_t; 8], cv_b: &[uint32x4_t; 8]) -> [uint32x4_t; 16] {
    unsafe {
        [
            vuzp1q_u32(cv_a[0], cv_b[0]),
            vuzp1q_u32(cv_a[1], cv_b[1]),
            vuzp1q_u32(cv_a[2], cv_b[2]),
            vuzp1q_u32(cv_a[3], cv_b[3]),
            vuzp1q_u32(cv_a[4], cv_b[4]),
            vuzp1q_u32(cv_a[5], cv_b[5]),
            vuzp1q_u32(cv_a[6], cv_b[6]),
            vuzp1q_u32(cv_a[7], cv_b[7]),
            vuzp2q_u32(cv_a[0], cv_b[0]),
            vuzp2q_u32(cv_a[1], cv_b[1]),
            vuzp2q_u32(cv_a[2], cv_b[2]),
            vuzp2q_u32(cv_a[3], cv_b[3]),
            vuzp2q_u32(cv_a[4], cv_b[4]),
            vuzp2q_u32(cv_a[5], cv_b[5]),
            vuzp2q_u32(cv_a[6], cv_b[6]),
            vuzp2q_u32(cv_a[7], cv_b[7]),
        ]
    }
}

#[inline(always)]
unsafe fn counter_vec4(stage_id: u16, pos0: u64) -> (uint32x4_t, uint32x4_t) {
    unsafe {
        let c0 = ((stage_id as u64) << 48) | pos0;
        let lo = [c0 as u32, (c0 + 1) as u32, (c0 + 2) as u32, (c0 + 3) as u32];
        let hi = [
            (c0 >> 32) as u32,
            ((c0 + 1) >> 32) as u32,
            ((c0 + 2) >> 32) as u32,
            ((c0 + 3) >> 32) as u32,
        ];
        (vld1q_u32(lo.as_ptr()), vld1q_u32(hi.as_ptr()))
    }
}

#[inline(always)]
unsafe fn hash_8leaves_regs(
    stage_id: u16,
    pos0: u64,
    num_blocks: usize,
    row_u32s: usize,
    pa0: *const u32,
    ma: &mut MsgBlock4,
    mb: &mut MsgBlock4,
    prior: Option<&[F128]>,
    last: bool,
) -> ([uint32x4_t; 8], [uint32x4_t; 8]) {
    unsafe {
        let (cnta_lo, cnta_hi) = counter_vec4(stage_id, pos0);
        let (cntb_lo, cntb_hi) = counter_vec4(stage_id, pos0 + 4);

        let pa1 = pa0.add(row_u32s);
        let pa2 = pa1.add(row_u32s);
        let pa3 = pa2.add(row_u32s);
        let pb0 = pa3.add(row_u32s);
        let pb1 = pb0.add(row_u32s);
        let pb2 = pb1.add(row_u32s);
        let pb3 = pb2.add(row_u32s);

        let init = |offset: usize| match prior {
            None => iv_regs(),
            Some(cv) => std::array::from_fn(|i| vreinterpretq_u32_u64(cv[offset + i].0)),
        };
        let mut cva = init(0);
        let mut cvb = init(8);
        for b in 0..num_blocks {
            let b_off = b * 16;
            store_block4_transposed(
                pa0.add(b_off),
                pa1.add(b_off),
                pa2.add(b_off),
                pa3.add(b_off),
                ma,
            );
            store_block4_transposed(
                pb0.add(b_off),
                pb1.add(b_off),
                pb2.add(b_off),
                pb3.add(b_off),
                mb,
            );
            let mut flags = 0u32;
            if b == 0 && prior.is_none() {
                flags |= CHUNK_START;
            }
            if b + 1 == num_blocks && last {
                flags |= CHUNK_END;
            }
            compress8(
                &mut cva, ma, cnta_lo, cnta_hi, &mut cvb, mb, cntb_lo, cntb_hi, 64, flags,
            );
        }
        (cva, cvb)
    }
}

pub unsafe fn hash_leaves_neon(
    stage_id: u16,
    start_pos: u64,
    width: usize,
    rows: &[F128],
    out: &mut [Digest],
) {
    unsafe {
        let num_leaves = out.len();
        if width == 0 || width > 64 || (width % 4 != 0) {
            for (i, d) in out.iter_mut().enumerate() {
                *d = hash_leaf_portable(
                    stage_id,
                    start_pos + i as u64,
                    &rows[i * width..(i + 1) * width],
                );
            }
            return;
        }
        let num_blocks = width / 4;
        let row_u32s = width * 4;
        let base_ptr = rows.as_ptr().cast::<u32>();
        let mut ma = MsgBlock4([[0; 4]; 16]);
        let mut mb = MsgBlock4([[0; 4]; 16]);

        let mut i = 0usize;
        while i + 8 <= num_leaves {
            let (cva, cvb) = hash_8leaves_regs(
                stage_id,
                start_pos + i as u64,
                num_blocks,
                row_u32s,
                base_ptr.add(i * row_u32s),
                &mut ma,
                &mut mb,
                None,
                true,
            );
            store_cv4(&cva, &mut out[i..i + 4]);
            store_cv4(&cvb, &mut out[i + 4..i + 8]);
            i += 8;
        }
        while i < num_leaves {
            out[i] = hash_leaf_portable(
                stage_id,
                start_pos + i as u64,
                &rows[i * width..(i + 1) * width],
            );
            i += 1;
        }
    }
}

pub unsafe fn hash_level_neon(children: &[Digest], parents: &mut [Digest]) {
    unsafe {
        assert_eq!(children.len(), 2 * parents.len());
        let n_par = parents.len();
        let zero = vdupq_n_u32(0);
        let cptr = children.as_ptr().cast::<u32>();
        let mut ma = MsgBlock4([[0; 4]; 16]);
        let mut mb = MsgBlock4([[0; 4]; 16]);

        let mut i = 0usize;
        while i + 8 <= n_par {
            let pa0 = cptr.add(16 * i);
            let pb0 = pa0.add(64);
            store_block4_transposed(pa0, pa0.add(16), pa0.add(32), pa0.add(48), &mut ma);
            store_block4_transposed(pb0, pb0.add(16), pb0.add(32), pb0.add(48), &mut mb);
            let mut cva = iv_regs();
            let mut cvb = iv_regs();
            compress8(
                &mut cva, &ma, zero, zero, &mut cvb, &mb, zero, zero, 64, PARENT,
            );
            store_cv4(&cva, &mut parents[i..i + 4]);
            store_cv4(&cvb, &mut parents[i + 4..i + 8]);
            i += 8;
        }
        while i + 4 <= n_par {
            let p0 = cptr.add(16 * i);
            let m = load_block4_transposed(p0, p0.add(16), p0.add(32), p0.add(48));
            let cv = compress4(&iv_regs(), &m, zero, zero, 64, PARENT);
            store_cv4(&cv, &mut parents[i..i + 4]);
            i += 4;
        }
        while i < n_par {
            parents[i] = hash_parent_portable(&children[2 * i], &children[2 * i + 1]);
            i += 1;
        }
    }
}

// Each emitted block is contiguous in leaf order. The caller supplies a
// power-of-two number of whole subtrees and at least 64 leaves in total.
pub(super) unsafe fn reduce_encoded_blocks(
    stage_id: u16,
    width: usize,
    sub_log: usize,
    total_leaves: usize,
    out_caps: &mut [Digest],
    chained: Option<(u64, &[F128])>,
    produce: impl FnOnce(&mut dyn FnMut(u64, &[F128])),
) {
    unsafe {
        let num_blocks = width / 4;
        let row_u32s = width * 4;
        let prior = |pos: u64| chained.map(|(first, cv)| &cv[(pos - first) as usize * 2..]);
        let zero = vdupq_n_u32(0);
        let mut ma = MsgBlock4([[0; 4]; 16]);
        let mut mb = MsgBlock4([[0; 4]; 16]);
        let mut m_l1_a = MsgBlock4([[0; 4]; 16]);
        let mut m_l1_b = MsgBlock4([[0; 4]; 16]);
        let mut cv_buf = [std::mem::MaybeUninit::<[uint32x4_t; 8]>::uninit(); 128];

        let chunk_leaves = total_leaves.min(1024);
        let chunk_subs = chunk_leaves >> sub_log;
        let mut fill_leaves = 0usize;
        let mut sub_off = 0usize;

        produce(&mut |first, blk| {
            let b_rows = blk.len() / width;
            debug_assert!(b_rows >= 16 && (b_rows & 15) == 0);
            let blk_ptr = blk.as_ptr().cast::<u32>();
            let mut r = 0usize;
            while r < b_rows {
                let step_leaves = (b_rows - r).min(chunk_leaves - fill_leaves);
                let groups16 = step_leaves >> 4;
                let cv_base = fill_leaves >> 3;
                for g in 0..groups16 {
                    let local_r = r + (g << 4);
                    let global_pos = first + local_r as u64;
                    let (cv0, cv1) = hash_8leaves_regs(
                        stage_id,
                        global_pos,
                        num_blocks,
                        row_u32s,
                        blk_ptr.add(local_r * row_u32s),
                        &mut ma,
                        &mut mb,
                        prior(global_pos),
                        true,
                    );
                    pack_pairs_to_msg(&cv0, &cv1, &mut m_l1_a);

                    let (cv2, cv3) = hash_8leaves_regs(
                        stage_id,
                        global_pos + 8,
                        num_blocks,
                        row_u32s,
                        blk_ptr.add((local_r + 8) * row_u32s),
                        &mut ma,
                        &mut mb,
                        prior(global_pos + 8),
                        true,
                    );
                    pack_pairs_to_msg(&cv2, &cv3, &mut m_l1_b);

                    let mut cv_l1_a = iv_regs();
                    let mut cv_l1_b = iv_regs();
                    compress8(
                        &mut cv_l1_a,
                        &m_l1_a,
                        zero,
                        zero,
                        &mut cv_l1_b,
                        &m_l1_b,
                        zero,
                        zero,
                        64,
                        PARENT,
                    );
                    cv_buf[cv_base + 2 * g].write(cv_l1_a);
                    cv_buf[cv_base + 2 * g + 1].write(cv_l1_b);
                }

                fill_leaves += step_leaves;
                r += step_leaves;

                if fill_leaves == chunk_leaves {
                    let mut cur_nodes = chunk_leaves >> 1;
                    for _lvl in 2..=sub_log {
                        let next_nodes = cur_nodes >> 1;
                        if next_nodes >= 8 {
                            let pairs8 = next_nodes >> 3;
                            for p in 0..pairs8 {
                                pack_pairs_to_msg(
                                    cv_buf[4 * p].assume_init_ref(),
                                    cv_buf[4 * p + 1].assume_init_ref(),
                                    &mut ma,
                                );
                                pack_pairs_to_msg(
                                    cv_buf[4 * p + 2].assume_init_ref(),
                                    cv_buf[4 * p + 3].assume_init_ref(),
                                    &mut mb,
                                );
                                let mut cva = iv_regs();
                                let mut cvb = iv_regs();
                                compress8(
                                    &mut cva, &ma, zero, zero, &mut cvb, &mb, zero, zero, 64,
                                    PARENT,
                                );
                                cv_buf[2 * p].write(cva);
                                cv_buf[2 * p + 1].write(cvb);
                            }
                        } else if next_nodes == 4 {
                            let m = pack_pairs_in_regs(
                                cv_buf[0].assume_init_ref(),
                                cv_buf[1].assume_init_ref(),
                            );
                            cv_buf[0].write(compress4(&iv_regs(), &m, zero, zero, 64, PARENT));
                        } else {
                            break;
                        }
                        cur_nodes = next_nodes;
                    }

                    if cur_nodes == chunk_subs && chunk_subs >= 4 {
                        for s in 0..(chunk_subs >> 2) {
                            store_cv4(
                                cv_buf[s].assume_init_ref(),
                                &mut out_caps[sub_off + 4 * s..sub_off + 4 * s + 4],
                            );
                        }
                    } else {
                        let mut tmp = [[0u8; 32]; 4];
                        store_cv4(cv_buf[0].assume_init_ref(), &mut tmp);
                        if chunk_subs == 2 {
                            out_caps[sub_off] = hash_parent_portable(&tmp[0], &tmp[1]);
                            out_caps[sub_off + 1] = hash_parent_portable(&tmp[2], &tmp[3]);
                        } else {
                            let p0 = hash_parent_portable(&tmp[0], &tmp[1]);
                            let p1 = hash_parent_portable(&tmp[2], &tmp[3]);
                            out_caps[sub_off] = hash_parent_portable(&p0, &p1);
                        }
                    }

                    sub_off += chunk_subs;
                    fill_leaves = 0;
                }
            }
        });
        debug_assert_eq!(fill_leaves, 0);
        debug_assert_eq!(sub_off, out_caps.len());
    }
}

/// 4-subtree lockstep sibling builder for sparse openings (`100%` `compress8` across all levels
/// `0 .. sub_log`, `0` `AoS` reloads, `0` `compress4`/scalar calls, and skips `L_{sub_log}` root!).
pub unsafe fn hash_4subtrees_siblings_neon(
    stage_id: u16,
    sub_log: usize,
    width: usize,
    sub_ids: &[usize],
    grp_evals: &[F128],
    sib_stride: usize,
    out_sibs: &mut [Digest],
) -> bool {
    unsafe {
        if sub_ids.len() != 4
            || !(3..=8).contains(&sub_log)
            || width == 0
            || width > 64
            || (width % 4 != 0)
        {
            return false;
        }
        let sub_rows = 1usize << sub_log;
        let num_blocks = width / 4;
        let row_u32s = width * 4;
        let sub_u32s = sub_rows * row_u32s;
        let base_ptr = grp_evals.as_ptr().cast::<u32>();
        let zero = vdupq_n_u32(0);
        let mut ma = MsgBlock4([[0; 4]; 16]);
        let mut mb = MsgBlock4([[0; 4]; 16]);
        let mut cv_cur = [[std::mem::MaybeUninit::<[uint32x4_t; 8]>::uninit(); 64]; 4];

        // Level 0 (`sub_rows >= 8` leaves per subtree):
        for bi in 0..4 {
            let pos_base = (sub_ids[bi] << sub_log) as u64;
            let sub_ptr = base_ptr.add(bi * sub_u32s);
            let out_l0 = &mut out_sibs[bi * sib_stride..bi * sib_stride + sub_rows];
            let mut r = 0usize;
            while r < sub_rows {
                let (cva, cvb) = hash_8leaves_regs(
                    stage_id,
                    pos_base + r as u64,
                    num_blocks,
                    row_u32s,
                    sub_ptr.add(r * row_u32s),
                    &mut ma,
                    &mut mb,
                    None,
                    true,
                );
                store_cv4(&cva, &mut out_l0[r..r + 4]);
                store_cv4(&cvb, &mut out_l0[r + 4..r + 8]);
                cv_cur[bi][r >> 2].write(cva);
                cv_cur[bi][(r >> 2) + 1].write(cvb);
                r += 8;
            }
        }

        // Levels `1 .. sub_log` (`nodes` in `{sub_rows/2 .. 2}`, skipping `L_{sub_log}` root!):
        for lvl in 1..sub_log {
            let nodes = sub_rows >> lvl;
            let lvl_off = (1usize << (sub_log + 1)) - (1usize << (sub_log + 1 - lvl));
            if nodes >= 8 {
                let pairs8 = nodes >> 3;
                for bi in 0..4 {
                    let out_lvl =
                        &mut out_sibs[bi * sib_stride + lvl_off..bi * sib_stride + lvl_off + nodes];
                    for p in 0..pairs8 {
                        pack_pairs_to_msg(
                            cv_cur[bi][4 * p].assume_init_ref(),
                            cv_cur[bi][4 * p + 1].assume_init_ref(),
                            &mut ma,
                        );
                        pack_pairs_to_msg(
                            cv_cur[bi][4 * p + 2].assume_init_ref(),
                            cv_cur[bi][4 * p + 3].assume_init_ref(),
                            &mut mb,
                        );
                        let mut cva = iv_regs();
                        let mut cvb = iv_regs();
                        compress8(
                            &mut cva, &ma, zero, zero, &mut cvb, &mb, zero, zero, 64, PARENT,
                        );
                        store_cv4(&cva, &mut out_lvl[8 * p..8 * p + 4]);
                        store_cv4(&cvb, &mut out_lvl[8 * p + 4..8 * p + 8]);
                        cv_cur[bi][2 * p].write(cva);
                        cv_cur[bi][2 * p + 1].write(cvb);
                    }
                }
            } else if nodes == 4 {
                for pair in [0usize, 2usize] {
                    pack_pairs_to_msg(
                        cv_cur[pair][0].assume_init_ref(),
                        cv_cur[pair][1].assume_init_ref(),
                        &mut ma,
                    );
                    pack_pairs_to_msg(
                        cv_cur[pair + 1][0].assume_init_ref(),
                        cv_cur[pair + 1][1].assume_init_ref(),
                        &mut mb,
                    );
                    let mut cva = iv_regs();
                    let mut cvb = iv_regs();
                    compress8(
                        &mut cva, &ma, zero, zero, &mut cvb, &mb, zero, zero, 64, PARENT,
                    );
                    store_cv4(
                        &cva,
                        &mut out_sibs[pair * sib_stride + lvl_off..pair * sib_stride + lvl_off + 4],
                    );
                    store_cv4(
                        &cvb,
                        &mut out_sibs[(pair + 1) * sib_stride + lvl_off
                            ..(pair + 1) * sib_stride + lvl_off + 4],
                    );
                    cv_cur[pair][0].write(cva);
                    cv_cur[pair + 1][0].write(cvb);
                }
            } else {
                debug_assert_eq!(nodes, 2);
                pack_pairs_to_msg(
                    cv_cur[0][0].assume_init_ref(),
                    cv_cur[1][0].assume_init_ref(),
                    &mut ma,
                );
                pack_pairs_to_msg(
                    cv_cur[2][0].assume_init_ref(),
                    cv_cur[3][0].assume_init_ref(),
                    &mut mb,
                );
                let mut cva = iv_regs();
                let mut cvb = iv_regs();
                compress8(
                    &mut cva, &ma, zero, zero, &mut cvb, &mb, zero, zero, 64, PARENT,
                );
                let mut tmp01 = [[0u8; 32]; 4];
                let mut tmp23 = [[0u8; 32]; 4];
                store_cv4(&cva, &mut tmp01);
                store_cv4(&cvb, &mut tmp23);
                out_sibs[lvl_off..lvl_off + 2].copy_from_slice(&tmp01[0..2]);
                out_sibs[sib_stride + lvl_off..sib_stride + lvl_off + 2]
                    .copy_from_slice(&tmp01[2..4]);
                out_sibs[2 * sib_stride + lvl_off..2 * sib_stride + lvl_off + 2]
                    .copy_from_slice(&tmp23[0..2]);
                out_sibs[3 * sib_stride + lvl_off..3 * sib_stride + lvl_off + 2]
                    .copy_from_slice(&tmp23[2..4]);
            }
        }
        true
    }
}
