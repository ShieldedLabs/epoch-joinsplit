module
public import Rust.Arithmetic

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result
open epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated
set_option maxHeartbeats 2000000

def prod (a b : Lane) : V := BitVec.ofNat 128 (clmulNat a.toNat b.toNat)

theorem prod_nat (a b : Lane) : (prod a b).toNat = clmulNat a.toNat b.toNat := by
  exact Nat.mod_eq_of_lt (product_bound a.isLt b.isLt (by decide))

private theorem low_nat (x : V) : (low x).toNat = x.toNat % 2^64 := by
  simp [low]

private theorem high_nat (x : V) : (high x).toNat = x.toNat / 2^64 := by
  have h := x.isLt
  rw [high,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]

/-- The other seven index bytes in each lane all select table byte zero.
Check the complete result of each possible lookup against the second fold. -/
private theorem table (x : Lane) :
    (tableLane DIRECT_SPILL_TBL.bv (x >>> 60)).toNat =
      clmulNat (clmulNat x.toNat 27 / 2^64) 27 % 2^64 := by
  rw [spill, ← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight]
  have small : (x >>> 60).toNat < 16 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := x.isLt
    omega
  generalize x >>> 60 = n at *
  rw [show n = BitVec.ofNat 64 n.toNat by simp]
  generalize n.toNat = k at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),DIRECT_SPILL_TBL]
  interval_cases k <;> decide

private def foldLane (x : V) : Lane :=
  low x ^^^ low (prod (high x) 27) ^^^ tableLane DIRECT_SPILL_TBL.bv (high x >>> 60)

private theorem fold_eq (x : V) : evalWord (foldLane x).toNat = evalWord x.toNat := by
  rw [foldLane,BitVec.toNat_xor,BitVec.toNat_xor,low_nat,low_nat,prod_nat,table,high_nat]
  exact Arithmetic.reduce _ x.isLt

theorem lo_pair (a b : Lane) : low (b ++ a) = a := BitVec.extractLsb'_append_eq_right
theorem hi_pair (a b : Lane) : high (b ++ a) = b := BitVec.extractLsb'_append_eq_left
private theorem xor_pair (a b c d : Lane) :
    (b ++ a) ^^^ (d ++ c) = (b ^^^ d) ++ (a ^^^ c) := BitVec.xor_append

/-- The three terms can be XORed in either order, allowing a caller to
fuse a base value into the sum before the first fold is ready. -/
theorem terms_eq (x y : V) :
    monbijou_terms (Aeneas.Std.Array.make 2#usize [x,y]) DIRECT_SPILL_TBL.bv
      ⦃ t => LaneCodec.bits.symm (t.1 ^^^ t.2.1 ^^^ t.2.2) =
        pair (evalWord x.toNat) (evalWord y.toNat) ⦄ := by
  unfold monbijou_terms MONBIJOU_POLY_HI
  simp [Aeneas.Std.Array.index_usize,Aeneas.Std.Array.make]
  simp [vreinterpretq_p64_p128,vmull_high_p64,vmull_p64,vreinterpretq_u64_p128,
    vreinterpretq_u64_p64,vzip1q_u64,vzip2q_u64,vshrq_n_u64,vreinterpretq_u8_u64,
    vqtbl1q_u8,vreinterpretq_u64_u8,lanes,
    lo_pair,hi_pair]
  step
  have h : high i.bv = 27 := by
    apply BitVec.eq_of_toNat_eq
    rw [high_nat]
    change i.val / 2^64 = 27
    rw [i_post,show U128.size = 2^128 by scalar_tac]
    rfl
  rw [h,xor_pair,xor_pair,pack]
  exact congrArg₂ pair (fold_eq x) (fold_eq y)

/-- The two input polynomials may occupy every bit. The output lanes are
their residues in order, using the same encoding as commitment leaves. -/
theorem reduce_pair (x y : V) :
    fast_monbijou_reduce_neon (Aeneas.Std.Array.make 2#usize [x,y]) DIRECT_SPILL_TBL.bv
      ⦃ out => LaneCodec.bits.symm out = pair (evalWord x.toNat) (evalWord y.toNat) ⦄ := by
  simp only [fast_monbijou_reduce_neon,veor3q_u64,vreinterpretq_p64_u64]
  step with terms_eq
  assumption

/-- The carry vector contributes exactly bit 63 of the low lane at bit 64. -/
theorem shift (x : V) :
    lanes (· <<< 1) x ^^^ (low (lanes (· >>> 63) x) ++ (0 : Lane)) = x <<< 1 := by
  unfold lanes
  rw [lo_pair]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_append (n := 64) (m := 64),
    BitVec.getLsbD_append (n := 64) (m := 64)]
  rcases lt_trichotomy i 64 with lt | rfl | gt
  · simp [low,lt,hi]
    rfl
  · simp [low,high]
  · simp [low,high,hi,
      show ¬ i < 64 by omega,show i - 64 < 64 by omega,show i - 64 ≠ 0 by omega,
      show 64 + (i - 64 - 1) = i - 1 by omega,
      show ¬ 63 + (i - 64) < 64 by omega,show i ≠ 0 by omega]
    rfl

private theorem shifted (a b : Lane) :
    evalWord ((prod a b) <<< 1).toNat = evalWord a.toNat * evalWord b.toNat * monbijouX64 := by
  have fit : clmulNat a.toNat b.toNat <<< 1 < 2^128 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right (carry_bound a.isLt b.isLt) (by decide)
  rw [BitVec.toNat_shiftLeft,prod_nat,Nat.mod_eq_of_lt fit,eval_shift,pow_one,eval_product]

private theorem unpack (x : V) :
    LaneCodec.bits.symm x = pair (evalWord (low x).toNat) (evalWord (high x).toNat) := by
  rw [← pack, show high x ++ low x = x from
    BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)]

theorem repr (a : F128) :
    pair (evalWord (low (LaneCodec.bits a)).toNat) (evalWord (high (LaneCodec.bits a)).toNat) = a :=
  (unpack (LaneCodec.bits a)).symm.trans (LaneCodec.bits.symm_apply_apply a)

theorem xor_eq (x y : F128) : F128.xor x y = ok (x+y) := by
  simp [F128.xor,F128.to_neon,vaddq_p64,F128.from_neon]
  rw [unpack]
  have lo (a b : V) : low (a ^^^ b) = low a ^^^ low b := BitVec.extractLsb'_xor
  have hi (a b : V) : high (a ^^^ b) = high a ^^^ high b := BitVec.extractLsb'_xor
  rw [lo,hi,BitVec.toNat_xor,BitVec.toNat_xor,eval_xor,eval_xor]
  exact Eq.trans (by simp only [pair,map_add,add_mul]; ring)
    (congrArg₂ (· + ·) (repr x) (repr y))

/-- The four PMULL products form the two coefficients modulo Y² + XY + 1.
Both coefficients are reduced together by the extracted NEON kernel. -/
@[step] theorem tower_mul (x y : F128) :
    F128.mul x y ⦃ out => out = x*y ⦄ := by
  simp [F128.mul,F128.to_neon,F128.from_neon,vreinterpretq_u8_p128,vextq_p64,
    vgetq_lane_p64,vmull_p64,vmull_high_p64,vreinterpretq_p64_p128,
    vaddq_p64,vreinterpretq_u64_p64,vdupq_n_u64,vshrq_n_u64,vextq_u64,
    vshlq_n_u64,veorq_u64,vreinterpretq_p64_u64,veor3q_u64,Neon.ext,lo_pair,hi_pair]

  rw [show high (BitVec.ofNat 128 0) = 0 by rfl,shift]
  step with reduce_pair
  rw [pxt_post]
  let a := low (LaneCodec.bits x)
  let b := high (LaneCodec.bits x)
  let c := low (LaneCodec.bits y)
  let d := high (LaneCodec.bits y)
  change pair (evalWord (prod a c ^^^ prod b d).toNat)
    (evalWord (prod a d ^^^ prod b c ^^^ (prod b d <<< 1)).toNat) = x*y
  simp only [BitVec.toNat_xor,eval_xor,shifted,prod_nat,eval_product,pair_mul]
  exact congrArg₂ (· * ·) (repr x) (repr y)

end Ironwood.Verifier.Rust.Native
