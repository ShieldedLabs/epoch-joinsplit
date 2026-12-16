module
public import Rust.Leaf.Funs
public import Ironwood.Verifier.Arithmetic

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic
open scoped Classical
set_option maxHeartbeats 2000000

theorem new_eq (lo hi : U64) : F128.new lo hi = ok (LaneCodec.bits.symm (hi.bv ++ lo.bv)) := by
  simp [F128.new,core.intrinsics.transmute,Aeneas.Std.Array.make]
  rfl

def word (x : U64) := evalWord x.val

private theorem fits64 (x : U64) : x.val < 2^64 := x.bv.isLt

private theorem zero_iff (x : U64) : word x = 0 ↔ x = 0#u64 := by
  constructor
  · intro h
    have e : gf64FromU64 (UInt64.ofBitVec x.bv) = gf64FromU64 0 := h.trans gf64FromU64_zero.symm
    exact UScalar.eq_of_val_eq (congrArg UInt64.toNat (gf64FromU64_injective e))
  · rintro rfl; exact gf64FromU64_zero

/-- After i iterations the accumulator contains exactly the contributions
from the low i bits of the multiplier. -/
theorem portable (a b : U64) :
    clmul64_portable a b ⦃ x => x.val = clmulNat a.val b.val ⦄ := by
  unfold clmul64_portable clmul64_portable_loop
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => p.2.val ≤ 64 ∧ p.1.val = clmulAux a.val b.val p.2.val)
  · rintro ⟨r,i⟩ ⟨le,acc⟩
    dsimp only at le acc
    simp only [clmul64_portable_loop.body]
    split
    · step
      step
      have bit : (i2 != 0#u64) = true ↔ b.val.testBit i.val = true := by
        simp only [bne_iff_ne,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
        have z : i2 = 0#u64 ↔ i2.val = 0 :=
          ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
        simp only [ne_eq,z,i2_post,UScalar.val_and]
        change ¬ (i1.val &&& 1) = 0 ↔ _
        rw [Nat.and_one_is_mod,i1_post,Nat.shiftRight_eq_div_pow]
        omega
      split
      · rename_i active
        step*
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        have bound : a.val <<< i.val < 2^128 := by
          rw [Nat.shiftLeft_eq]
          apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (fits64 a) (Nat.two_pow_pos i.val))
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        rw [UScalar.val_xor,acc,x_post,i3_post,clmulAux,ite_eq_left (bit.mp active),Nat.xor_comm]
        rename_i _ _ cast _
        rw [cast,U64.cast_U128_val_eq,show U128.size = 2^128 by scalar_tac,Nat.mod_eq_of_lt bound]
      · rename_i inactive
        step*
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [i3_post,clmulAux,ite_eq_right (mt bit.mpr inactive),Nat.zero_xor,acc]
    · rename_i ge
      have e : i.val = 64 := by scalar_tac
      rw [e,full_product _ (fits64 b)] at acc
      simpa using acc
  · simp [clmulAux]

/-- The extracted wrapper calls either the portable loop or ARM PMULL. -/
@[step] theorem clmul (a b : U64) :
    clmul64 a b ⦃ x => x.val = clmulNat a.val b.val ⦄ := by
  have arm : core.core_arch.aarch64.neon.generated.vmull_p64 a b
      ⦃ x => x.val = clmulNat a.val b.val ⦄ := by
    simp only [core.core_arch.aarch64.neon.generated.vmull_p64,WP.spec_ok]
    exact Nat.mod_eq_of_lt (product_bound (fits64 a) (fits64 b) (by decide))
  unfold clmul64
  solve_by_elim only [portable, arm]

theorem reduce_eq (u : U128) :
    reduce_monbijou_u128 u ⦃ out => word out = evalWord u.val ⦄ := by
  unfold reduce_monbijou_u128
  step*
  have cast (a : U128) : (UScalar.cast .U64 a).val = a.val % 2^64 :=
    UScalar.cast_val_eq _ _
  have high (a : U128) : (a.val >>> 64) % 2^64 = a.val / 2^64 := by
    have h : a.val < 2^128 := a.bv.isLt
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
  have first : r1.val = clmulNat (u.val / 2^64) 27 := by
    rw [r1_post,hi_post,cast,i_post,high,MONBIJOU_POLY]; rfl
  rw [word,UScalar.val_xor,i5_post,UScalar.val_xor,lo_post,i4_post,r2_post,
    cast,cast,cast,i3_post,i2_post,cast,i1_post,high,first,MONBIJOU_POLY]
  exact Arithmetic.reduce u.val u.bv.isLt

theorem mul_x_eq (a : U64) : mul_x a ⦃ out => word out = word a * monbijouX64 ⦄ := by
  unfold mul_x
  step
  step
  have zero : i1 = 0#u64 ↔ a.val / 2^63 = 0 := by
    rw [← Nat.shiftRight_eq_div_pow,← i1_post]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have h := timesX a.val (fits64 a)
  rw [show U64.size = 2^64 by scalar_tac] at i_post
  by_cases z : i1 = 0#u64
  · simp [z]
    rw [ite_eq_left (zero.mp z)] at h
    simp only [word,UScalar.val_xor,i_post]
    exact h
  · simp [z]
    rw [ite_eq_right (mt zero.mpr z)] at h
    simp only [word,UScalar.val_xor,i_post,MONBIJOU_POLY]
    exact h

@[step] theorem mul_eq (a b : U64) :
    gf64_mul a b ⦃ out => word out = word a * word b ⦄ := by
  unfold gf64_mul
  step
  apply spec_mono (reduce_eq i)
  intro x h
  rw [h,i_post,eval_product]; rfl

@[step] theorem squares (a : U64) (n : Usize) :
    gf64_inv.sq_n a n ⦃ x => word x = word a ^ (2^n.val : ℕ) ⦄ := by
  unfold gf64_inv.sq_n gf64_inv.sq_n_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ word p.1 = word a ^ (2^p.2.val : ℕ))
  · rintro ⟨x,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [gf64_inv.sq_n_loop.body]
    split
    · step*
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [x1_post,inv,i1_post,pow_succ (2:ℕ),pow_mul,sq]
    · rename_i ge
      have e : i.val = n.val := by scalar_tac
      simpa [e] using inv
  · simp

@[step] theorem inv64 (a : U64) :
    gf64_inv a ⦃ out => out.map word = if word a = 0 then none else some (word a)⁻¹ ⦄ := by
  unfold gf64_inv
  split
  · simp_all [zero_iff]
  · rename_i nz
    step*
    have ne := mt (zero_iff a).mp nz
    simp only [ite_eq_right ne,Option.map_some,Option.some.injEq]
    apply eq_inv_of_mul_eq_one_right
    have h := FiniteField.pow_card_sub_one_eq_one (word a) ne
    rw [card_gf64] at h
    -- Combine the actual chain into one power. Lean checks its exponent by reduction.
    have first (k : ℕ) : word a * word a ^ k = word a ^ (k+1) := by rw [mul_comm,pow_succ]
    simp only [i10_post,x63_post,i9_post,x62_post,i8_post,x31_post,i7_post,x30_post,
      i6_post,x15_post,i5_post,x14_post,i4_post,x7_post,i3_post,x6_post,i2_post,
      x3_post,i1_post,x2_post,i_post,← pow_mul,← pow_add,← pow_succ,first]
    exact h

/-- The extracted tower inverse succeeds exactly on nonzero elements.
The norm cannot introduce a second rejection case. -/
theorem inv_eq (x : F128) : F128.inv x ⦃ out => out = if x = 0 then none else some x⁻¹ ⦄ := by
  let a : U64 := ⟨BitVec.ofFin (LaneCodec.halves x 0)⟩
  let b : U64 := ⟨BitVec.ofFin (LaneCodec.halves x 1)⟩
  have repr : pair (word a) (word b) = x := halves_pair x
  simp only [F128.inv,F128.lo,F128.hi]
  step
  have zero (w : U64) : w = 0#u64 ↔ w.val = 0 :=
    ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have iz : a0 = 0#u64 ↔ x = 0 := by
    rw [← repr,pair_zero,zero_iff,zero_iff,zero,zero,zero,a0_post,UScalar.val_or,Nat.or_eq_zero_iff]
  split
  · rename_i z
    simp [iz.mp z]
  · rename_i nz
    have ne : pair (word a) (word b) ≠ 0 := by rw [repr]; exact mt iz.mpr nz
    simp only [ite_eq_right (mt iz.mpr nz)]
    step with mul_x_eq b
    step
    step
    step
    step
    step
    have conj : word conj_lo = word a + word b * monbijouX64 := by
      rw [word,conj_lo_post,UScalar.val_xor,eval_xor]
      exact congrArg (word a + ·) xa1_post
    have hn : word norm = Arithmetic.norm (word a) (word b) := by
      rw [word,norm_post,UScalar.val_xor,eval_xor]
      change word i1 + word i2 = _
      rw [i1_post,i2_post,conj]; rfl
    rw [hn,ite_eq_right (norm_ne ne)] at o_post
    cases o with
    | none => contradiction
    | some d =>
      simp only [Option.map_some,Option.some.injEq] at o_post
      step
      step
      simp [new_eq,pack]
      change pair (word out) (word i4) = x⁻¹
      rw [out_post,i4_post,conj,o_post]
      exact (Arithmetic.inverse ne).trans (congrArg Inv.inv repr)

end Ironwood.Verifier.Rust.Native
