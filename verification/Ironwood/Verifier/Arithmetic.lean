module
public import Ironwood.Commitment.Layout
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Arithmetic
open Ironwood.Inner Ironwood.Commitment Polynomial
open scoped Classical
set_option maxHeartbeats 1300000

/-- Interpret bit i as the coefficient of X^i, then reduce in the same
quotient used by the inner protocol. Intermediate products may exceed 64 bits. -/
def evalWord (a : ℕ) : GF64 := AdjoinRoot.mk monbijouPoly64 (polyOfNat a)

theorem eval_xor (a b : ℕ) : evalWord (a ^^^ b) = evalWord a + evalWord b := by
  rw [evalWord,polyOfNat_xor,map_add]; rfl

theorem eval_shift (a i : ℕ) : evalWord (a <<< i) = evalWord a * monbijouX64 ^ i := by
  rw [evalWord,polyOfNat_shiftLeft,map_mul,map_pow,AdjoinRoot.mk_X]; rfl

theorem eval_product (a b : ℕ) :
    evalWord (clmulNat a b) = evalWord a * evalWord b := by
  rw [evalWord,polyOfNat_clmulNat,map_mul]; rfl

private theorem combine (a : ℕ) : a % 2^64 ^^^ ((a / 2^64) <<< 64) = a := by
  rw [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : i < 64
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h,Nat.add_sub_of_le (le_of_not_gt h)]

theorem modulus : evalWord 27 = monbijouX64 ^ 64 := by
  have zero : evalWord (27 ^^^ (1 <<< 64)) = 0 := by
    rw [show 27 ^^^ (1 <<< 64) = monbijouNat64 by decide,evalWord,
      polyOfNat_monbijou64,AdjoinRoot.mk_self]
  rw [eval_xor,eval_shift,show evalWord 1 = 1 by simp [evalWord],one_mul] at zero
  exact CharTwo.add_eq_zero.mp zero

theorem foldHigh (a : ℕ) :
    evalWord (a % 2^64) + evalWord (a / 2^64) * evalWord 27 = evalWord a := by
  rw [modulus,← eval_shift,← eval_xor,combine]

/-- A k-step binary convolution fits in m+k bits. -/
theorem partial_bound {a : ℕ} (b : ℕ) {m : ℕ} (left : a < 2^m) (k : ℕ) :
    clmulAux a b k < 2^(m+k) := by
  induction k with
  | zero => simp [clmulAux]
  | succ k ih =>
    rw [clmulAux,Nat.add_succ,pow_succ]
    have more : 2^(m+k) < 2^(m+k)*2 := by have := Nat.two_pow_pos (m+k); omega
    apply Nat.lt_trans _ more
    apply Nat.xor_lt_two_pow _ ih
    split
    · rw [Nat.shiftLeft_eq,pow_add]
      exact Nat.mul_lt_mul_of_pos_right left (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _

theorem product_bound {a b m n : ℕ} (left : a < 2^m) (right : b < 2^n) (pos : 0 < n) :
    clmulNat a b < 2^(m+n) := by
  have h : b.log2 < n := by
    by_cases z : b = 0
    · simpa [z] using pos
    · exact (Nat.log2_lt z).mpr right
  exact lt_of_lt_of_le (partial_bound b left (b.log2+1))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem full_product {b : ℕ} (a : ℕ) (right : b < 2^64) :
    clmulAux a b 64 = clmulNat a b := by
  have lt : b.log2 < 64 := by
    by_cases z : b = 0
    · simp [z]
    · exact (Nat.log2_lt z).mpr right
  suffices ∀ k, b.log2 + 1 ≤ k → clmulAux a b k = clmulNat a b from this 64 lt
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have small : b < 2^k := by
      by_cases z : b = 0
      · rw [z]; exact Nat.two_pow_pos _
      · exact (Nat.log2_lt z).mp h
    simp [clmulAux, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt small, ih]

/-- The second fold cannot spill. Its first argument has at most five bits. -/
theorem reduce (a : ℕ) (fits : a < 2^128) :
    let first := clmulNat (a / 2^64) 27
    let second := clmulNat (first / 2^64) 27
    evalWord ((a % 2^64) ^^^ (first % 2^64) ^^^ (second % 2^64)) = evalWord a := by
  intro first second
  have one : first < 2^(64+5) := product_bound (by omega) (by decide) (by decide)
  have two : second < 2^(5+5) := product_bound (by omega) (by decide) (by decide)
  rw [Nat.mod_eq_of_lt (show second < 2^64 by omega), eval_xor,eval_xor,add_assoc]
  unfold second
  rw [eval_product,foldHigh]
  unfold first
  rw [eval_product,foldHigh]

theorem timesX (a : ℕ) (fits : a < 2^64) :
    evalWord ((a <<< 1) % 2^64 ^^^ (if a / 2^63 = 0 then 0 else 27)) =
      evalWord a * monbijouX64 := by
  have hi : (a <<< 1) / 2^64 = a / 2^63 := by rw [Nat.shiftLeft_eq]; omega
  have h := foldHigh (a <<< 1)
  rw [hi,eval_shift,pow_one] at h
  rw [eval_xor,← h]
  rcases show a / 2^63 = 0 ∨ a / 2^63 = 1 by omega with e|e <;> rw [e] <;> simp [evalWord]

def pair (a b : GF64) : GF128 :=
  algebraMap GF64 GF128 a + algebraMap GF64 GF128 b * monbijouY128

theorem halves_pair (x : GF128) :
    pair (evalWord (LaneCodec.halves x 0).val) (evalWord (LaneCodec.halves x 1).val) = x := by
  let B := gf128QuadPowerBasis
  have dim : B.dim = 2 := monbijouQuadPoly_monic_and_deg.2
  let e := finCongr dim
  have coord (i : Fin 2) : evalWord (LaneCodec.halves x i).val = B.basis.equivFun x (e.symm i) := by
    change Coding.First.wordEquiv (Coding.First.wordEquiv.symm _) = _
    exact Equiv.apply_symm_apply _ _
  have h := B.basis.sum_equivFun x
  rw [← e.symm.sum_comp, Fin.sum_univ_two] at h
  have atZero : B.basis (e.symm 0) = 1 := by rw [B.basis_eq_pow]; exact pow_zero _
  have atOne : B.basis (e.symm 1) = monbijouY128 := by
    rw [B.basis_eq_pow]
    change B.gen ^ 1 = _
    rw [pow_one]
    rfl
  rw [atZero,atOne,Algebra.smul_def,Algebra.smul_def,mul_one] at h
  rw [coord,coord]
  exact h

theorem pack (lo hi : BitVec 64) :
    LaneCodec.bits.symm (hi ++ lo) = pair (evalWord lo.toNat) (evalWord hi.toNat) := by
  let x := LaneCodec.bits.symm (hi ++ lo)
  have h := LaneCodec.bits_value x
  rw [show LaneCodec.bits x = hi ++ lo by simp [x],BitVec.toNat_append] at h
  have low := congrArg (· % 2^64) h
  have high := congrArg (· / 2^64) h
  rw [Nat.or_mod_two_pow,Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.zero_or,
    Nat.mod_eq_of_lt lo.isLt] at low
  rw [Nat.or_div_two_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by decide),
    Nat.div_eq_of_lt lo.isLt,Nat.or_zero] at high
  have l := (LaneCodec.halves x 0).isLt
  have p : lo.toNat = (LaneCodec.halves x 0).val := by omega
  have q : hi.toNat = (LaneCodec.halves x 1).val := by omega
  rw [p,q,halves_pair]

theorem pair_zero (a b : GF64) : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
  let B := gf128QuadPowerBasis
  have dim : B.dim = 2 := monbijouQuadPoly_monic_and_deg.2
  let e := finCongr dim
  have z : B.basis (e.symm 0) = 1 := by rw [B.basis_eq_pow]; exact pow_zero _
  have o : B.basis (e.symm 1) = monbijouY128 := by
    rw [B.basis_eq_pow]; change B.gen ^ 1 = _; rw [pow_one]; rfl
  have ne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have eq : pair a b = a • B.basis (e.symm 0) + b • B.basis (e.symm 1) := by
    rw [z,o,Algebra.smul_def,Algebra.smul_def,mul_one]; rfl
  constructor
  · intro h
    rw [eq] at h
    have coords := congrArg B.basis.equivFun h
    generalize B.basis = basis at coords
    constructor
    · simpa [ne,Ne.symm ne] using congrFun coords (e.symm 0)
    · simpa [ne,Ne.symm ne] using congrFun coords (e.symm 1)
  · rintro ⟨rfl,rfl⟩; simp [pair]

private theorem quad :
    monbijouY128 ^ 2 + algebraMap GF64 GF128 monbijouX64 * monbijouY128 + 1 = 0 := by
  have h : AdjoinRoot.mk monbijouQuadPoly monbijouQuadPoly = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk monbijouQuadPoly (X ^ 2 + C monbijouX64 * X + 1) = 0 at h
  rw [map_add,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,map_one] at h
  exact h

def norm (a b : GF64) := a * (a + b * monbijouX64) + b*b

theorem conjugate (a b : GF64) :
    pair a b * pair (a + b * monbijouX64) b = algebraMap GF64 GF128 (norm a b) := by
  simp only [pair,norm,map_add,map_mul]
  have two : (2:GF128) = 0 := by simpa using (CharP.cast_eq_zero GF128 2)
  linear_combination (algebraMap GF64 GF128 b)^2 * quad +
    (algebraMap GF64 GF128 a * algebraMap GF64 GF128 b * monbijouY128 -
      (algebraMap GF64 GF128 b)^2) * two

theorem norm_ne {a b : GF64} (h : pair a b ≠ 0) : norm a b ≠ 0 := by
  intro z
  have prod := conjugate a b
  rw [z,map_zero] at prod
  obtain ⟨ha,rfl⟩ := (pair_zero ..).mp ((mul_eq_zero.mp prod).resolve_left h)
  exact h ((pair_zero ..).mpr ⟨by simpa using ha,rfl⟩)

theorem inverse {a b : GF64} (h : pair a b ≠ 0) :
    pair ((a + b * monbijouX64) * (norm a b)⁻¹) (b * (norm a b)⁻¹) = (pair a b)⁻¹ := by
  rw [show pair ((a + b * monbijouX64) * (norm a b)⁻¹) (b * (norm a b)⁻¹) =
      pair (a + b * monbijouX64) b * algebraMap GF64 GF128 ((norm a b)⁻¹) by
        simp only [pair,map_mul]; ring]
  apply eq_inv_of_mul_eq_one_right
  rw [← mul_assoc,conjugate,← map_mul,mul_inv_cancel₀ (norm_ne h),map_one]


/-- A product of two degree ≤ 63 polynomials still fits after multiplication by X. -/
theorem carry_bound {a b : ℕ} (ha : a < 2^64) (hb : b < 2^64) :
    clmulNat a b < 2^127 := by
  rw [← full_product _ hb]
  change clmulAux a b (63+1) < _
  rw [clmulAux]
  apply Nat.xor_lt_two_pow _ (partial_bound b ha 63)
  split
  · rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 63)
  · decide

/-- Only the high nibble of the input to the first fold can spill. -/
theorem spill (u : ℕ) :
    clmulNat u 27 / 2^64 = clmulNat (u / 2^60) 27 / 16 := by
  change clmulAux u 27 5 / 2^64 = clmulAux (u / 2^60) 27 5 / 2^4
  suffices ∀ i ≤ 5, clmulAux u 27 i / 2^64 = clmulAux (u / 2^60) 27 i / 2^4 from
    this _ le_rfl
  intro i hi
  induction i with
  | zero => simp [clmulAux]
  | succ i ih =>
    rw [clmulAux,clmulAux,Nat.xor_div_two_pow,Nat.xor_div_two_pow,ih (by omega)]
    split
    · congr 1
      have h : i ≤ 4 := by omega
      interval_cases i <;> simp only [Nat.shiftLeft_eq] <;> omega
    · rfl

theorem pair_mul (a b c d : GF64) :
    pair (a*c + b*d) (a*d + b*c + b*d*monbijouX64) = pair a b * pair c d := by
  simp only [pair,map_add,map_mul]
  have two : (2:GF128) = 0 := by simpa using (CharP.cast_eq_zero GF128 2)
  linear_combination
    -(algebraMap GF64 GF128 b * algebraMap GF64 GF128 d) * quad +
      (algebraMap GF64 GF128 b * algebraMap GF64 GF128 d *
        (1 + algebraMap GF64 GF128 monbijouX64 * monbijouY128)) * two

end Ironwood.Verifier.Arithmetic
