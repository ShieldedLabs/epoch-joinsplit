module
public import Ironwood.Verifier.Arithmetic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Normalized vanishing products on binary subspaces. Splitting a product
into two cosets explains the square-and-add recurrence used in setup. -/
@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Subspace
open Ironwood.Inner Ironwood.Outer Arithmetic Polynomial
open scoped Classical
set_option maxHeartbeats 1200000

def product (d : ℕ) (y : GF64) := ∏ i : Fin (2^d), (y - evalWord i.val)
def scale (d : ℕ) := product d (evalWord (2^d))
def value (d : ℕ) (y : GF64) := (scale d)⁻¹ * product d y

theorem bit {i d : ℕ} (small : i < 2^d) :
    evalWord (2^d+i) = evalWord (2^d) + evalWord i := by
  rw [← eval_xor]
  have e := Nat.mod_add_div (2^d ^^^ i) (2^d)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_self,Nat.div_self (by positivity),
    Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small] at e
  simpa [Nat.add_comm] using congrArg evalWord e

theorem scale_ne {d : ℕ} (hd : d < 64) : scale d ≠ 0 := by
  unfold scale product
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  have bound := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  exact Coding.First.wordEquiv.injective.ne
    (show (⟨2^d,bound⟩ : Fin (2^64)) ≠ ⟨i.val,i.isLt.trans bound⟩ from
      fun e => i.isLt.ne (congrArg Fin.val e).symm)

private theorem split (d : ℕ) (y : GF64) :
    product (d+1) y = product d y * product d (y + evalWord (2^d)) := by
  unfold product
  rw [pow_succ,Nat.mul_two,Fin.prod_univ_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change y - evalWord (2^d + i.val) = _
  rw [bit i.isLt,CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_assoc]

theorem additive (d : ℕ) (x y : GF64) :
    product d (x+y) = product d x + product d y := by
  induction d generalizing x y with
  | zero => simp [product,evalWord]
  | succ d ih =>
    simp only [split,ih]
    rw [mul_add,CharTwo.add_mul_self]
    ring

theorem step (d : ℕ) (y : GF64) :
    product (d+1) y = product d y * (product d y + scale d) := by
  rw [split,additive]
  rfl

theorem value_add (d : ℕ) (x y : GF64) :
    value d (x+y) = value d x + value d y := by
  simp only [value,additive,mul_add]

theorem unit {d : ℕ} (hd : d < 64) : value d (evalWord (2^d)) = 1 :=
  inv_mul_cancel₀ (scale_ne hd)

theorem zero {d i : ℕ} (small : i < 2^d) : value d (evalWord i) = 0 := by
  have vanishes : product d (evalWord i) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i,small⟩ : Fin (2^d))) (sub_self _)
  rw [value,vanishes,mul_zero]

def next (x : GF64) := x*x + x

theorem recurrence {d : ℕ} (hd : d < 64) (y : GF64) :
    value (d+1) y = next (value d y) * (next (value d (evalWord (2^(d+1)))))⁻¹ := by
  have eq (z : GF64) : next (value d z) = product (d+1) z * ((scale d)⁻¹)^2 := by
    rw [next,value,step]
    have h := scale_ne hd
    field_simp
  rw [eq,eq,mul_inv_rev,← mul_assoc,mul_assoc (product (d+1) y),
    mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero (scale_ne hd))),mul_one,mul_comm]
  rfl

theorem initial (y : GF64) : value 0 y = y := by
  simp [value,scale,product,evalWord]

theorem next_ne {d : ℕ} (hd : d+1 < 64) :
    next (value d (evalWord (2^(d+1)))) ≠ 0 := by
  intro zero
  have h := unit hd
  rw [recurrence (by omega : d < 64),zero] at h
  simp at h

theorem extend {j b : ℕ} (small : j < 2^b) (d : ℕ) :
    value d (evalWord ((2^b+j) <<< (d+1))) =
      value d (evalWord (j <<< (d+1))) + value d (evalWord (2^(d+1+b))) := by
  rw [eval_shift,bit small,add_mul,value_add,add_comm,eval_shift]
  congr 1
  rw [← eval_shift,Nat.shiftLeft_eq,pow_add 2 (d+1) b,Nat.mul_comm (2^b)]

private theorem decompose (i d : ℕ) :
    evalWord i = evalWord (i % 2^d) + evalWord ((i >>> d) <<< d) := by
  rw [← eval_xor]
  apply congrArg evalWord
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : k < d
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h,Nat.add_sub_of_le (le_of_not_gt h)]

theorem lookup {d : ℕ} (hd : d < 64) (i : ℕ) :
    value d (evalWord i) = value d (evalWord ((i >>> (d+1)) <<< (d+1))) +
      evalWord ((i >>> d) % 2) := by
  rw [decompose i d,value_add,zero (Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add]
  have splitBit : evalWord ((i >>> d) <<< d) =
      evalWord ((i >>> (d+1)) <<< (d+1)) + evalWord (((i >>> d) % 2) <<< d) := by
    rw [eval_shift,decompose (i >>> d) 1,add_mul,add_comm,← eval_shift,← eval_shift,
      Nat.shiftRight_add,← Nat.shiftLeft_add,Nat.add_comm 1 d]
    rfl
  rw [splitBit,value_add]
  congr 1
  have small := Nat.mod_lt (i >>> d) (by decide : 0 < 2)
  rcases (by omega : (i >>> d) % 2 = 0 ∨ (i >>> d) % 2 = 1) with h | h
  · rw [h,Nat.zero_shiftLeft,zero (Nat.two_pow_pos _)]
    exact gf64FromU64_zero.symm
  · rw [h,Nat.shiftLeft_eq,one_mul,unit hd]
    exact gf64FromU64_one.symm

theorem factor {s : Outer.Schedule} (size : s.logN ≤ 64) (fits : s.shape.m ≤ s.logN)
    (i : s.Position) (j : Fin s.shape.m) :
    algebraMap GF64 GF128 (value j.val (evalWord i.val)) =
      eval (RS.domain s size i) (RS.Additive.factor (RS.domain s size) fits j) := by
  simp only [value,scale,product,map_mul,map_inv₀,map_prod,map_sub,
    RS.Additive.factor,RS.Additive.scale,RS.Additive.vanish,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  rfl

end Ironwood.Verifier.Subspace
