module
public import Ironwood.Outer.Disclosure
public import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Drift.Coding.Proofs.Projection

/-! A batch keeps coefficient one on the running equation. The linear map
is evaluated on basis vectors only to describe the mathematical transpose. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open Drift Binary Finset
open scoped Classical BigOperators

variable {F J : Type} [Field F] {m n : ℕ}

structure Equation (F : Type) [Field F] (m n : ℕ) where
  lhs : Table F m n →ₗ[F] F
  rhs : F

namespace Equation

def holds (a : Equation F m n) (t : Table F m n) := a.lhs t = a.rhs

def dot (w : Table F m n) : Table F m n →ₗ[F] F where
  toFun t := ∑ i, ∑ j, w i j * t i j
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' r t := by simp [mul_sum,mul_left_comm]

def basisVector (i : Bits n) (j : Bits m) : Table F m n :=
  fun a b => if a = i ∧ b = j then 1 else 0

def claim (a : Equation F m n) : Binary.Sum F m n :=
  ⟨0,fun i j => a.lhs (basisVector i j),a.rhs⟩

theorem claim_iff (a : Equation F m n) (t : Table F m n) :
    a.claim.holds t ↔ a.holds t := by
  have expand : (∑ i, ∑ j, t i j • basisVector i j) = t := by
    funext b c
    simp [basisVector,ite_and]
  have h := congrArg a.lhs expand
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simp only [claim,Binary.Sum.holds,Binary.Sum.value,Pi.zero_apply,zero_mul,zero_add,holds]
  simpa only [mul_comm] using iff_of_eq (congrArg (· = a.rhs) h)

end Equation

structure Batch (F : Type) [Field F] (m n : ℕ) (J : Type) where
  running : Equation F m n
  extra : J → Equation F m n

namespace Batch
variable (b : Batch F m n J) (t : Table F m n)

def exact := b.running.holds t ∧ ∀ j, (b.extra j).holds t

variable [Fintype J]

def mix (w : J → F) : Equation F m n :=
  ⟨b.running.lhs + ∑ i, w i • (b.extra i).lhs,
   b.running.rhs + ∑ i, w i * (b.extra i).rhs⟩

theorem mix_iff (w : J → F) :
    (b.mix w).claim.holds t ↔
    ∑ i, w i * ((b.extra i).lhs t - (b.extra i).rhs) = b.running.rhs - b.running.lhs t := by
  rw [Equation.claim_iff]
  simp only [Equation.holds,mix,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
  constructor <;> intro h <;> linear_combination h

theorem honest (h : b.exact t) (w : J → F) : (b.mix w).claim.holds t := by
  rw [mix_iff]
  obtain ⟨h,all⟩ := h
  unfold Equation.holds at *
  simp [h,all]

variable [Fintype F] [DecidableEq J]

theorem false_mix (bad : ¬b.exact t) :
    Coding.chance (fun w => (b.mix w).claim.holds t) ≤ 1 / q F := by
  rw [Coding.chance_eq, div_le_div_iff₀ (by positivity) (qpos F),one_mul]
  unfold q
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  by_cases h : ∀ i, (b.extra i).holds t
  · have ne : b.running.lhs t ≠ b.running.rhs := fun eq => bad ⟨eq,h⟩
    unfold Equation.holds at h
    simp [mix_iff,h,eq_comm (a := (0:F)),sub_eq_zero,ne.symm]
  obtain ⟨i,hi⟩ := not_forall.mp h
  simp only [mix_iff]
  exact Coding.affine_bound _ _ i (sub_ne_zero.mpr hi)

end Batch
end Ironwood.Outer
