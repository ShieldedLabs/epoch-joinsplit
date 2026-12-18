module
public import Ironwood.Inner.Tower
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ComputeDegree

/-! Certify the numeric tie-break used by canonical_gf8_root_in_gf64. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Polynomial Finset
open scoped Classical

def orbit : Fin 8 → UInt64 :=
  ![0x033ce8beddc8a656,0x512620375ed2a108,0xba4f3cd82801769c,0xb5edb70665632cca,
    0xa2bd0f68b29751c2,0xe96ef17e16078a9e,0x1bcedb0e475e8109,0x0da5664f2db6075d]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem orbit_eq (i : Fin 8) :
    gf64FromU64 (orbit i) = monbijouAlpha8 ^ (2^i.val) := by
  have h : (orbit i).toNat = iterSqMod monbijouNat64 64 i.val monbijouAlpha8Nat := by
    fin_cases i <;> decide
  have e := mk_polyOfNat_iterSqMod monbijouNat64 64 i.val monbijouAlpha8Nat
  rw [polyOfNat_monbijou64,← h] at e
  exact e

def aes : GF64[X] := X^8 + X^4 + X^3 + X + 1

theorem orbit_root (i : Fin 8) : aes.eval (gf64FromU64 (orbit i)) = 0 := by
  have h := monbijouPoly8_aeval_alpha8
  simp only [monbijouPoly8,map_add,map_pow,map_one,aeval_X] at h
  have e := congrArg (frobIter (F := GF64) i.val) h
  simp only [map_add,map_pow,map_one,map_zero,frobIter_apply] at e
  simpa only [aes,eval_add,eval_pow,eval_X,eval_one,orbit_eq] using e

theorem roots_complete (a : UInt64) (h : aes.eval (gf64FromU64 a) = 0) :
    ∃ i, orbit i = a := by
  by_contra bad
  let v : Fin 9 → GF64 := Fin.cons (gf64FromU64 a) (fun i => gf64FromU64 (orbit i))
  have inj : Function.Injective orbit := by
    have e : ∀ i j, orbit i = orbit j → i = j := by decide
    exact fun i j => e i j
  have hv : Function.Injective v := by
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [v,Fin.cons_zero,Fin.cons_succ,gf64FromU64_injective.eq_iff,inj.eq_iff] at eq
    · rfl
    · exact (bad ⟨_,eq.symm⟩).elim
    · exact (bad ⟨_,eq⟩).elim
    · exact congrArg Fin.succ eq
  have deg : aes.natDegree = 8 := by unfold aes; compute_degree!
  have z : aes = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ hv.injOn
    · exact degree_le_natDegree.trans_lt (by simp [deg]; exact_mod_cast (show (8:ℕ) < 9 by decide))
    · intro i _
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact orbit_root j
  simp [z] at deg

theorem minimum_root (a : UInt64) (h : aes.eval (gf64FromU64 a) = 0) :
    monbijouAlpha8Nat ≤ a.toNat := by
  obtain ⟨i,rfl⟩ := roots_complete a h
  fin_cases i <;> decide

end Ironwood.Inner
