module
public import Ironwood.Linear
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-! Count accepting coins for the bridge at a fixed false inner claim.
The responses can depend on u, but cannot see either batch weight. -/
public section
namespace Ironwood.Linear
open Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F]

theorem affineCount (k e f : F) (ne : e ≠ 0 ∨ f ≠ 0) :
    #{p : F × F | k + p.1*e + p.2*f = 0} ≤ Fintype.card F := by
  rw [← card_univ]
  rcases ne with h | h
  · apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro p hp q hq same
    have ep := (mem_filter.mp hp).2
    have eq := (mem_filter.mp hq).2
    change p.2 = q.2 at same
    rw [same] at ep
    exact Prod.ext (mul_right_cancel₀ h (add_left_cancel (add_right_cancel (ep.trans eq.symm)))) same
  · apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro p hp q hq same
    have ep := (mem_filter.mp hp).2
    have eq := (mem_filter.mp hq).2
    change p.1 = q.1 at same
    rw [same] at ep
    exact Prod.ext same (mul_right_cancel₀ h (add_left_cancel (ep.trans eq.symm)))

variable [CharP F 2]

/-- For a set U of possible response challenges, at most |U| Q + Q²
    triples pass. For U = F* divide by (Q-1) Q² to obtain 1/Q + 1/(Q-1).
    This local count alone does not bind the candidate word or model hashing. -/
theorem fixedCandidate (U : Finset F) (L t S A B l r s C : F) (X Y : F → F)
    (bad : L+t+l*A*B+S^2 ≠ 0) :
    (∑ u ∈ U, #{p : F × F | residual L t S A B l r s C u (X u) (Y u) p.1 p.2 = 0}) ≤
      U.card * Fintype.card F + (Fintype.card F)^2 := by
  let E := L+t+l*A*B+S^2
  let D := C+r^2+s*B
  let Q := Fintype.card F
  let hit := fun u : F => E + u^2*D = 0
  have unique : (U.filter hit).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    exact oneBadChallenge (D := D) bad (mem_filter.mp hu).2 (mem_filter.mp hv).2
  calc
    _ ≤ ∑ u ∈ U, (Q + if hit u then Q^2 else 0) := by
      apply sum_le_sum
      intro u _
      by_cases h : hit u
      · rw [ite_eq_left h]
        refine le_trans (card_filter_le _ _) ?_
        rw [card_univ, Fintype.card_prod, sq]
        exact Nat.le_add_left _ _
      rw [ite_eq_right h, add_zero]
      let e := X u + S + u*r
      let f := Y u + l*A + u^2*s
      simp_rw [deviations]
      by_cases ne : e ≠ 0 ∨ f ≠ 0
      · exact affineCount (E+u^2*D+e^2+B*f) e f ne
      push Not at ne
      change #{p : F × F | E + u^2*D + e^2 + B*f + p.1*e + p.2*f = 0} ≤ Q
      unfold hit at h
      simp [ne.1, ne.2, h]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (Q^2) unique) _

end Ironwood.Linear
