import Boundary.Layout
import Privacy.Placement
import Mathlib.Tactic.FinCases

/-! Relate the allocation order to every component of the privacy model.
The inverse checked for the witness also covers the pads and helpers. -/
noncomputable section
namespace Ironwood.Boundary.Placement.Checked
open Ironwood.Composition Ironwood.Privacy Ironwood.Privacy.Bridge
open Ironwood.Inner

private def key {L : Layout} : Part L → ℕ
  | .word i _ => i.val
  | .a => N
  | .b => N+1
  | .frob i => N+2+i.val
  | .r => N+9
  | .s => N+10
  | .c => N+11
  | .skip i => N+12+i.val
  | .round i slope => N+75+2*i.val+slope.toNat

private theorem injective {L : Layout} : Function.Injective (key (L := L)) := by
  intro i j h
  cases i <;> cases j <;> simp only [key] at h <;> try omega
  all_goals first
    | rfl
    | congr 1 <;> omega
    | rename_i i b j d; cases b <;> cases d <;> simp_all [Bool.toNat] <;> omega

variable (p : Checked)

private theorem valid_key (j : Part p.layout) : key j < size ∧ p.entry (key j) ≠ N := by
  have aux (k : ℕ) (lo : N ≤ k) (hi : k < N+117) : k < size ∧ p.entry k ≠ N :=
    ⟨hi,p.required k lo hi⟩
  cases j with
  | word i active =>
    refine ⟨i.isLt.trans_le (Nat.le_add_right ..), ?_⟩
    intro e
    change p.entry i.val = N at e
    simp [layout,e] at active
  | round i b =>
    cases b <;> simp only [key,Bool.toNat,Bool.cond_true,Bool.cond_false] <;>
      exact aux _ (by omega) (by omega)
  | _ =>
    simp only [key]
    exact aux _ (by omega) (by omega)

private theorem physical (j : Part p.layout) : j.slot = p.slot (key j) := by
  cases j with
  | word i active =>
    have used : p.entry i.val ≠ N := (p.valid_key (.word i active)).2
    simp only [Part.slot,key,layout,ite_eq_right used,Option.get_some]
  | round i b => cases b <;> fin_cases i <;> rfl
  | frob i => fin_cases i <;> rfl
  | _ => rfl

theorem distinct : Distinct p.layout := by
  have addr (i : Part p.layout) : Commitment.Address.flat i.slot.1 i.slot.2 = p.entry (key i) := by
    rw [p.physical i]
    exact p.address (p.valid_key i).1 (p.valid_key i).2
  constructor
  · intro i j h
    apply injective
    apply p.unique (p.valid_key i).1 (p.valid_key j).1 (p.valid_key i).2
    change p.entry (key i) = p.entry (key j)
    rw [← addr i,h,addr j]
  · intro i
    unfold Available
    rw [addr i]
    exact (p.occupied (p.valid_key i).1 (p.valid_key i).2).2

end Ironwood.Boundary.Placement.Checked
