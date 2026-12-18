import RankFree.Privacy
import Review.RoundLoss

/-! For every choice of positions, basis scalar and mixing weights,
bound field refusal or singular terminal reconstruction on the independent field tape. This
excludes nonce search and implements no per-proof rank test. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Privacy.RS Privacy.RS.Concrete Fields Fields.Tests Query
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

open DriftLab.Folding
attribute [local irreducible] Finset.expect
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable (k : Fields.Controls) (a : F) (c : Claim)

private theorem scalarChecks :
    Bound (fun y : Winners =>
      (∀ i, (k.sender y).first.r i ≠ 0 ∧ (k.sender y).first.r i ≠ 1) ∧
      (∀ i, (k.sender y).second.r i ≠ 0 ∧ (k.sender y).second.r i ≠ 1) ∧
      (∀ i, (k.sender y).third.r i ≠ 0 ∧ (k.sender y).third.r i ≠ 1)) 26 := by
  have h := Bound.both (Bound.left (B := Closing S₂ × Closing S₃) (closes S₁))
    ((Bound.both (Bound.left (closes S₂)) (Bound.right (closes S₃))).right)
  refine h.weaken ?_
  exact fun _ ok => ok

private theorem unchangedRound (o : Query.Sender) (z : TapeDraw) (i : Fin 13) :
    (Fold.round i (plan o a c z)).1 = (Fold.round i (o.plan c z)).1 := by
  unfold Fold.round
  split_ifs <;> simp only [Fold.layer,plan,Query.Sender.plan,prepare,Fold.install,
    Fold.attach,Query.Sender.base,Query.Sender.withCodes,Query.Sender.stage]

/-- Only these public scalar tests can cause refusal on the field tape.
The same refusal is visible to both sides of the simulation. -/
theorem refusal :
    Bound (fun v : Winners × TapeDraw => Pass (k.sender v.1) a c v.2) 415 := by
  have h := conditional (scalarChecks k) (fun y =>
    Tests.scalarPointsAt (k.sender y) c OOD.checked)
  rw [OOD.checks] at h
  refine h.weaken ?_
  rintro ⟨y,z⟩ ⟨⟨one,two,three⟩,alpha,coords,carry⟩
  refine ⟨alpha,coords,?_,one,two,three⟩
  intro i j fromPrev
  rw [unchangedRound]
  exact carry i j fromPrev

/-- Every disallowed field tape counts, including a singular terminal
reconstruction. No conditioning on publication or on rank. -/
theorem fieldLoss :
    (𝔼 y : Winners, 𝔼 z : TapeDraw,
      if release (k.sender y) a c z = true ∧
        Offline.Head (plan (k.sender y) a c z).third then (0:ℝ) else 1) ≤ 639 / 2^128 := by
  have h : Bound (fun v : Winners × TapeDraw => Pass (k.sender v.1) a c v.2 ∧
      Offline.Head (plan (k.sender v.1) a c v.2).third) 639 := by
    have terminal := conditional (P := fun _ : Winners => True) (n := 0)
      (by simp [Bound,miss]) (fun y => Tests.headBound (k.sender y) c)
    refine ((refusal k a c).both terminal).weaken ?_
    rintro ⟨y,z⟩ ⟨pass,_,head⟩
    refine ⟨pass,Fields.head head ?_ ?_⟩
    all_goals simp only [plan,Query.Sender.plan,prepare,Fold.install,
      Fold.attach,Query.Sender.base,Query.Sender.withCodes,Query.Sender.stage]
  unfold Bound at h
  rw [← Finset.univ_product_univ,Finset.expect_product,Nat.cast_ofNat] at h
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro y _
  apply Finset.expect_le_expect
  intro z _
  simp only [release,decide_eq_true_eq,miss]
  split_ifs <;> simp

end Review.LinkShear
