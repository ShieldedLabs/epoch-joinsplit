import Privacy.RSView
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Privacy for a single challenge tape

Fix the public claim and every challenge, including the query positions.
The field view can have arbitrary redundancies. A change to the word
preserving the claim must be reproducible by changing just the masks.

Why keep an exceptional event? In the first odd column the masks occupy
indices 0 through 519. Divide each fresh OOD evaluation by its nonzero
weight at index 0. The weight at index j is now the product of the
odds at the set bits of j. Fix a non-Boolean point and make two more
by changing just bit 10 or just bit 11 respectively. Both differences
cancel all masks. On indices 1024 and 2048 their matrix is diagonal with
nonzero diagonal. One linear claim cannot determine both readings.

This example concerns the outer word space. It says nothing about which
differences two satisfying circuit assignments can realize. See the
odd_endpoint_coverage test in src/outer/probes.rs.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete.Plan
open Drift.Core
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable (p : Plan) (c : Claim)

/-- Dense comparison only. If the pad is uniform over the entire
kernel of the public claim, even the *whole padded word* has the same
distribution starting from a public solution. The observer can compute
all hashes from it. RSM3 instead masks a sparse subset of positions. -/
theorem dense (x : Word) (valid : c.form x = c.target) (observe : Word → ℝ) :
    (Draw.uniform (LinearMap.ker c.form)).mean (fun r => observe (x + r.val)) =
    (Draw.uniform (LinearMap.ker c.form)).mean (fun r => observe (c.dummy + r.val)) := by
  let shift : LinearMap.ker c.form :=
    ⟨c.dummy - x, by rw [LinearMap.mem_ker,map_sub,c.solves x valid,valid,sub_self]⟩
  rw [Tape.permutation (Equiv.addRight shift) (fun r => observe (x + r.val))]
  apply congrArg (Draw.uniform (LinearMap.ker c.form)).mean
  funext r
  change observe (x + (r.val + (c.dummy - x))) = _
  congr 1
  abel

/-- The image of the claim kernel lies in the image of the masks. -/
def Covers : Prop :=
  ∀ δ : Word, c.form δ = 0 → ∃ m, p.view (scatter m) = p.view δ

/-- Every linear combination of observations that cancels the masks
must also cancel every change preserving the public claim. -/
theorem covers_iff : p.Covers c ↔
    ∀ f : View →ₗ[F] F, (∀ m, f (p.view (scatter m)) = 0) →
      ∀ δ, c.form δ = 0 → f (p.view δ) = 0 := by
  constructor
  · intro cover f kills δ valid
    obtain ⟨m,hm⟩ := cover δ valid
    rw [← hm,kills]
  · intro safe δ valid
    let S := LinearMap.range (p.view.comp scatter)
    change p.view δ ∈ S
    by_contra outside
    obtain ⟨f,ne,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
    apply ne
    refine safe f (fun m => ?_) δ valid
    have mem : f (p.view (scatter m)) ∈ S.map f := ⟨_,⟨m,rfl⟩,rfl⟩
    rwa [h,Submodule.mem_bot] at mem

/-- A mask translation handles the field messages. Three private coordinates
preserve the messages and vary independently at every undetermined leaf. -/
structure Private : Prop where
  fields : p.Covers c
  leaves : p.tape.Protected

/-- On a tape meeting these two conditions only leaf guesses cost anything. -/
theorem Private.privacy {p : Plan} {c : Claim} (h : p.Private c)
    (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Trees.Limited b (D y)) :
    |p.tape.real l D x - p.tape.simulateFrom l D c.dummy| ≤ ((a:ℝ) + b) / 2^384 := by
  apply p.tape.between l D x c.dummy h.leaves _ prior cap
  obtain ⟨m,hm⟩ := h.fields (x - c.dummy) (by rw [map_sub,valid,c.solves x valid,sub_self])
  rw [map_sub] at hm
  exact ⟨m,hm⟩

/-- For any distribution of challenges, account separately for leaf
guesses and released tapes that fail one of the two conditions. -/
theorem advantage {Ω : Type} (draws : Draw Ω) (plan : Ω → Plan)
    (release : Ω → Bool) (abort : ℝ)
    {c : Claim} (x : Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : Ω → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y)) :
    |draws.mean (fun z => if release z then (plan z).tape.real l (D z) x else abort) -
     draws.mean (fun z => if release z then (plan z).tape.simulateFrom l (D z) c.dummy else abort)| ≤
      ((a:ℝ) + b) / 2^384 + draws.prob (fun z => release z = true ∧ ¬(plan z).Private c) := by
  let eps := ((a:ℝ) + b) / 2^384
  rw [← Draw.mean_sub]
  refine le_trans (draws.abs_mean_le _) ?_
  change _ ≤ eps + draws.prob _
  rw [← draws.mean_const eps, Draw.prob, ← Draw.mean_add]
  apply Draw.mean_mono
  intro z _
  by_cases pass : release z = true
  · simp only [pass,ite_true,true_and]
    split
    · have bound : |(plan z).tape.real l (D z) x -
          (plan z).tape.simulateFrom l (D z) c.dummy| ≤ 1 := by
        unfold Tape.real Tape.simulateFrom
        apply Tape.average
        intro r
        unfold Tape.realAt Tape.idealAt
        exact abs_sub_le_iff.mpr
          ⟨(sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _),
           (sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _)⟩
      exact bound.trans (le_add_of_nonneg_left (by unfold eps; positivity))
    · rename_i ok
      rw [add_zero]
      exact (not_not.mp ok).privacy x valid l (D z) prior (cap z)
  · rw [ite_eq_right pass,ite_eq_right pass,sub_self,abs_zero]
    unfold eps
    split <;> positivity

end Ironwood.Privacy.RS.Concrete.Plan
