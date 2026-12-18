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
open Drift.Probability IdealLeaf
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable (p : Plan) (c : Claim)

/-- Dense comparison only. If the pad is uniform over the entire
kernel of the public claim, even the *whole padded word* has the same
distribution starting from a public solution. The observer can compute
all hashes from it. Recovery masks a sparse subset of positions. -/
theorem dense (x : Word) (valid : c.lhs x = c.rhs) (observe : Word → ℝ) :
    (Draw.uniform (LinearMap.ker c.lhs)).mean (fun r => observe (x + r.val)) =
    (Draw.uniform (LinearMap.ker c.lhs)).mean (fun r => observe (c.dummy + r.val)) := by
  let shift : LinearMap.ker c.lhs :=
    ⟨c.dummy - x, by rw [LinearMap.mem_ker,map_sub,c.solves x valid,valid,sub_self]⟩
  rw [Tape.permutation (Equiv.addRight shift) (fun r => observe (x + r.val))]
  apply congrArg (Draw.uniform (LinearMap.ker c.lhs)).mean
  funext r
  change observe (x + (r.val + (c.dummy - x))) = _
  congr 1
  abel

/-- The image of the claim kernel lies in the image of the masks. -/
def Covers : Prop :=
  ∀ δ : Word, c.lhs δ = 0 → ∃ m, p.view (scatter m) = p.view δ

/-- Every linear combination of observations that cancels the masks
must also cancel every change preserving the public claim. -/
theorem covers_iff : p.Covers c ↔
    ∀ f : View →ₗ[F] F, (∀ m, f (p.view (scatter m)) = 0) →
      ∀ δ, c.lhs δ = 0 → f (p.view δ) = 0 := by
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

/-- Development audit only. On a fixed tape that violates containment,
one uniform claim-preserving difference admits an exact match with
probability at most 2⁻¹²⁸. This gives no bound on unsampled tapes. -/
theorem falsePass (bad : ¬p.Covers c) :
    (Draw.uniform (LinearMap.ker c.lhs)).prob
      (fun x => ∃ m, p.view (scatter m) = p.view x.val) ≤ 1 / 2^128 := by
  rw [covers_iff] at bad
  push Not at bad
  obtain ⟨f,kills,v,hv,nz⟩ := bad
  let K := LinearMap.ker c.lhs
  let w : K := ⟨v,hv⟩
  let g : K →ₗ[F] F := (f.comp p.view).comp K.subtype
  have ne : g w ≠ 0 := nz
  -- Exchange a fresh scalar for the separating functional.
  let swap := fun z : K × F => (z.1 + z.2 • w, g z.1)
  have inj : Function.Injective swap := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨left,right⟩ := Prod.mk.inj h
    have e := congrArg g left
    rw [map_add,map_add,map_smul,map_smul,right,add_right_inj] at e
    have ab : a = b := mul_right_cancel₀ ne e
    subst b
    exact Prod.ext (add_right_cancel left) rfl
  let e := Equiv.ofBijective swap ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,rfl⟩)
  refine ((Draw.uniform K).prob_mono (Q := fun x => g x = 0) ?_).trans ?_
  · rintro x _ ⟨m,hm⟩
    change f (p.view x.val) = 0
    rw [← hm,kills]
  calc
    _ = (Draw.uniform (K × F)).prob (fun z => g z.1 = 0) :=
      (Draw.mean_uniform_fst (fun x => if g x = 0 then 1 else 0)).symm
    _ = (Draw.uniform (K × F)).prob (fun z => z.2 = 0) :=
      (Tape.permutation e (fun z => if z.2 = 0 then 1 else 0)).symm
    _ = (Draw.uniform F).prob (fun a => a = 0) := Draw.prob_uniform_snd (Ω := K) (fun a : F => a = 0)
    _ ≤ _ := by rw [Draw.prob_uniform_eq,Ironwood.Inner.card_gf128,Nat.cast_pow,Nat.cast_ofNat,one_div]

/-- A mask translation handles the field messages. Three private coordinates
preserve the messages and vary independently at every unopened leaf. -/
structure Private : Prop where
  fields : p.Covers c
  leaves : p.tape.Protected

/-- On a tape meeting these two conditions only leaf guesses cost anything. -/
theorem Private.privacy {p : Plan} {c : Claim} (h : p.Private c)
    (x : Word) (valid : c.lhs x = c.rhs)
    (l : Log (Trees.Oracle F)) (D : View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Trees.Limited b (D y)) :
    |p.tape.real l D x - p.tape.simulateFrom l D c.dummy| ≤ ((a:ℝ) + b) / 2^384 := by
  apply p.tape.between l D x c.dummy h.leaves _ prior cap
  obtain ⟨m,hm⟩ := h.fields (x - c.dummy) (by rw [map_sub,valid,c.solves x valid,sub_self])
  rw [map_sub] at hm
  exact ⟨m,hm⟩

/-- The accounting for a public release test does not depend on
which oracle the observer uses. A failed test publishes the same result
on both sides. Charge one only for a released exceptional tape. -/
theorem compareRelease {Ω : Type} (draws : Draw Ω) (release : Ω → Bool)
    (abort : ℝ) (good : Ω → Prop) (actual ideal : Ω → ℝ) {eps : ℝ}
    (pos : 0 ≤ eps) (cap : ∀ z, |actual z - ideal z| ≤ 1)
    (step : ∀ z, good z → |actual z - ideal z| ≤ eps) :
    |draws.mean (fun z => if release z then actual z else abort) -
     draws.mean (fun z => if release z then ideal z else abort)| ≤
      eps + draws.prob (fun z => release z = true ∧ ¬good z) := by
  rw [← Draw.mean_sub]
  refine le_trans (draws.abs_mean_le _) ?_
  rw [← draws.mean_const eps, Draw.prob, ← Draw.mean_add]
  apply Draw.mean_mono
  intro z _
  by_cases pass : release z = true
  · simp only [pass,ite_true,true_and]
    split
    · exact (cap z).trans (le_add_of_nonneg_left pos)
    · rename_i ok
      rw [add_zero]
      exact step z (not_not.mp ok)
  · simp [pass,pos]

/-- For any distribution of challenges, account separately for leaf
guesses and released tapes that fail one of the two conditions. -/
theorem advantage {Ω : Type} (draws : Draw Ω) (plan : Ω → Plan)
    (release : Ω → Bool) (abort : ℝ)
    {c : Claim} (x : Word) (valid : c.lhs x = c.rhs)
    (l : Log (Trees.Oracle F)) (D : Ω → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z y, Trees.Limited b (D z y)) :
    |draws.mean (fun z => if release z then (plan z).tape.real l (D z) x else abort) -
     draws.mean (fun z => if release z then (plan z).tape.simulateFrom l (D z) c.dummy else abort)| ≤
      ((a:ℝ) + b) / 2^384 + draws.prob (fun z => release z = true ∧ ¬(plan z).Private c) := by
  refine compareRelease draws release abort (fun z => (plan z).Private c) _ _ (by positivity)
    ?_ (fun z ok => ok.privacy x valid l (D z) prior (cap z))
  intro z
  unfold Tape.real Tape.simulateFrom
  apply Tape.average
  intro r
  unfold Tape.realAt Tape.idealAt
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _),
     (sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _)⟩

end Ironwood.Privacy.RS.Concrete.Plan
