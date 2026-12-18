import Review.Rank.Sampler

/-! Recover a single finite distribution from the continuation-based
simulator. Every random choice here precedes the call to the observer. -/
noncomputable section
namespace Review.Prefix.Rank
open Drift Ironwood Boundary Outer Binary Folding OuterProof Fields Finset Privacy.RS
open Privacy.RS.Concrete Commitment
open FiatShamir.Blake3 (Digest Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 210000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

namespace Sampled
variable {d : Digest} {h : Online.Log}

private theorem search {I A : Type} [Fintype A] [Nonempty A] {n : ℕ} [NeZero n]
    (ids : List I) (pay : Follow → SearchTape I n A → ℝ)
    (ok : ∀ t, Sampled d h (fun a => pay a t)) :
    Sampled d h (fun a => SearchTape.draw ids (pay a) (fun _ => 0)) := by
  induction ids generalizing pay with
  | nil => simp only [SearchTape.draw]; exact zero
  | cons i ids ih =>
    simp only [SearchTape.draw]
    apply mean; intro b
    by_cases hit : b = 0
    · simp only [ite_eq_left hit]; apply ok
    simp only [ite_eq_right hit]
    apply mean; intro y
    apply ih; exact fun _ => ok _

private theorem jobs {s : Schedule} (ids : List (Nonce s.shape)) (n : ℕ)
    (pay : Follow → Jobs s n → ℝ) (ok : ∀ u, Sampled d h (fun a => pay a u)) :
    Sampled d h (fun a => work ids n (pay a)) := by
  induction n with
  | zero => simp only [work]; apply ok
  | succ n ih =>
    simp only [work]
    apply search; intro t
    apply ih; exact fun _ => ok _

private theorem links {s t : Schedule} [Nonempty (Query.Sample s)] (ids : List Link.Trial)
    (nonces : List (Nonce t.shape)) (x : State F s.shape 0)
    (pay : Follow → Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ)
    (ok : ∀ u i j v, Sampled d h (fun a => pay a u i j v)) :
    Sampled d h (fun a => linkWork ids nonces x (pay a)) := by
  unfold linkWork
  by_cases nz : Projection.coefficient x.path ≠ 0
  · simp only [ite_eq_left nz]
    apply mean; intro u
    apply search; intro i
    apply search; intro j
    apply jobs; exact ok u i j
  simp only [ite_eq_right nz]; exact zero

private theorem oracle {A : Type} (p : Algo Answer A) (r : History)
    (pay : Follow → History → A → ℝ) (prior : Online.raw h <+: r)
    (ok : ∀ l x, Online.raw h <+: l → Sampled d h (fun a => pay a l x)) :
    Sampled d h (fun a => p.expect r (pay a)) := by
  induction p generalizing r with
  | done => exact ok _ _ prior
  | query i next ih =>
    simp only [Algo.expect]
    cases r.lookup i with
    | some y => exact ih y r prior
    | none =>
      apply mean; intro y
      exact ih y _ (prior.trans (List.prefix_append ..))

open Outer.Family in
private theorem preserves (r : History) (prior : Online.raw h <+: r) (l t : Online.Log) :
    Preserves h (resumeLog (h ++ l ++ t) r) := by
  rintro ⟨c,k⟩ y hit
  have split := resumeLog_split (h ++ l ++ t) r
  by_cases eq : c = .raw
  · subst c
    rw [← Family.lookup] at hit ⊢
    have raw := split.raw
    unfold Online.raw at raw
    rw [raw]
    obtain ⟨tail,rfl⟩ := prior
    unfold Online.raw
    rw [Log.lookup_append,hit]; rfl
  rw [← Family.lookup,split.other c eq,Family.lookup,Log.lookup_append,Log.lookup_append,hit]
  rfl

private theorem observe (d : Digest) (α : F) (p : Reference.Proof)
    (l : Online.Log) (kept : Preserves h l) :
    Sampled d h (fun a => yes l (publish (only a) α d (some p))) := by
  unfold publish
  by_cases nz : α ≠ 0
  · simp only [ite_eq_left nz,only]
    cases release (some p) with
    | none => exact zero
    | some u => exact proof u l kept
  simp only [ite_eq_right nz]; exact zero

private theorem path (x : Security.Public) (d : Digest) (h : Online.Log)
    (I : Composition.Circuit) (L : Composition.Layout) (s : Path) (t : Batching.Tape)
    (parent : Privacy.Trees.Parent) :
    Sampled d h (fun a => pathSim x d h I L s t (only a) parent) := by
  unfold pathSim simulated withSim
  iterate 5 apply mean; intro _
  apply oracle _ _ _ (List.prefix_refl _); intro r₁ a h₁
  apply oracle _ _ _ h₁; intro r₂ b h₂
  apply oracle _ _ _ h₂; intro r₃ c h₃
  unfold watchPath watch publicWork
  dsimp only
  apply jobs; intro u
  apply links; intro aux i f v
  apply links; intro aux' j g r
  unfold endWork
  split
  swap; · exact zero
  apply mean; intro aux''
  apply search; intro k
  exact observe _ _ _ _ (preserves _ h₃ _ _)

private theorem loggedLaw {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (p : Algo O A) (pay : Follow → Log O → A → ℝ)
    (ok : ∀ l y, Sampled d h (fun a => pay a l y)) : Sampled d h (fun a => logged p (pay a)) := by
  induction p generalizing pay with
  | done => exact ok [] _
  | query i next ih =>
    simp only [logged]
    apply mean; intro y
    apply ih; exact fun _ _ => ok _ _

private theorem releaseLaw {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (p : Check O A) (pay : Follow → Log O → A → ℝ)
    (ok : ∀ l y, Sampled d h (fun a => pay a l y)) : Sampled d h (fun a => released p (pay a)) := by
  unfold released
  apply loggedLaw
  rintro l (_|y)
  · exact zero
  exact ok l y

attribute [local irreducible] InnerSender.simulate logged pathSim Sampled
private theorem samples (I : Composition.Circuit) (pay : Follow → Path → Batching.Tape → ℝ)
    (ok : ∀ s t, Sampled d h (fun a => pay a s t)) :
    Sampled d h (fun a => sample I (pay a)) := by
  unfold sample
  apply mean; intro y
  apply releaseLaw; intro l r
  apply mean; intro u
  by_cases nz : u ≠ 0
  · simp only [ite_eq_left nz]
    apply mean; intro ad
    apply search; intro t
    exact ok _ _
  simp only [ite_eq_right nz]; exact zero

theorem publication {C : R1CS.ChipCircuit} (x : Security.Public) (p : Placement.Checked)
    (d : Digest) (dims : Dimensions C) (h : Online.Log) (parent : Privacy.Trees.Parent) :
    Sampled d h (fun a => published x p d a dims h parent) := by
  unfold published
  apply samples
  intro s t
  exact path _ _ _ _ _ _ _ _

end Sampled
end Review.Prefix.Rank
