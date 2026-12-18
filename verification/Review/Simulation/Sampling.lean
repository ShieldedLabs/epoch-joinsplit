import Review.Observation
import Review.Challenges.TestBound
import Review.Simulation.PathDraw

/-! A released distribution can be implemented by a single finite sampler.
Every random choice precedes the observer, and every published log
retains the replies already given to that observer. -/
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

abbrev Continuation (P : Type) := Digest → Option P → Algo Online.Oracle Bool

variable {P : Type} {h : Online.Log} (d : Digest)

def Sampler.published (s : Sampler P h) (after : Continuation P) :=
  𝔼 i, (s.draw i).elim 0 fun (p,l) => yes l.val (after d (some p))

theorem Sampler.total (s : Sampler P h) (after : Continuation P) :
    s.run d after = s.published d after +
      (1 - s.published d (fun _ _ => .done true)) * yes h (after d none) := by
  unfold run published
  rw [← Fintype.expect_const (ι := s.Coins) (1:ℝ),← expect_sub_distrib,expect_mul,← expect_add_distrib]
  apply expect_congr rfl
  intro i _
  cases s.draw i with
  | none => simp
  | some a => rcases a with ⟨p,l⟩; simp [yes,Algo.expect]

def Sampled (P : Type) (h : Online.Log) (f : Continuation P → ℝ) :=
  ∃ s : Sampler P h, ∀ a, f a = s.published d a

variable {d}

theorem Sampled.zero : Sampled d P h (fun _ => 0) := by
  refine ⟨{ Coins := Unit, draw := fun _ => none },fun a => ?_⟩
  simp [Sampler.published]

theorem Sampled.proof (p : P) (l : Online.Log) (ok : Preserves h l) :
    Sampled d P h (fun a => yes l (a d (some p))) := by
  refine ⟨{ Coins := Unit, draw := fun _ => some (p,⟨l,ok⟩) },fun a => ?_⟩
  simp [Sampler.published]

theorem Sampled.mean {I : Type} [Fintype I] [Nonempty I] {f : Continuation P → I → ℝ}
    (ok : ∀ i, Sampled d P h (fun a => f a i)) : Sampled d P h (fun a => 𝔼 i, f a i) := by
  choose s eq using ok
  let mix : Sampler P h := {
    Coins := I × (∀ i, (s i).Coins)
    draw := fun (i,u) => (s i).draw (u i) }
  refine ⟨mix,fun a => ?_⟩
  simp only [eq,Sampler.published,mix]
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro i _
  exact (Fields.Tests.Bound.marginal (D := fun j => (s j).Coins) i
    (fun u => ((s i).draw u).elim 0 fun (p,l) => yes l.val (a d (some p)))).symm

namespace Sampled
theorem search {I A : Type} [Fintype A] [Nonempty A] {n : ℕ} [NeZero n]
    (ids : List I) (pay : Continuation P → SearchTape I n A → ℝ)
    (ok : ∀ t, Sampled d P h (fun a => pay a t)) :
    Sampled d P h (fun a => SearchTape.draw ids (pay a) (fun _ => 0)) := by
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

theorem jobs {s : Schedule} (ids : List (Nonce s.shape)) (n : ℕ)
    (pay : Continuation P → Jobs s n → ℝ) (ok : ∀ u, Sampled d P h (fun a => pay a u)) :
    Sampled d P h (fun a => work ids n (pay a)) := by
  induction n with
  | zero => simp only [work]; apply ok
  | succ n ih =>
    simp only [work]
    apply search; intro t
    apply ih; exact fun _ => ok _

theorem oracle {A : Type} (p : Algo Answer A) (r : History)
    (pay : Continuation P → History → A → ℝ) (prior : Online.raw h <+: r)
    (ok : ∀ l x, Online.raw h <+: l → Sampled d P h (fun a => pay a l x)) :
    Sampled d P h (fun a => p.expect r (pay a)) := by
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
theorem preserves (r : History) (prior : Online.raw h <+: r) (l t : Online.Log) :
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

theorem loggedLaw {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (p : Algo O A) (pay : Continuation P → Log O → A → ℝ)
    (ok : ∀ l y, Sampled d P h (fun a => pay a l y)) : Sampled d P h (fun a => logged p (pay a)) := by
  induction p generalizing pay with
  | done => exact ok [] _
  | query i next ih =>
    simp only [logged]
    apply mean; intro y
    apply ih; exact fun _ _ => ok _ _

theorem releaseLaw {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (p : Check O A) (pay : Continuation P → Log O → A → ℝ)
    (ok : ∀ l y, Sampled d P h (fun a => pay a l y)) : Sampled d P h (fun a => released p (pay a)) := by
  unfold released
  apply loggedLaw
  rintro l (_|y)
  · exact zero
  exact ok l y

attribute [local irreducible] InnerSender.simulate logged Sampled
theorem samples (I : Composition.Circuit) (pay : Continuation P → Path → Batching.Tape → ℝ)
    (ok : ∀ s t, Sampled d P h (fun a => pay a s t)) :
    Sampled d P h (fun a => sample I (pay a)) := by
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

end Sampled
end Review.Prefix.Rank
