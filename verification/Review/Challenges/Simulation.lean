import Review.Challenges.RandomObserver

/-! The actual sender does not consult the privacy proof's release
predicate. Keep the probability of failing that test explicit when
passing from the filtered comparison to the original experiment. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Drift.Probability (Draw)

theorem uniformMean {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (Draw.uniform A).mean f = 𝔼 a, f a := by
  rw [Draw.mean_uniform,expect_eq_sum_div_card,card_univ]

private theorem unfiltered {A : Type} [Fintype A] (pass : A → Bool) (f g : A → ℝ)
    (range : ∀ a, |f a - g a| ≤ 1) {ε : ℝ}
    (filtered : |(𝔼 a, if pass a then f a else 0) -
      (𝔼 a, if pass a then g a else 0)| ≤ ε) :
    |(𝔼 a, f a) - (𝔼 a, g a)| ≤ ε + 𝔼 a, if pass a then 0 else (1:ℝ) := by
  rw [← expect_sub_distrib] at filtered ⊢
  let h := fun a => (if pass a then f a else 0) - (if pass a then g a else 0)
  have rest : |(𝔼 a, (f a - g a)) - 𝔼 a, h a| ≤
      𝔼 a, if pass a then 0 else (1:ℝ) := by
    apply OuterProof.average
    intro a
    cases eq : pass a <;> simp [h,eq,range]
  rw [add_comm ε]
  simpa only [sub_zero] using (abs_sub_le (𝔼 a, (f a - g a)) (𝔼 a, h a) 0).trans
    (add_le_add rest (show |(𝔼 a, h a) - 0| ≤ ε by rw [sub_zero]; exact filtered))

variable (o : Query.Sender) (c : Concrete.Claim) (x : Composition.Word)

def loss := 𝔼 z, if o.release c z then 0 else (1:ℝ)

-- Avoid reducing the enumeration of all possible field draws during unification.
attribute [local irreducible] Forest.advantage Finset.expect

open Commitment
variable (h : History) (clean : h.Clean) (safe : Safe LaneCodec.iv h)

include clean safe in
private theorem deterministic (D : Query.Draws Query.OOD.count → Forest.Observe Concrete.View)
    (valid : ∀ m, c.claim.holds (x + scatter m))
    {q : ℕ} (cap : ∀ z, Forest.Limited q (D z)) (queries : h.length + q ≤ 2^63) :
    |(𝔼 z, 𝔼 m, Forest.actual h (o.plan c z).tape (D z) (x + scatter m)) -
     (𝔼 z, 𝔼 m, Forest.ideal h (o.plan c z).tape (D z) (c.dummy + scatter m))| ≤
     1 / 2^128 + loss o c := by
  have range (z) := Forest.maskedUnit h x (o.plan c z).tape (D z) c.dummy
  simp only [Forest.masked,Forest.fromPublic,uniformMean] at range
  refine unfiltered (o.release c) _ _ range ?_
  simpa only [Forest.advantage,Forest.masked,Forest.fromPublic,uniformMean] using
    (Forest.outerFrom h o c 0 x D clean safe valid cap queries).le

private theorem moveCoins {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 i, f a b i) = 𝔼 i, 𝔼 a, 𝔼 b, f a b i := by
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

include clean safe in
theorem randomPrivacy (f : Query.Draws Query.OOD.count → RandomObserver Concrete.View)
    (valid : ∀ m, c.claim.holds (x + scatter m))
    {q : ℕ} (queries : h.length + q ≤ 2^63) (ok : ∀ z d a b e, Mixed q (f z d a b e)) :
    |(𝔼 z, 𝔼 m, withReal h (o.plan c z).tape (x + scatter m) (f z)) -
     (𝔼 z, 𝔼 m, withSim h (o.plan c z).tape (c.dummy + scatter m) (f z))| ≤
     1 / 2^128 + loss o c := by
  obtain ⟨s,D,cap,law⟩ := fixObserver f ok
  have real (z m) := withReal_eq h (o.plan c z).tape (x + scatter m) (f z) (fun i => D i z) (law z)
  have ideal (z m) := withSim_eq h (o.plan c z).tape (c.dummy + scatter m) (f z) (fun i => D i z) (law z)
  simp only [real,ideal]
  rw [moveCoins,moveCoins (A := Query.Draws Query.OOD.count)]
  exact (OuterProof.average _ _ _ (fun i => deterministic o c x h clean safe (D i) valid (cap i) queries)).trans
    (Fintype.expect_const _).le

variable (ids : Trials) (publicInput : Security.Public) (id : Digest) (l : Online.Log)
  (observe : Outcome → Algo Online.Oracle Bool)

/-- Use a public solution to the equation. Hidden leaves get fresh
digests. The observer shares the compression table with every opening. -/
def simulate :=
  𝔼 z, 𝔼 m, withSim [] (o.plan c z).tape (c.dummy + scatter m)
    (watch o c z ids publicInput id l observe)

private theorem fixedEquation (z : Query.Draws Query.OOD.count) (empty : Online.raw l = []) :
    fieldGame o z x ids publicInput id l observe (fun _ _ => c) =
    withReal [] (o.plan c z).tape x (watch o c z ids publicInput id l observe) := by
  unfold fieldGame withReal
  dsimp only
  rw [(beforeClaim x c o z).1,empty]
  rfl

theorem fieldPrivacy (valid : ∀ m, c.claim.holds (x + scatter m))
    (empty : Online.raw l = []) (cap : ∀ y, Reference.maxCalls (observe y) ≤ 2^63) :
    |(𝔼 m, 𝔼 z, fieldGame o z (x + scatter m) ids publicInput id l observe (fun _ _ => c)) -
      simulate o c ids publicInput id l observe| ≤ 1 / 2^128 + loss o c := by
  rw [expect_comm]
  simp only [fun z m => fixedEquation o c (x + scatter m) ids publicInput id l observe z empty]
  exact randomPrivacy o c x [] .empty (Forest.safeNil _) _ valid
    (q := 2^63) (by simp) fun z => watchMixed o c z ids publicInput id l observe cap

end Review.Fields
