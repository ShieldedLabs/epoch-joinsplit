import Review.Challenges.TestLoss

/-! Union bounds in units of one field guess. The events may use
overlapping coordinates of the same random tape. -/
noncomputable section
namespace Review.Fields.Tests
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
open Query Drift.Coding
attribute [local irreducible] Finset.expect

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {n m : ℕ}

def miss (ok : Prop) : ℝ := @ite ℝ (¬ok) (Classical.propDecidable _) 1 0

def Bound (P : A → Prop) (n : ℕ) : Prop :=
  (𝔼 x, miss (P x)) ≤ (n : ℝ) / 2^128

namespace Bound

theorem weaken {P Q : A → Prop} (h : Bound P n) (step : ∀ a, P a → Q a) : Bound Q n := by
  refine le_trans ?_ h
  apply expect_le_expect
  intro a _
  by_cases ok : P a
  · simp [miss,ok,step a ok]
  simp [miss,ok]; split <;> simp

theorem both {P Q : A → Prop} (p : Bound P n) (q : Bound Q m) :
    Bound (fun a => P a ∧ Q a) (n+m) := by
  unfold Bound
  rw [Nat.cast_add,add_div]
  refine le_trans ?_ (add_le_add p q)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro a _
  by_cases u : P a <;> by_cases v : Q a <;> simp [miss,u,v]

theorem all (P : I → A → Prop) (h : ∀ i, Bound (P i) n) :
    Bound (fun x => ∀ i, P i x) (Fintype.card I * n) := by
  unfold Bound
  change chance (fun a => ¬ ∀ i, P i a) ≤ _
  simp only [not_forall]
  refine (union_bound (fun i x => ¬P i x)).trans ?_
  refine (sum_le_sum fun i _ => h i).trans ?_
  simp [mul_div_assoc]

theorem left [Nonempty B] {P : A → Prop} (h : Bound P n) :
    Bound (fun x : A × B => P x.1) n := by
  unfold Bound at *
  rw [← univ_product_univ,expect_product]
  simpa only [Fintype.expect_const] using h

theorem right [Nonempty A] {P : B → Prop} (h : Bound P n) :
    Bound (fun x : A × B => P x.2) n := by
  unfold Bound at *
  rw [← univ_product_univ,expect_product]
  simpa only [Fintype.expect_const] using h

theorem marginal [dec : DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (i : I) (g : D i → ℝ) : (𝔼 t : ∀ j, D j, g (t i)) = 𝔼 y, g y := by
  cases Subsingleton.elim (Classical.typeDecidableEq I) dec
  exact Post.marginal i g

theorem atIndex [dec : DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (i : I) {P : D i → Prop} (h : Bound P n) :
    Bound (fun x : ∀ j, D j => P (x i)) n := by
  exact (marginal (D := D) i (fun y => miss (P y))).le.trans h

theorem avoid (a : F) : Bound (fun r => r ≠ a) 1 := by
  unfold Bound
  have h := Drift.Probability.Draw.prob_uniform_eq a
  rw [Drift.Probability.Draw.prob,uniformMean,Inner.card_gf128,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [Nat.cast_one,one_div,← h]
  apply expect_le_expect
  intro x _
  by_cases eq : x = a <;> simp [miss,eq]

end Bound
end Review.Fields.Tests
