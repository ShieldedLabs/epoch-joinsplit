module
public import Ironwood.Outer.Adaptive
public import Drift.Folding.Proofs.Disclosure
public import Drift.Folding.Disclosure
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Disclosure works for any source of a single column fixed before sampling.
Only the analysis uses the candidate. A missing candidate earns no credit. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open Drift Binary Folding Finset
open scoped Classical BigOperators

/-- One successful tag in a uniform set of T tags. -/
theorem tagged {A : Type} [Fintype A] {T : ℕ} [NeZero T] (f : A → ℝ) :
    (𝔼 c : Fin T × A, if c.1 = 0 then f c.2 else 0) = (𝔼 a, f a) / T := by
  rw [← univ_product_univ,expect_product,expect_comm]
  simp [expect_eq_sum_div_card, div_eq_mul_inv, ← sum_mul, mul_right_comm]

abbrev queryBits : ℕ := 18

namespace Disclosure

def Price (N k width j : ℕ) (Q : ℝ) :=
  ∀ a : ℕ, (a.descFactorial j : ℝ) *
    (1 - min 1 (((a-k : ℕ) : ℝ) / (2 * (width : ℝ)))) /
    (N.descFactorial j : ℝ) ≤ (2^queryBits : ℝ) / Q

variable {F I : Type} [Field F] [Fintype F] [Fintype I] {s : Shape} {j : ℕ}
    (v : View F I s.m s.depth) (decode : (I → Option F) → Option (Cube s.m F))
    (x : State F s 0)

/-- A fixed table has passed all the outstanding equations and every sampled leaf. -/
def passes (h : Table F s.m 0) (f : Fin j ↪ I) :=
  x.exact h ∧ ∀ i, v.matchesAt x.path h (f i)

def loss (h : Option (Table F s.m 0)) (f : Fin j ↪ I) : ℝ :=
  match h with
  | none => 0
  | some t => if passes v x t f ∧ recover v decode x t = none then 1 - x.best v else 0

theorem nonneg (h) (f : Fin j ↪ I) : 0 ≤ loss v decode x h f := by
  cases h with
  | none => exact le_rfl
  | some =>
    simp only [loss]
    split <;> first | exact le_rfl | exact sub_nonneg.mpr (best_le v x)

/-- After extraction there is no loss. Otherwise the remaining loss is
exactly the distance from the exit score to one. -/
theorem covers (h : Table F s.m 0) (f : Fin j ↪ I) (ok : passes v x h f) :
    1 - (if ∃ t, recover v decode x h = some t ∧ x.pinned v t then 1 else x.best v)
      ≤ loss v decode x (some h) f := by
  cases found : recover v decode x h with
  | none => simp [loss,ok,found]
  | some t =>
    have pin := (recover_valid v decode x h found).1
    simpa [pin] using nonneg v decode x (some h) f

theorem average (h) {d : ℕ} (dec : Corrects v decode d) (dim : d ≤ v.cutoff + 1)
    (price : Price (Fintype.card I) v.cutoff v.width j (q F)) :
    (𝔼 c : Fin (2^queryBits) × (Fin j ↪ I), if c.1 = 0 then loss v decode x h c.2 else 0)
      ≤ 1 / q F := by
  rw [tagged (loss v decode x h),div_le_iff₀ (by positivity), div_mul_eq_mul_div,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  cases h with
  | none => simp [loss,expect_eq_sum_div_card]; positivity
  | some t =>
    by_cases ok : x.exact t ∧ recover v decode x t = none
    · simpa only [loss,passes,ok.1,ok.2,true_and,and_true] using
        (sample_bound v decode dec dim x t ok.1 ok.2 j).trans (price _)
    · have no (f : Fin j ↪ I) : ¬(passes v x t f ∧ recover v decode x t = none) :=
        fun h => ok ⟨h.1.1,h.2⟩
      simp [loss,no,expect_eq_sum_div_card]
      positivity

end Disclosure
end Ironwood.Outer
