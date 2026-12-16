import Security.Verifier
import Security.Verifier
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.NormNum

/-! The public experiment and the decoder use the same typed inputs. -/
noncomputable section
namespace Ironwood.Boundary
open Security
open scoped Classical

abbrev Decoder := Extractor

theorem mean_mono {α : Type} {g : Game α} {q : ℕ} (cap : g.within q)
    (h : History) {p r : History → α → ℝ}
    (le : ∀ l x, l.length ≤ h.length + q → p l x ≤ r l x) :
    g.mean h p ≤ g.mean h r := by
  induction g generalizing h q with
  | done x => exact le h x (Nat.le_add_right _ _)
  | ask k next ih =>
    cases q with
    | zero => exact False.elim cap
    | succ q =>
      rw [Game.mean, Game.mean]
      split
      · exact ih _ (cap _) _ fun l x len => le l x (by omega)
      · apply Finset.expect_le_expect
        intro a _
        exact ih _ (cap _) _ fun l x len => le l x (by simp at len; omega)

/-- Compare failure events only on inputs which can reach acceptance.
Repeated calls cost budget even though they do not extend the history. -/
theorem failure_mono {v : Verify} {u : Setup} (limits : VerifierLimits v u)
    {a : Game (Public × Proof)} {q : ℕ} (cap : a.within q)
    {P Q : Public → Proof → History → Prop}
    (imp : ∀ x π l, π.size ≤ 83564 → l.length ≤ q + verifierCalls → Q x π l → P x π l) :
    a.mean [] (fun h (x,π) => (v u x π).mean h fun l ok =>
      indicator (ok = true ∧ ¬P x π l)) ≤
    a.mean [] (fun h (x,π) => (v u x π).mean h fun l ok =>
      indicator (ok = true ∧ ¬Q x π l)) := by
  apply mean_mono cap
  rintro h ⟨x,π⟩ len
  simp only [List.length_nil,zero_add] at len
  by_cases size : π.size ≤ 83564
  · apply mean_mono (limits x π).1
    intro l ok bound
    have step := imp x π l size (bound.trans (Nat.add_le_add_right len _))
    unfold indicator
    split
    · next yes => rw [ite_eq_left ⟨yes.1, mt step yes.2⟩]
    · split <;> norm_num
  · simp [(limits x π).2 (lt_of_not_ge size), Game.mean, indicator]

private theorem mean_le_one {α : Type} (g : Game α) (h : History)
    {p : History → α → ℝ} (le : ∀ l x, p l x ≤ 1) : g.mean h p ≤ 1 := by
  induction g generalizing h with
  | done x => exact le h x
  | ask k next ih =>
    rw [Game.mean]
    split
    · exact ih _ _
    · exact Finset.expect_le Finset.univ_nonempty fun a _ => ih a _

/-- The review claim quantifies over all natural budgets. When its first
error term reaches one it imposes no further simulation or decoding obligation. -/
theorem knowledge_of_bounded {v : Verify} {u : Setup} {q : ℕ} {e : Extractor}
    (prove : q + verifierCalls < 2^128 → Knowledge v u q e) : Knowledge v u q e := by
  rcases lt_or_ge (q + verifierCalls) (2^128) with small | big
  · exact prove small
  have large : 1 ≤ knowledgeError q := by
    unfold knowledgeError
    dsimp only
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by norm_num),one_mul]
    exact_mod_cast big
  intro a _
  refine le_trans (mean_le_one a [] ?_) large
  rintro h ⟨x,π⟩
  apply mean_le_one
  intro l ok
  unfold indicator
  split <;> norm_num

end Ironwood.Boundary
