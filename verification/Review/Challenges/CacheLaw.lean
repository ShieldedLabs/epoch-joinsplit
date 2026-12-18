import Review.Challenges.Logged
import Review.Outer.HiddenQueries

/-! Equality of scored release histories transfers to every initial
oracle cache. A repeated query has one admissible reply. Its weight
cancels the uniform sampling factor in the independent log. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary OuterProof Finset
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5000

variable {Q A : Type} {O : Q → Type} [∀ q, Fintype (O q)]

theorem loggedScale (p : Algo O A) (d : ℝ) (f : Log O → A → ℝ) :
    logged p (fun l x => d * f l x) = d * logged p f := by
  induction p generalizing f with
  | done => rfl
  | query i next ih =>
    rw [logged,logged,mul_expect]
    exact expect_congr rfl fun y _ => ih y (fun l => f (⟨i,y⟩ :: l))

variable [DecidableEq Q] [∀ q, Nonempty (O q)]

def adjust (h : Log O) : Log O → (Log O → ℝ) → ℝ
  | [],f => f h
  | ⟨i,y⟩ :: l,f =>
    match h.lookup i with
    | none => adjust (h ++ [⟨i,y⟩]) l f
    | some z => (if y = z then (Fintype.card (O i) : ℝ) else 0) * adjust h l f

theorem cached (p : Algo O A) (h : Log O) (f : Log O → A → ℝ) :
    p.expect h f = logged p fun l x => adjust h l (fun k => f k x) := by
  induction p generalizing h with
  | done => rfl
  | query i next ih =>
    rw [Algo.expect,logged]
    cases hit : h.lookup i with
    | none => simp only [adjust,hit,ih]
    | some z =>
      simp only [adjust,hit,loggedScale,← ih]
      rw [expect_eq_sum_div_card,sum_eq_single_of_mem z (mem_univ z)]
      · rw [ite_eq_left rfl,card_univ,mul_div_cancel_left₀ _ (by positivity)]
      · intro y _ ne
        rw [ite_eq_right ne,zero_mul]

theorem expectDiff (p : Algo O A) (h : Log O) (f g : Log O → A → ℝ) :
    p.expect h f - p.expect h g = p.expect h (fun l x => f l x - g l x) := by
  induction p generalizing h with
  | done => rfl
  | query i next ih =>
    simp only [Algo.expect]
    split
    · exact ih _ _
    · simp only [← expect_sub_distrib,ih]

omit [∀ q, Nonempty (O q)] in
private theorem adjustZero (h l : Log O) : adjust h l (fun _ => 0) = 0 := by
  induction l generalizing h with
  | nil => rfl
  | cons e l ih => cases e; rw [adjust]; split <;> simp only [ih,mul_zero]

/-- Compare a real observation with one that always reports a refusal.
The latter makes the same observer calls on the original cache. -/
theorem centered (s : Check O A) (h : Log O) (after : Option A → Algo O Bool) :
    (s.run.expect h fun l y => (after y).expect l fun _ yes => if yes then 1 else 0) -
      (after none).expect h (fun _ yes => if yes then 1 else 0) =
    released s fun l y => adjust h l fun k =>
      (after (some y)).expect k (fun _ yes => if yes then 1 else 0) -
      (after none).expect k (fun _ yes => if yes then 1 else 0) := by
  rw [← hiddenQueries (after none) (fun yes => if yes then 1 else 0) h s.run,
    expectDiff,cached,released]
  congr 1
  funext l y
  cases y <;> simp only [Option.elim_none,Option.elim_some,sub_self,adjustZero]

end Review.Fields
