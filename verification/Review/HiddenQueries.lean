import Review.Observer

/-! If the first algorithm keeps its entire output private, it has
no effect on the second algorithm's result distribution. Both use
the same lazy oracle, which need not have a finite key space. -/
noncomputable section
namespace Review.OuterProof
open DriftLab Finset
open scoped BigOperators

variable {K A B : Type} {O : K → Type} [DecidableEq K]
  [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
  (q : Algo O B) (f : B → ℝ) (h : Log O)

private theorem sameTable (l : Log O) (same : ∀ i, h.lookup i = l.lookup i) :
    q.expect h (fun _ => f) = q.expect l (fun _ => f) := by
  induction q generalizing h l with
  | done => rfl
  | query j next ih =>
    rw [Algo.expect,Algo.expect,same]
    cases l.lookup j with
    | some y => exact ih y h l same
    | none =>
      apply expect_congr rfl
      intro y _
      apply ih
      intro i
      rw [Log.lookup_append,Log.lookup_append,same]

private theorem prefill (i : K) (fresh : h.lookup i = none) :
    (𝔼 x : O i, q.expect (h ++ [⟨i,x⟩]) (fun _ => f)) = q.expect h (fun _ => f) := by
  induction q generalizing h with
  | done => simp only [Algo.expect,Fintype.expect_const]
  | query j next ih =>
    by_cases eq : i = j
    · subst j
      simp only [Algo.expect,Log.lookup_append,fresh,Option.none_or]
      simp [Log.lookup]
    have other (x : O i) : Log.lookup (h ++ [⟨i,x⟩]) j = h.lookup j := by
      rw [Log.lookup_append]
      simp [Log.lookup,eq]
    simp only [Algo.expect,other]
    cases h.lookup j with
    | some y => exact ih y h fresh
    | none =>
      rw [expect_comm]
      apply expect_congr rfl
      intro y _
      have miss : Log.lookup (h ++ [⟨j,y⟩]) i = none := by
        rw [Log.lookup_append,fresh]
        simp [Log.lookup,Ne.symm eq]
      refine Eq.trans ?_ (ih y _ miss)
      apply expect_congr rfl
      intro x _
      apply sameTable
      intro k
      simp only [Log.lookup_append]
      by_cases hit : i = k
      · subst k
        simp [Log.lookup,Ne.symm eq]
      simp [Log.lookup,hit]

theorem hiddenQueries (p : Algo O A) :
    (p.expect h fun l _ => q.expect l (fun _ => f)) = q.expect h (fun _ => f) := by
  induction p generalizing h with
  | done => rfl
  | query i next ih =>
    rw [Algo.expect]
    cases hit : h.lookup i with
    | some x => exact ih x h
    | none =>
      exact (expect_congr rfl fun x _ => ih x _).trans (prefill q f h i hit)

end Review.OuterProof
