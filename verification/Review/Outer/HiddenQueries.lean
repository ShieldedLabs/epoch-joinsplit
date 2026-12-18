import Review.Outer.Observer

/-! If the first algorithm keeps its entire output private, it has
no effect on the second algorithm's result distribution. Both use
the same lazy oracle, which need not have a finite key space. -/
noncomputable section
namespace Review.OuterProof
open Drift Finset
open scoped BigOperators

variable {K A B C : Type} {O : K → Type} [DecidableEq K]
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

private theorem oneQuery (i : K) (g : O i → B → Algo O C) (pay : C → ℝ) :
    (Algo.query i fun x => q.bind (g x)).expect h (fun _ => pay) =
      (q.bind fun b => Algo.query i fun x => g x b).expect h (fun _ => pay) := by
  induction q generalizing h with
  | done => rfl
  | query j next ih =>
    by_cases eq : i = j
    · subst j
      simp only [Algo.bind,Algo.expect]
      cases hit : h.lookup i with
      | some y =>
        simpa only [Algo.expect,hit] using ih y h
      | none =>
        apply expect_congr rfl
        intro x _
        have found : Log.lookup (h ++ [⟨i,x⟩]) i = some x := by
          rw [Log.lookup_append,hit]; simp [Log.lookup]
        rw [← ih x,Algo.expect,found]
    have other {a b : K} (ne : a ≠ b) (x : O a) :
        Log.lookup (h ++ [⟨a,x⟩]) b = h.lookup b := by
      rw [Log.lookup_append]
      simp [Log.lookup,ne]
    simp only [Algo.bind,Algo.expect]
    cases hi : h.lookup i with
    | some x =>
      cases hj : h.lookup j with
      | some y => simpa only [Algo.expect,hi] using ih y h
      | none =>
        apply expect_congr rfl
        intro y _
        rw [← ih y,Algo.expect,other (Ne.symm eq),hi]
    | none =>
      simp only [other eq]
      cases hj : h.lookup j with
      | some y => simpa only [Algo.expect,hi] using ih y h
      | none =>
        rw [expect_comm]
        apply expect_congr rfl
        intro y _
        rw [← ih y,Algo.expect,other (Ne.symm eq),hi]
        apply expect_congr rfl
        intro x _
        apply sameTable
        intro k
        simp only [Log.lookup_append]
        by_cases hit : i = k
        · subst k
          simp [Log.lookup,Ne.symm eq]
        simp [Log.lookup,hit]

/-- Swap two adaptive computations whose inputs are fixed before either
runs. The continuation may use both results and query the same oracle. -/
theorem exchangeQueries (p : Algo O A) (g : A → B → Algo O C) (pay : C → ℝ) :
    (p.bind fun a => q.bind (g a)).expect h (fun _ => pay) =
    (q.bind fun b => p.bind fun a => g a b).expect h (fun _ => pay) := by
  induction p generalizing h with
  | done => rfl
  | query i next ih =>
    simp only [Algo.bind]
    rw [← oneQuery]
    simp only [Algo.expect,ih]

theorem hiddenQueries (p : Algo O A) :
    (p.expect h fun l _ => q.expect l (fun _ => f)) = q.expect h (fun _ => f) := by
  have const (b : B) (l : Log O) : (p.expect l fun _ _ => f b) = f b := by
    induction p generalizing l with
    | done => rfl
    | query i next ih =>
      rw [Algo.expect]
      split
      · apply ih
      simp only [ih,Fintype.expect_const]
  simpa only [Algo.expect_bind,Algo.expect,const] using
    exchangeQueries q h p (fun _ b => .done b) f

end Review.OuterProof
