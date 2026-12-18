import Ironwood.Table
import Ironwood.Commitment.History
import Boundary.Ideal

/-! A single random compression table. Evaluating a program on this
table gives the answers of the shared oracle, including repeated calls.
The chronological log is needed only to bound the information exposed. -/
noncomputable section
namespace Review.Raw
open DriftLab FiatShamir.Blake3 Ironwood Commitment
open scoped Classical BigOperators
set_option maxRecDepth 5000

abbrev Oracle := ∀ k : Key, Answer k

variable {A B : Type} (t : Oracle)

def eval : Algo Answer A → A
  | .done a => a
  | .query k f => eval (f (t k))

theorem bind (p : Algo Answer A) (f : A → Algo Answer B) :
    eval t (p.bind f) = eval t (f (eval t p)) := by
  induction p with
  | done => rfl
  | query _ _ ih => simp only [Algo.bind,eval,ih]

def trace (p : Algo Answer A) (h : History := []) := (Table.play t p h).1

theorem trace_bind (p : Algo Answer A) (f : A → Algo Answer B) (h : History) :
    trace t (p.bind f) h = trace t (f (Table.play t p h).2) (trace t p h) := by
  unfold trace
  induction p generalizing h with
  | done => rfl
  | query k next ih =>
    simp only [Algo.bind,Table.play]
    cases h.lookup k <;> exact ih _ _

theorem extendsLog (p : Algo Answer A) (h : History) : h <+: trace t p h := by
  induction p generalizing h with
  | done => exact List.prefix_refl _
  | query k next ih =>
    unfold trace
    rw [Table.play]
    split
    · exact ih _ _
    · exact (List.prefix_append _ _).trans (ih _ _)

theorem length (p : Algo Answer A) (h : History) :
    (trace t p h).length ≤ h.length + Boundary.Reference.maxCalls p := by
  induction p generalizing h with
  | done => exact Nat.le_refl _
  | query k next ih =>
    have step (i : Answer k) (l : History) (len : l.length ≤ h.length + 1) :
        (trace t (next i) l).length ≤ h.length + Boundary.Reference.maxCalls (.query k next) := by
      rw [Boundary.Reference.maxCalls]
      have := Finset.le_sup (f := fun i => Boundary.Reference.maxCalls (next i)) (Finset.mem_univ i)
      exact (ih i l).trans (by omega)
    unfold trace
    rw [Table.play]
    split
    · exact step _ _ (by omega)
    · exact step _ _ (by simp)

def Agrees (h : History) := ∀ k a, h.lookup k = some a → a = t k

theorem empty : Agrees t [] := by simp [Agrees,Log.lookup]

theorem ran (p : Algo Answer A) (h : History) (ok : Agrees t h) :
    Agrees t (trace t p h) ∧ (Table.play t p h).2 = eval t p ∧
    p.replay (trace t p h) = some (eval t p) := by
  induction p generalizing h with
  | done => exact ⟨ok,rfl,rfl⟩
  | query k next ih =>
    let l := if h.lookup k = none then h ++ [⟨k,t k⟩] else h
    have atKey : l.lookup k = some (t k) := by
      unfold l
      split
      · rename_i miss
        rw [Log.lookup_append,miss]
        simp [Log.lookup]
      · rename_i seen
        obtain ⟨a,eq⟩ := Option.ne_none_iff_exists'.mp seen
        exact eq.trans (congrArg some (ok _ _ eq))
    have agree : Agrees t l := by
      intro j a
      by_cases e : k = j
      · subst j
        rw [atKey]
        exact fun u => (Option.some.inj u).symm
      unfold l
      split
      · rw [Log.lookup_append]
        rw [show Log.lookup [⟨k,t k⟩] j = (none : Option (Answer j)) by simp [Log.lookup,e]]
        simp only [Option.or_none]
        exact ok j a
      · exact ok j a
    have step : Table.play t (.query k next) h = Table.play t (next (t k)) l := by
      unfold l
      rw [Table.play]
      cases eq : h.lookup k with
      | none => rfl
      | some a => simp [ok _ _ eq]
    obtain ⟨kept,out,replayed⟩ := ih (t k) l agree
    have hit : (trace t (next (t k)) l).lookup k = some (t k) := by
      obtain ⟨u,eq⟩ := extendsLog t (next (t k)) l
      rw [← eq,Log.lookup_append,atKey]
      rfl
    unfold trace
    rw [step,eval,Algo.replay]
    exact ⟨kept,out,by change (Log.lookup (trace t _ l) k).bind _ = _; rw [hit]; exact replayed⟩

private theorem tableLaw {Q : Type} {O : Q → Type} [DecidableEq Q] [Fintype Q]
    [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (p : Algo O A) (pay : Log O → A → ℝ) (inst : Fintype (∀ i, O i)) :
    let _ := inst
    p.expect [] pay = 𝔼 f, Function.uncurry pay (Table.play f p []) := by
  rw [Table.law]
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

theorem law (p : Algo Answer A) (pay : History → A → ℝ) :
    p.expect [] pay = 𝔼 t : Oracle, pay (trace t p) (eval t p) := by
  rw [tableLaw p pay (inferInstance : Fintype Oracle)]
  have eq (f : Oracle) : Function.uncurry pay (Table.play f p []) = pay (trace f p) (eval f p) := by
    unfold Function.uncurry
    rw [(ran f p [] (empty f)).2.1]
    rfl
  simp only [eq]


theorem same (u : Oracle) (p : Algo Answer A)
    (agree : ∀ e ∈ trace t p, u e.input = t e.input) :
    eval u p = eval t p := by
  have aux (q : Algo Answer A) (a : A) (ok : q.replay (trace t p) = some a) : eval u q = a := by
    induction q with
    | done x => exact Option.some.inj ok
    | query k next ih =>
      rw [Algo.replay,Option.bind_eq_some_iff] at ok
      obtain ⟨b,hit,out⟩ := ok
      rw [eval,show u k = b from (agree _ (Log.mem_of_lookup hit)).trans
        ((ran t p [] (empty t)).1 k b hit).symm]
      exact ih b out
  exact aux p _ (ran t p [] (empty t)).2.2

end Review.Raw
