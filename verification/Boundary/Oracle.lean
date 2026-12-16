import Security.Verifier
import Security.Verifier
import library.FiatShamir.Blake3
import library.Lemmas
import Mathlib.Algebra.Order.BigOperators.Expect

/-! The raw game in the specification has exactly DriftLab's random
compression semantics. This change of presentation does not assign independent
answers to structured trials. That requires a Fiat–Shamir argument. -/
noncomputable section
namespace Ironwood.Boundary.Raw
open DriftLab Ironwood.Security
open scoped Classical

abbrev O := FiatShamir.Blake3.Answer
variable {X : Type}

def program : Game X → Algo O X
  | .done x => .done x
  | .ask k next => .query k fun a => program (next a)

def history (l : Log O) : History := l.map fun e => (e.input,e.output)

theorem same (l : Log O) (k : Key) : l.lookup k = lookup (history l) k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨i,x⟩ := e
    by_cases eq : i = k
    · subst i; simp [Log.lookup,history,lookup]
    · simpa [Log.lookup,history,lookup,eq] using ih

theorem mean (g : Game X) (l : Log O) (pay : History → X → ℝ) :
    (program g).expect l (fun t => pay (history t)) = g.mean (history l) pay := by
  induction g generalizing l with
  | done => rfl
  | ask k next ih =>
    rw [program,Algo.expect,Game.mean,same]
    cases lookup (history l) k with
    | some a => exact ih a l
    | none =>
      apply Finset.expect_congr rfl
      intro a _
      refine (ih a (l ++ [⟨k,a⟩])).trans ?_
      exact congrArg (fun h => (next a).mean h pay) (List.map_append (f := fun e : Entry O => (e.input,e.output)) (l₁ := l) (l₂ := [⟨k,a⟩]))

def run (v : Verify) (u : Setup) (a : Game (Public × Proof)) :=
  (program a).bind fun (x,p) => (program (v u x p)).bind fun ok => .done (x,p,ok)

private theorem bounded (g : Game X) {q : ℕ} (cap : g.within q) (l : Log O)
    (pay : Log O → X → ℝ) {b : ℝ} (bound : ∀ t x, t.length ≤ l.length + q → pay t x ≤ b) :
    (program g).expect l pay ≤ b := by
  induction g generalizing l q with
  | done x => exact bound l x (Nat.le_add_right _ _)
  | ask k next ih =>
    cases q with
    | zero => exact False.elim cap
    | succ n =>
      rw [program, Algo.expect]
      split
      · exact ih _ (cap _) _ (fun t x h => bound t x (by omega))
      · apply Finset.expect_le Finset.univ_nonempty
        intro a _
        exact ih _ (cap _) _ (fun t x h => bound t x (by simp at h; omega))

theorem cost {v : Verify} {u : Setup} (limits : VerifierLimits v u)
    {a : Game (Public × Proof)} {q : ℕ} (cap : a.within q)
    (pay : Log O → ℝ) {b : ℝ} (bound : ∀ l, l.length ≤ q + verifierCalls → pay l ≤ b) :
    (run v u a).expect [] (fun l _ => pay l) ≤ b := by
  rw [run,Algo.expect_bind]
  apply bounded a cap
  rintro l ⟨x,p⟩ hl
  simp only [List.length_nil,zero_add] at hl
  rw [Algo.expect_bind]
  apply bounded _ (limits x p).1
  intro t _ h
  exact bound t (by omega)

theorem combined (v : Verify) (u : Setup) (a : Game (Public × Proof))
    (test : History → Public → Proof → Bool → Prop) :
    (run v u a).prob (fun l (x,p,b) => test (history l) x p b) =
    a.mean [] (fun h (x,p) => (v u x p).mean h fun l ok => indicator (test l x p ok)) := by
  rw [run,Algo.prob,Algo.expect_bind]
  refine Eq.trans ?_ (mean a [] _)
  apply congrArg ((program a).expect [])
  funext h z
  obtain ⟨x,p⟩ := z
  dsimp only
  rw [Algo.expect_bind]
  exact mean (v u x p) h fun l ok => indicator (test l x p ok)

-- Programming a previously visible key cannot change its answer.
theorem preserves {h : History} {k : Key} {a : Answer} (seen : lookup h k = some a)
    (patch : History) : lookup (h ++ patch) k = some a := by
  unfold lookup at *
  rw [List.findSome?_append, seen]
  rfl

end Ironwood.Boundary.Raw
