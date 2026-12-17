import Security.Verifier
import Boundary.Compression.Accounting
import Boundary.Compression.Transfer

/-! Ordinary replay accepts logs with extra keys or in an arbitrary
order. Executions here track exactly the fresh entries made by the
program, so a cost proof never has to pay for arbitrary extra keys. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab
open scoped Classical BigOperators

section
variable {Q X : Type} {O : Q → Type} [DecidableEq Q]

inductive Executes : Algo O X → Log O → Log O → X → Prop
  | done (x : X) (h : Log O) : Executes (.done x) h h x
  | hit {k : Q} {next : O k → Algo O X} {h l a x} (seen : Log.lookup h k = some a)
      (rest : Executes (next a) h l x) : Executes (.query k next) h l x
  | miss {k : Q} {next : O k → Algo O X} {h l a x} (fresh : Log.lookup h k = none)
      (rest : Executes (next a) (h ++ [⟨k,a⟩]) l x) : Executes (.query k next) h l x

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

theorem expect_execution (p : Algo O X) (h : Log O) {a b : Log O → X → ℝ}
    (le : ∀ l x, Executes p h l x → a l x ≤ b l x) : p.expect h a ≤ p.expect h b := by
  induction p generalizing h with
  | done x => exact le _ _ (.done x h)
  | query k next ih =>
    rw [Algo.expect,Algo.expect]
    cases eq : h.lookup k with
    | some a => exact ih a h fun l x ok => le l x (.hit eq ok)
    | none =>
      apply Finset.expect_le_expect
      intro a _
      exact ih a _ fun l x ok => le l x (.miss eq ok)

theorem constant (p : Algo O X) (h : Log O) (c : ℝ) :
    p.expect h (fun _ _ => c) = c := by
  induction p generalizing h with
  | done => rfl
  | query k next ih =>
    rw [Algo.expect]
    split <;> simp only [ih,Fintype.expect_const]

end

theorem Tally.expected {X : Type} (p : Algo Online.Oracle X) (n : ℕ)
    (count : ∀ h x, Executes p [] h x → ∃ r s, Tally h r s ∧ r ≤ n ∧ s ≤ n) :
    p.expect [] (fun h _ => Composition.bound h) ≤ Composition.ceiling n := by
  refine le_trans (expect_execution p [] (b := fun _ _ => Composition.ceiling n) ?_)
    (constant ..).le
  intro h x path
  obtain ⟨r,s,paid,hr,hs⟩ := count h x path
  exact paid.cost hr hs

def faithful (p : Algo Online.Oracle View) (domain : Security.Digest) (h : Online.Log) (z : View) :=
  Executes p [] h z ∧ ¬Entry.Bad domain (Raw.entries z.log)

theorem faithful_loss {v : Security.Verify} {u : Security.Setup}
    (limits : Security.VerifierLimits v u)
    {a : Security.Game (Security.Public × Security.Proof)} {q : ℕ} (cap : a.within q)
    (p : Algo Online.Oracle View) (domain : Security.Digest)
    (law : ∀ event : View → Prop,
      (Raw.run v u a).prob (fun l (x,π,b) => event ⟨Raw.history l,x,π,b⟩) =
      p.prob (fun _ z => event z)) :
    let n : ℝ := q + Security.verifierCalls
    p.prob (fun h z => ¬faithful p domain h z) ≤ 3*n*(n+1)/2^256 := by
  have le : p.prob (fun h z => ¬faithful p domain h z) ≤
      p.prob (fun _ z => Entry.Bad domain (Raw.entries z.log)) := by
    apply expect_execution
    intro h z path
    simp only [faithful,path,true_and,not_not]
    exact le_rfl
  rw [← law (fun z => Entry.Bad domain (Raw.entries z.log))] at le
  simp only [Raw.entries_history] at le
  exact le.trans (Entry.loss domain limits cap)

end Ironwood.Boundary
