import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.FinEnum

/-! Classical random compression experiment. A machine sees only the answers to
its own calls. The surrounding experiment can read the ordered first-call log. -/
noncomputable section
namespace Ironwood.Security
open scoped BigOperators Classical

abbrev Digest := BitVec 128 × BitVec 128
-- Chaining value, block, counter, block length and flags. No validity restrictions.
abbrev Key := Digest × (Digest × Digest) × BitVec 64 × BitVec 32 × BitVec 32
abbrev Answer := Digest × Digest
abbrev History := List (Key × Answer)
-- The public setup is empty for ordinary Reed–Solomon.
abbrev Setup := Fin 0 → Fin (2^64)

inductive Game (X : Type) where
  | done (x : X)
  | ask (key : Key) (next : Answer → Game X)

variable {X : Type}

def Game.within : Game X → ℕ → Prop
  | .done _, _ => True
  | .ask .., 0 => False
  | .ask _ next, q+1 => ∀ a, (next a).within q

def lookup (h : History) (k : Key) :=
  h.findSome? fun e => if e.1 = k then some e.2 else none

def Game.mean (g : Game X) (h : History) (pay : History → X → ℝ) : ℝ :=
  match g with
  | .done x => pay h x
  | .ask k next =>
    match lookup h k with
    | some a => (next a).mean h pay
    | none => 𝔼 a : Answer, (next a).mean (h ++ [(k,a)]) pay

def indicator (p : Prop) : ℝ := if p then 1 else 0

-- All three targets apply together outside one exceptional set of setups.
def Usually (good : Setup → Prop) : Prop :=
  (𝔼 u : Setup, indicator (¬good u)) ≤ 1 / 2^159

-- Proposed budgets. The adversary gets q calls in addition to verification.
def verifierCalls : ℕ := 2^20

def knowledgeError (q : ℕ) : ℝ :=
  let n : ℝ := q + verifierCalls
  n / 2^128 + 8 * n * (n+1) / 2^256

end Ironwood.Security
