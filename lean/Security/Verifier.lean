import Security.Resources
import Spec.Recovery.Orchard

/-! Acceptance of arbitrary proof bytes. No honest algorithm is assumed. -/
noncomputable section
namespace Ironwood.Security
open RecoveryJoinSplit
open scoped Classical

abbrev Public := HashBased.Bytes 200
abbrev Proof := ByteArray
abbrev Verify := Setup → Public → Proof → Game Bool

def Opens (x : Public) (w : Transfer) :=
  ∃ s : Statement, s.encode = x ∧ opens Orchard.parameters s w

-- Accepting proof lengths are bounded even for malformed inputs.
def VerifierLimits (v : Verify) (u : Setup) : Prop :=
  ∀ x p, (v u x p).within verifierCalls ∧ (p.size > 82636 → v u x p = .done false)

def extracts {c : Cost} (e : Program c) (u : Setup) (x : Public) (p : Proof) (h : History) :=
  ∃ w, Opens x w ∧ e.computes h.length
    (setupBytes u ++ x.toList ++ le 8 p.size ++ p.data.toList ++ historyBytes h)
    (witnessBytes w)

-- One program for all budgets, fixed before setup and adversary selection.
-- The adversary can select BOTH statement and proof after seeing oracle answers.
def Knowledge {c : Cost} (v : Verify) (u : Setup) (q : ℕ) (e : Program c) :=
  ∀ a : Game (Public × Proof), a.within q →
    a.mean [] (fun h (x,p) => (v u x p).mean h fun l ok =>
      indicator (ok = true ∧ ¬extracts e u x p l)) ≤ knowledgeError q

def VerifierSecure (v : Verify) (extraction : Cost) : Prop :=
  ∃ e : Program extraction, Usually fun u => VerifierLimits v u ∧ ∀ q, Knowledge v u q e

end Ironwood.Security
