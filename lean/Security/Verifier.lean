import Security.Encoding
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

def rsMaxBytes : ℕ := 83564

-- Accepting proof lengths are bounded even for malformed inputs.
def VerifierLimits (v : Verify) (u : Setup) : Prop :=
  ∀ x p, (v u x p).within verifierCalls ∧ (p.size > rsMaxBytes → v u x p = .done false)

/-- Fixed before adversary selection. Only the public inputs
and completed history are available. This type gives no running-time bound. -/
abbrev Extractor := Setup → Public → Proof → History → Option Transfer

def extracts (e : Extractor) (u : Setup) (x : Public) (p : Proof) (h : History) :=
  ∃ w, Opens x w ∧ e u x p h = some w

-- The adversary can select both statement and proof after seeing oracle answers.
def Knowledge (v : Verify) (u : Setup) (q : ℕ) (e : Extractor) :=
  ∀ a : Game (Public × Proof), a.within q →
    a.mean [] (fun h (x,p) => (v u x p).mean h fun l ok =>
      indicator (ok = true ∧ ¬extracts e u x p l)) ≤ knowledgeError q

end Ironwood.Security
