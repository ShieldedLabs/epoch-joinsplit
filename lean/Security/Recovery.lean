import Security.Verifier

/-! Completeness and joint privacy use the same fixed honest model.
All three guarantees must hold together for the same good setups. -/
noncomputable section
namespace Ironwood.Security
open RecoveryJoinSplit
open scoped BigOperators Classical

abbrev Seed := BitVec 256
abbrev Prove := Setup → Public → Transfer → Seed → Game (Option Proof)

def completenessError (q : ℕ) : ℝ := ((q : ℝ) + 2^32) / 2^128
def privacyError (q : ℕ) : ℝ := (2^24 * ((q : ℝ) + 1) + 2^32) / 2^128

-- The observer can supply a valid opening after making queries. It retains
-- arbitrary state in its continuation. Invalid requests score zero in both games.
structure Challenge where
  x : Public
  witness : Transfer
  observe : Option Proof → Game Bool

def Complete (p : Prove) (v : Verify) (u : Setup) (q : ℕ) :=
  ∀ a : Game (Public × Transfer), a.within q →
    a.mean [] (fun h (x,w) => if Opens x w then
      𝔼 r : Seed, (p u x w r).mean h fun l result =>
        match result with
        | none => 1
        | some π => (v u x π).mean l fun _ ok => indicator (ok = false)
      else 0) ≤ completenessError q

def real (p : Prove) (u : Setup) (a : Game Challenge) :=
  a.mean [] fun h z => if Opens z.x z.witness then
    𝔼 r : Seed, (p u z.x z.witness r).mean h fun l result =>
      (z.observe result).mean l fun _ ok => indicator (ok = true)
    else 0

-- The simulator sees public history. It may program fresh inputs only.
-- lookup returns the earliest answer, including on attempted overwrites.
abbrev Tape := Fin (2^38) → Bool
abbrev Sim := Setup → Public → History → Tape → Option Proof × History

def simulated (s : Sim) (u : Setup) (a : Game Challenge) :=
  a.mean [] fun h z => if Opens z.x z.witness then
    𝔼 r : Tape,
      let (result, patch) := s u z.x h r
      (z.observe result).mean (h ++ patch) fun _ ok => indicator (ok = true)
    else 0

def resultBytes : Option Proof → Bytes
  | none => [0]
  | some p => 1 :: (le 8 p.size ++ p.data.toList)

def Efficient (s : Sim) (simulation : Cost) :=
  ∃ c : Program simulation, ∀ u x h r,
    let (result, patch) := s u x h r
    (∀ p, result = some p → p.size ≤ 82636) ∧
    c.computes h.length (setupBytes u ++ x.toList ++ historyBytes h ++
      (List.ofFn r).map Bool.toUInt8) (resultBytes result ++ historyBytes patch)

-- Each phase has at most q observer calls on every branch.
def boundedAfter (q : ℕ) : Game Challenge → Prop
  | .done z => ∀ result, (z.observe result).within q
  | .ask _ next => ∀ a, boundedAfter q (next a)

def Private (p : Prove) (u : Setup) (q : ℕ) (s : Sim) :=
  ∀ a : Game Challenge, a.within q →
    boundedAfter q a →
    |real p u a - simulated s u a| ≤ privacyError q

def Secure (p : Prove) (v : Verify) (extraction simulation : Cost) : Prop :=
  ∃ (e : Program extraction) (s : Sim), Efficient s simulation ∧
    Usually fun u => VerifierLimits v u ∧ ∀ q,
      Knowledge v u q e ∧ Complete p v u q ∧ Private p u q s

end Ironwood.Security
