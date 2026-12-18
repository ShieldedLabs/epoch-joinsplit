import Review.Simulation.RecoveryPrivacy
import Review.Rank.Guard

/-! Recovery with a public rank check. Read this contract together
with Secure and the high-level verifier. All randomness below is local
to one attempt or comes from the shared typed random oracle. -/
noncomputable section
namespace Review.Prefix.Rank
open Drift Ironwood Boundary Fields Finset
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

def release (out : Option Reference.Proof) := out.filter fun p => decide (Guard.Allowed p.stages)

def only (after : Follow) : Follow := fun id out =>
  (release out).elim (.done false) fun p => after id (some p)

variable (x : Security.Public) (p : Placement.Checked) (d : Digest) (after : Follow)
  {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)

def guarded : Follow := fun d out => after d (release out)

def failure :=
  𝔼 r, 𝔼 m, 𝔼 id,
    (Review.prove dims p x w r m id >>= fun proof =>
      Check.need (release (some proof)) >>= fun q => check (key dims) p.layout x q).run.expect []
      (fun _ out => if out.isSome then 0 else 1)

variable (h : Online.Log)

/-- A positive observation counts here only when a proof is published. -/
def published (parent : Privacy.Trees.Parent) :=
  let I := binary dims x
  sample I fun s t => pathSim x d h I p.layout s t (only after) parent

def mass := published x p d (fun _ _ => .done true) dims h

/-- The complement of the publication probability returns a refusal.
The observer can query the oracle on either branch. -/
def simulate (parent : Privacy.Trees.Parent) :=
  𝔼 id, (published x p id after dims h parent +
    (1 - mass x p id dims h parent) * yes h (after id none))

/-- The observer chooses sender inputs using state a from the first phase.
Both experiments retain the same prior answers, even on refusal. -/
def Guarantees {C : R1CS.ChipCircuit} (dims : Dimensions C) (width : C.publicWords = 26) :=
  (∀ (p : Placement.Checked) x w, Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    failure x p dims w ≤ 9216 / 100000) ∧
  (∀ x p d h parent, mass x p d dims h parent ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ x p after h parent, simulate x p after dims h parent ∈ Set.Icc (0:ℝ) 1) ∧
  ∀ {A : Type} (start : Algo Online.Oracle A) (place : A → Placement.Checked)
    (input : A → Security.Public) (wit : A → R1CS.Witness C.numWords) (observe : A → Follow),
    (∀ a, Placement.covers (place a).data C) →
    (∀ a, C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width (input a)) (wit a)) →
    ∀ q, Reference.maxCalls start + q ≤ 2^63 →
    (∀ a d out, Reference.maxCalls (observe a d out) ≤ q) →
    ∀ parent, |RecoveryObserver.view dims start place input wit (fun a => guarded (observe a)) Algo.expect -
      start.expect [] (fun l a => simulate (input a) (place a) (observe a) dims l parent)| ≤ 3561 / 2^128

end Review.Prefix.Rank
