import Review.RecoveryPrivacy
import Review.Guard

/-! Recovery with a public rank check. Read this contract together
with Secure and the high-level verifier. All randomness below is local
to one attempt or comes from the shared typed random oracle. -/
noncomputable section
namespace Review.Prefix.Rank
open DriftLab Ironwood Boundary Fields Finset
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

def release (out : Option Reference.Proof) :=
  out.filter fun p => decide (Guard.Allowed p.stages)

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

variable {A : Type} (start : Algo Online.Oracle A) (observe : A → Follow)

def session := RecoveryObserver.view dims start (fun _ => p) (fun _ => x) (fun _ => w)
  (fun a => guarded (observe a)) Algo.expect

/-- A positive observation counts here only when a proof is published. -/
def published (parent : Privacy.Trees.Parent) :=
  let I := binary dims x
  sample I fun s t => pathSim x d [] I p.layout s t (only after) parent

def accept : Follow := fun _ _ => .done true

def mass (parent : Privacy.Trees.Parent) := published x p d accept dims parent

/-- The complement of the publication probability returns a refusal.
The observer can query the oracle on either branch. -/
def simulate (parent : Privacy.Trees.Parent) :=
  𝔼 id, (published x p id after dims parent +
    (1 - mass x p id dims parent) * yes [] (after id none))

/-- One attempt with the public rank guard. The observer can query the
oracle before and after seeing either the proof or a refusal. Its state
type is arbitrary. The sender's inputs are fixed before the first call. -/
def Guarantees {C : R1CS.ChipCircuit} (dims : Dimensions C) (width : C.publicWords = 26) :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    failure x p dims w ≤ 9216 / 100000 ∧
    ∀ parent, (∀ d, mass x p d dims parent ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ {A : Type} (start : Algo Online.Oracle A) (observe : A → Follow),
        (∀ d out, Reference.maxCalls (start.bind fun a => observe a d out) ≤ 2^63) →
        |session x p dims w start observe -
          simulate x p (fun d out => start.bind fun a => observe a d out) dims parent| ≤
            3560 / 2^128

end Review.Prefix.Rank
