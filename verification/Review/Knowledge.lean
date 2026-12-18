import Ironwood.Online.Backward
import Review.Cost
import Review.Payload
import Boundary.Circuit
import Boundary.Ideal

/-! The extractor gets the public result of running the verifier once
and a reverse index of the completed compression log. Its output is a
fixed set of bits. No verifier randomness, prover state, new oracle query
or advice depending on the adversary is available to the circuit. -/
noncomputable section
namespace Review
open Ironwood Security Online DriftLab
open scoped Classical
open Boundary.Reference (maxCalls)
set_option synthInstance.maxSize 5000

structure View where
  statement : Public
  -- The verifier returns roots, fold challenges and a reconstructed column.
  exits : Exits
  log : Commitment.History

/-- A 64-bit one, followed by the 200 statement bytes, low bit first.
Values past the statement are zero. -/
def publicBits (x : Security.Public) (j : Fin (Composition.N*128)) :=
  -- Start with the 64-bit integer one, then read the public bytes low bit first.
  if j.val < 64 then decide (j.val = 0)
  else ((⟨x.toArray⟩ : ByteArray)[j.val/8-8]?.getD 0).toBitVec.getLsbD (j.val%8)

/-- These are the free inputs. The circuit must pay for lookups in the log. -/
def exitInputs {V : Type} (z : V → Exits) : Bank V :=
  {wire (fun v => (z v).a), wire (fun v => (z v).b), wire (fun v => (z v).c),
   wire (fun v => (z v).first), wire (fun v => (z v).second), wire (fun v => (z v).third),
   wire (fun v => (z v).column)}

def inputs : Bank View :=
  insert (wire (fun v => publicBits v.statement)) (exitInputs View.exits)

abbrev Verifier {Q : Type} (O : Q → Type) (P : Type) := Public → P → Algo O (Option Exits)

variable {Q : Type} {O : Q → Type} [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

/-- The prover chooses x and p. Verification continues on the same log.
Only acceptance can produce a failure. Count calls by both parties. -/
def FailureBound {X P : Type} (verify : X → P → Algo O (Option Exits))
    (success : X → Exits → DriftLab.Log O → Prop) : Prop :=
  ∀ prover : Algo O (X × P),
    let run := prover.bind fun (x,p) =>
      (verify x p).bind fun result => .done (x,result)
    let failure (log : DriftLab.Log O) (out : X × Option Exits) :=
      match out with
      | (_,none) => False
      | (x,some z) => ¬success x z log
    run.prob failure ≤ Composition.ceiling (maxCalls run)

def Knowledge {P : Type} (raw : DriftLab.Log O → Commitment.History) (verify : Verifier O P) : Prop :=
  -- Fix one circuit before the prover makes any queries.
  ∃ extract : View → Payload.Data, Cost View.log inputs extract (2^54) ∧
    FailureBound verify fun x z log =>
      Opens x (Payload.unpack (extract ⟨x,z,raw log⟩))

end Review
