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
open Ironwood Security Online Drift
open scoped Classical
open Boundary.Reference (maxCalls)
set_option synthInstance.maxSize 5000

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

variable {Q : Type} {O : Q → Type} [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

/-- The prover chooses x and p. Verification continues on the same log.
Only acceptance can produce a failure. Count calls by both parties. -/
def FailureBound {X P : Type} (verify : X → P → Algo O (Option Exits))
    (success : X → Exits → Drift.Log O → Prop) : Prop :=
  ∀ prover : Algo O (X × P),
    let run := prover.bind fun (x,p) =>
      (verify x p).bind fun result => .done (x,result)
    let failure (log : Drift.Log O) (out : X × Option Exits) :=
      match out with
      | (_,none) => False
      | (x,some z) => ¬success x z log
    run.prob failure ≤ Composition.ceiling (maxCalls run)

end Review
