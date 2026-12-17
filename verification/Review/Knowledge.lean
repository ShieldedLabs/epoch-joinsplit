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
open Boundary.RSM3.Reference (maxCalls)
set_option synthInstance.maxSize 5000

/-- One fixed extractor, chosen before the prover. Only the accepted
public result and the specified observation of the log cross the boundary. -/
def KnowledgeSound {Q X P Z V W : Type} {O : Q → Type}
    [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (verify : X → P → Algo O (Option Z)) (observe : X → Z → DriftLab.Log O → V)
    (allowed : (V → W) → Prop) (valid : X → W → Prop) (error : ℕ → ℝ) : Prop :=
  ∃ extract, allowed extract ∧ ∀ prover : Algo O (X × P),
    let run := prover.bind fun (x,p) =>
      (verify x p).bind fun result => .done (x,result)
    let failure (log : DriftLab.Log O) (out : X × Option Z) :=
      match out with
      | (_,none) => False
      | (x,some z) => ¬valid x (extract (observe x z log))
    run.prob failure ≤ error (maxCalls run)

structure View where
  statement : Public
  exits : Exits
  log : Commitment.History

/-- A 64-bit one, followed by the 200 statement bytes, low bit first.
Values past the statement are zero. -/
def publicBits (x : Security.Public) (j : Fin (Composition.N*128)) :=
  if j.val < 64 then decide (j.val = 0)
  else ((⟨x.toArray⟩ : ByteArray)[j.val/8-8]?.getD 0).toBitVec.getLsbD (j.val%8)

def inputs : Bank View :=
  {wire (fun v => publicBits v.statement),
   wire (fun v => v.exits.a), wire (fun v => v.exits.b), wire (fun v => v.exits.c),
   wire (fun v => v.exits.first), wire (fun v => v.exits.second), wire (fun v => v.exits.third),
   wire (fun v => v.exits.column)}

abbrev Verifier (P : Type) := Public → P → Algo Online.Oracle (Option Exits)

def Knowledge {P : Type} (verify : Verifier P) : Prop :=
  KnowledgeSound verify (fun x z l => View.mk x z (raw l))
    (fun extract => Cost View.log inputs extract (2^54))
    (fun x w => Opens x (Payload.unpack w))
    (fun q => (q : ℝ) / 2^128 + 4 * q * (q + 1) / 2^256)

end Review
