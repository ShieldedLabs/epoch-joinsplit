import Review.Proof.Circuit
import Review.Protocol.Complete
import Review.Protocol.Simulation.Normalize
import Boundary.Fit

/-! # From a satisfying assignment to a proof and back

One checked session fixes the circuit, the placement and the typed verifier.
The prover receives a witness. The verifier receives only the public statement
and the proof. Extraction additionally uses the recorded oracle answers. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Online Check
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 700000

/-- The compiled circuit fixes the matrices. The placement tells the prover
and verifier where the witness bits occur in the encoded word. -/
structure Session where
  circuit : Ironwood.R1CS.ChipCircuit
  dims : Dimensions circuit
  width : circuit.publicWords = 26
  placement : Placement.Checked
  covers : Placement.covers placement.data circuit
  bridge : CheckedCircuit (key dims).r1cs

namespace Session
variable (s : Session)

/-- The exact key certified by s.bridge.sound and s.bridge.complete. -/
def r1cs := (key s.dims).r1cs

/-- Pack the same bits into 64-bit words for the honest prover. -/
def prove (x : Security.Public) (w : s.r1cs.Witness) (pads : Privacy.Bridge.Seeds)
    (masks : Privacy.RS.Masks) (d : Digest) : Check Online.Oracle Message :=
  sender s.dims s.placement x (Boundary.words s.dims w) pads masks d

/-- The first commitment travels with the public bytes. The remaining proof
contains the inner argument, the bridge and the outer stages. -/
def verify (x : Statement) (p : Proof) : Check Online.Oracle Exits :=
  Recovery.verify (key s.dims) s.placement.layout x p

def extract (v : View) : s.r1cs.Witness :=
  bits (recovered s.placement.layout v)

/-- An honest attempt can refuse or be rejected. Average over the trial
identifier and fresh oracle answers for each fixed choice of pads and masks. -/
def HonestAcceptance : Prop :=
  ∀ x w, s.r1cs.Satisfies (publicInput x) w →
    ∀ pads masks (h : Online.Log),
      let run := s.prove x w pads masks
      (𝔼 d, (run d >>= fun (first, proof) => s.verify (x, first) proof).run.expect h
        (fun _ out => if out.isSome then 0 else 1)) ≤ 690 / 2^128 + (h.length : ℝ) / 2^256

/-- For every prover, bound the probability of acceptance with a recovered
assignment that fails the equations or decodes to an invalid transfer.
FailureBound counts q calls by the prover and verifier together. Its ceiling
is q / 2^128 + 4q(q + 1) / 2^256 in the typed random oracle model. -/
def WitnessKnowledge : Prop :=
  FailureBound (fun x p => (s.verify x p).run) fun (x, first) z h =>
    let v : View := ⟨x, Honest.basis (Reference.stamp x first), z, raw h⟩
    let w := s.extract v
    s.r1cs.Satisfies (publicInput x) w ∧ IronwoodJoinSplit.Satisfies x (s.bridge.decode w)

theorem honestAcceptance (h : Complete s.dims s.width) : s.HonestAcceptance := by
  intro x w sat pads masks log
  have hw := (satisfies_iff s.dims x w s.width).mp sat
  exact (h s.placement x _ s.covers hw pads masks log).2

theorem witnessKnowledge : s.WitnessKnowledge := by
  apply extracts s.dims s.placement.layout
    (fun v => let w := s.extract v
              s.r1cs.Satisfies (publicInput v.statement) w ∧
                IronwoodJoinSplit.Satisfies v.statement (s.bridge.decode w))
  intro v sol
  have sat := (satisfies_iff s.dims v.statement (s.extract v) s.width).mpr
    (Boundary.satisfies s.dims s.width v.statement _ sol)
  exact ⟨sat, s.bridge.sound _ _ sat⟩

end Session

/-- Successful loading certifies a single key and a covering placement.
Knowledge also bounds the cost of extracting the transfer payload. -/
def loadSession : IO {s : Session //
    s.HonestAcceptance ∧ s.WitnessKnowledge ∧
    (∀ layout, Knowledge (key s.dims) layout) ∧
    Complete s.dims s.width ∧ ZeroKnowledge s.dims s.width} := do
  let ⟨layout, kernel⟩ ← loadRecovery
  let some ⟨p, covered⟩ := Placement.fit? layout.circuit
    | throw (IO.userError "no checked covering placement for the Recovery circuit")
  let s : Session := {
    circuit := layout.circuit
    dims := kernel.dimensions
    width := kernel.certificate.publicSize
    placement := p
    covers := covered
    bridge := checkedCircuit kernel
  }
  let honest := complete kernel
  return ⟨s, s.honestAcceptance honest, s.witnessKnowledge,
    sound kernel, honest, zeroKnowledge kernel⟩

end Review.Protocol.Recovery
