import Proofs.Recovery.Check
import Review.Proof.Verifier
import Review.Rank.GuardedJoint
import Review.Rank.Simulation

/-! A successful check gives one circuit for both experiments. Extraction works
for every layout. Privacy needs a covering placement and a satisfying witness.
The native checker can fail. Its execution and file reads are trusted. -/
noncomputable section
namespace Review
open Ironwood Ironwood.Boundary
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

structure Instance where
  circuit : R1CS.ChipCircuit
  dims : Dimensions circuit
  width : circuit.publicWords = 26

/-- The knowledge experiment uses a shared typed oracle. The privacy
experiment fixes a public challenge tape and samples the remaining draws. -/
def Guarantees (i : Instance) : Prop :=
  Review.Secure (Review.key i.dims) ∧ Private i.dims i.width

def bundle {C : R1CS.ChipCircuit} (cert : Certified C) : {i : Instance // Guarantees i} :=
  ⟨⟨C, cert.dimensions, cert.certificate.publicSize⟩,
    Review.sound cert, Ironwood.Boundary.privacy cert⟩

/-- Extraction, guarded acceptance and simulation on the same checked circuit. -/
def loadSession : IO {i : Instance // Secure (key i.dims) ∧ Prefix.Rank.Guarantees i.dims i.width} := do
  let ⟨_, cert⟩ ← checkedDimensions
  return ⟨⟨_, cert.dimensions, cert.certificate.publicSize⟩, sound cert, Prefix.Rank.guarantees cert⟩

/-- Fix the commitment and entry evaluations before sampling fresh
pads and helpers. Both observers keep the same prior oracle cache. -/
def Prefix.Private {C : R1CS.ChipCircuit} (dims : Dimensions C) (width : C.publicWords = 26) :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    ∀ a pin h after m,
      actual a pin h after (binary dims x) p w m = ideal a pin h after (binary dims x) m

/-- The real observer sees the proof or refusal. The public simulator
counts releases only. Both start with an empty history. -/
def Prefix.Simulation {C : R1CS.ChipCircuit} (dims : Dimensions C) (width : C.publicWords = 26) :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    ∀ (after : Follow), (∀ id proof, Reference.maxCalls (after id (some proof)) ≤ 2^63) →
    ∀ parent, |observation x p after dims w - simulator x p after dims parent| ≤ 9216 / 100000

def loadAttempt : IO {i : Instance // Secure (key i.dims) ∧ Complete i.dims i.width ∧
    Prefix.Simulation i.dims i.width ∧ Prefix.Private i.dims i.width} := do
  let ⟨_, cert⟩ ← checkedDimensions
  return ⟨⟨_, cert.dimensions, cert.certificate.publicSize⟩, sound cert, complete cert,
    fun p x w covers sat after cap => Prefix.recoveryPrivacy x p after w cert (p.of_cover cert x w covers sat) cap,
    fun p x w covers sat a pin h after m => Prefix.exactView a pin h after p m cert x w (p.of_cover cert x w covers sat)⟩

/-- Extraction and honest acceptance use the same Recovery verifier.
The prover draws the inner and bridge challenges on its typed log. -/
def loadRecovery : IO {i : Instance // Secure (key i.dims) ∧ Complete i.dims i.width} := do
  let i ← loadAttempt
  return ⟨i.val,i.property.1,i.property.2.1⟩

/-- The checked circuit supports both public release rules.
The rank guard moves position loss from privacy to acceptance. -/
def loadWithOuter : IO {i : Instance // Guarantees i ∧ Fields.Guard.Joint i.dims i.width ∧
    Fields.Complete i.dims i.width ∧
    ∀ parent, Fields.Joint parent i.dims i.width} := do
  let ⟨_, cert⟩ ← checkedDimensions
  let i := bundle cert
  return ⟨i.val, i.property, Fields.Guard.joint cert, Fields.jointComplete cert,
    fun parent => Fields.jointPrivacy parent cert⟩

/-- The focused contract for the shared typed oracle. The inner tape
and bridge challenges are external inputs to the outer experiments. -/
def loadGuarded : IO {i : Instance // Secure (key i.dims) ∧ Fields.Guard.Joint i.dims i.width} := do
  let i ← loadWithOuter
  return ⟨i.val,i.property.1.1,i.property.2.1⟩

def load : IO {i : Instance // Guarantees i} := do
  let i ← loadWithOuter
  return ⟨i.val,i.property.1⟩

end Review
