import Proofs.Recovery.Check
import Review.Proof.Verifier
import Review.GuardedJoint
import Review.RecoveryObserver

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

/-- Extraction and honest acceptance use the same Recovery verifier.
The prover draws the inner and bridge challenges on its typed log. -/
def loadRecovery : IO {i : Instance // Secure (key i.dims) ∧ Complete i.dims i.width} := do
  let ⟨_, cert⟩ ← checkedDimensions
  return ⟨⟨_, cert.dimensions, cert.certificate.publicSize⟩, sound cert, complete cert⟩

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
