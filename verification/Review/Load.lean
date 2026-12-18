import Proofs.Recovery.Check
import Review.Proof.Verifier
import Review.JointComplete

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

/-- One check supplies the original guarantees, honest outer acceptance
and the typed outer simulation comparison. Only the last charges testLoss. -/
def loadWithOuter : IO {i : Instance // Guarantees i ∧ Fields.Complete i.dims i.width ∧
    ∀ parent, Fields.Joint parent i.dims i.width} := do
  let ⟨_, cert⟩ ← checkedDimensions
  let i := bundle cert
  return ⟨i.val, i.property, Fields.jointComplete cert, fun parent => Fields.jointPrivacy parent cert⟩

def load : IO {i : Instance // Guarantees i} := do
  let i ← loadWithOuter
  return ⟨i.val,i.property.1⟩

end Review
