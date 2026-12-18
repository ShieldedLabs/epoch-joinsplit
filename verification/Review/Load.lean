import Proofs.Recovery.Check
import Review.Proof.Verifier
import Privacy.RSEndToEnd

/-! A successful check gives one circuit for both experiments. Extraction works
for every layout. Privacy needs a covering placement and a satisfying witness.
The native checker can fail. Its execution and file reads are trusted. -/
noncomputable section
namespace Review
open Ironwood Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS
open Ironwood.Privacy.RS.Concrete Ironwood.Privacy.Bridge Drift.Core
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

structure Instance where
  circuit : R1CS.ChipCircuit
  dims : Dimensions circuit
  width : circuit.publicWords = 26

/-- Compare the real and simulated attempts, including refusal, with ideal
challenges and indexed leaf hashing. Only the real sender receives w. -/
def Private (i : Instance) : Prop :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness i.circuit.numWords),
    Placement.covers p.data i.circuit →
    i.circuit.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor i.width x) w →
    ∀ {Ω : Type} (coins : Draw Ω) (run : Ω → PublicTape)
      (l : Log (Trees.Oracle F))
      (after : Ω → Seeds → Query.Draws Query.OOD.count → Concrete.View → Trees.Observer F)
      (abort : ℝ) {a b : ℕ}, l.length ≤ a → (∀ z y r v, Trees.Limited b (after z y r v)) →
      let I := binary i.dims x
      |coins.mean (fun z => (run z).real p.layout I l (after z) abort (p.rsBits w) (p.rsWord w)) -
       coins.mean (fun z => (run z).simulate p.layout I l (after z) abort)| ≤ Query.error a b

/-- The knowledge experiment uses a shared typed oracle. The privacy
experiment fixes a public challenge tape and samples the remaining draws. -/
def Guarantees (i : Instance) : Prop :=
  Review.Secure (Review.key i.dims) ∧ Private i

def bundle {C : R1CS.ChipCircuit} (cert : Certified C) : {i : Instance // Guarantees i} :=
  ⟨⟨C, cert.dimensions, cert.certificate.publicSize⟩, Review.sound cert, by
    intro p x w covered sat Ω coins run l after abort a b prior cap
    exact Ironwood.Boundary.privacy p cert x w covered sat coins run l after abort prior cap⟩

def load : IO {i : Instance // Guarantees i} := do
  let ⟨_, cert⟩ ← checkedDimensions
  return bundle cert

end Review
