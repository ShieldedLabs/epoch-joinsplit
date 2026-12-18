import Review.RSM4.Complete
import Review.Instance
import Boundary.Fit

/-! Load a covering placement with the checked circuit. The extractor
works for every layout. The acceptance theorem applies in particular to
the placement returned here. -/
noncomputable section
namespace Review.RSM4.Recovery
open Ironwood.Boundary

structure Session extends Instance where
  placement : Placement.Checked
  covers : Placement.covers placement.data circuit

def loadSession : IO {s : Session // (∀ layout, Knowledge (key s.dims) layout) ∧
    Complete s.dims s.width} := do
  let ⟨layout,kernel⟩ ← checkedDimensions
  let some ⟨p,covered⟩ := Placement.fit? layout.circuit
    | throw (IO.userError "no checked covering placement for the Recovery circuit")
  return ⟨⟨⟨_,kernel.dimensions,kernel.certificate.publicSize⟩,p,covered⟩,
    sound kernel,complete kernel⟩

end Review.RSM4.Recovery
