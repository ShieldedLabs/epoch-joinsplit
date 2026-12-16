import Boundary.Layout
import Boundary.IndexedDecoder
import Boundary.OuterSimulation

/-! The raw byte verifier and full replay use the same checked placement. -/
noncomputable section
namespace Ironwood.Boundary.Placement.Checked
open Security Simulator.Flow.Pipe

variable (p : Checked)
variable {C : R1CS.ChipCircuit} (kernel : Certified C) (seed : Setup → Digest)

def verify : Verify := verifier (fun _ => p.layout) seed kernel.dimensions

def recover := Index.decoder kernel.dimensions kernel.certificate p.layout.privateAt
  (reader (fun _ => p.layout) seed kernel.dimensions)

/-- The reference decoder uses full verifier replay. -/
theorem reference : Verification Ready (p.verify kernel seed) (p.recover kernel seed) := by
  unfold recover
  rw [Index.decoder_eq]
  exact Simulator.Flow.Pipe.verified (fun _ => p.layout) seed kernel.dimensions
    kernel.certificate p.layout.privateAt (fun _ => rfl)

end Ironwood.Boundary.Placement.Checked
