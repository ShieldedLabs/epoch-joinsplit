import Proofs.Recovery.Dimensions

/-! A checked Recovery circuit shared by the protocol loaders. -/
namespace Review
open Ironwood Ironwood.Boundary

structure Instance where
  circuit : R1CS.ChipCircuit
  dims : Dimensions circuit
  width : circuit.publicWords = 26

end Review
