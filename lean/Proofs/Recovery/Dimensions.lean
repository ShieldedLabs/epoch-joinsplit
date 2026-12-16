import Proofs.Recovery.Certificate

namespace Ironwood.Boundary
open R1CS

structure Dimensions (C : ChipCircuit) : Prop where
  words : C.numWords = 2^21
  packets : C.numPackets = 2^21
  ports : C.numPorts = 2^17

structure Certified (C : ChipCircuit) where
  dimensions : Dimensions C
  certificate : Recovery.Certificate C

def certifyDimensions (C : ChipCircuit) (cert : Recovery.Certificate C) :
    Except String (Certified C) :=
  if h : C.wordLog = 21 ∧ C.packetLog = 21 ∧ C.portLog = 17 then
    .ok ⟨⟨congrArg (2^·) h.1, congrArg (2^·) h.2.1, congrArg (2^·) h.2.2⟩, cert⟩
  else
    .error s!"unexpected Recovery dimensions {C.wordLog}, {C.packetLog}, {C.portLog}"

end Ironwood.Boundary
