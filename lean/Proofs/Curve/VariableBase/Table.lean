import Proofs.Curve.VariableBase.DigitPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase
open PointFrame PositionalPorts PoseidonProof RecoveryBlake2 ParameterCheck
open RecoveryJoinSplit.PallasGroup (G forget forget_add)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image image_eq combine)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] Canonical.value Coords.Holds PointAt image combine
def negGate? (b : ChipBody) (src dst : Nat) : Option {e // Digit.negation b e src (dst-256) dst} := Id.run do
  for e in [:64*b.packets] do
    if b.localB.pins e == #[0,src,dst-256] then
      if h : Digit.negation b e src (dst-256) dst then return some ⟨e,h⟩
  return none


end Ironwood.R1CS.Circuit.JoinSplit.VariableBase
