import Proofs.Curve.VariableBase.Integer
import Proofs.Curve.VariableBase.Double
import Proofs.Curve.ScalarSplit

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.BabaiSplit
open BinaryWords Integer PackedAdder PointFrame
open PoseidonProof (natAt)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (coefficient)
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value

structure Added (b : ChipBody) (x y : Bus) extends BinaryWords.Result where
  meaning : ∀ w, b.LocalHolds w → w 0=true → value w bus=value w x+value w y


end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.BabaiSplit
