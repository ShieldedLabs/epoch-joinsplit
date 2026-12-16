import Proofs.Curve.Addition.DoubleAdd.Correctness
import Proofs.Curve.Addition.Frame

namespace Ironwood.R1CS.Circuit.JoinSplit.DoubleAddFrame
open PackedAdder PointSelectors PointFrame
open RecoveryJoinSplit (baseModulus)
open RecoveryJoinSplit.PointAddition (F)
open ResidueMajority (inv)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
def fieldAdd (b : ChipBody) (e x y r : Nat) := FieldAdd.check b e x y (r-513) (r-257) r baseModulus
def fieldSub (b : ChipBody) (e x y r : Nat) := FieldSub.check b e x y (r-256) r baseModulus

end Ironwood.R1CS.Circuit.JoinSplit.DoubleAddFrame
