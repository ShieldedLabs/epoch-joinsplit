import Proofs.Curve.VariableBase.Loop.Loop
import Proofs.Curve.VariableBase.Loop.Equality
import Proofs.Curve.VariableBase.Loop.Parity
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase
open PointFrame PositionalPorts PackedAdder PoseidonProof
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PallasGroup (G forget lift forget_lift)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value PointAt Coords.Holds

theorem asScale (p : G) (k : Nat) :
    forget ((k:Int) • p) = (forget p).scale (RecoveryJoinSplit.scalar k) := by
  rw [RecoveryJoinSplit.PallasGroup.scale_eq]
  apply congrArg forget
  let r := (RecoveryJoinSplit.scalar k).val
  have reduced : (k:Int) ≡ (r:Int) [ZMOD (RecoveryJoinSplit.scalarModulus:Int)] := by
    simp [r,RecoveryJoinSplit.scalar,Int.ModEq]
  exact (RecoveryJoinSplit.PallasGroup.ScalarSplit.smul_congr reduced p).trans (natCast_zsmul p r)

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase


namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PointFrame PositionalPorts PackedAdder PoseidonProof
open RecoveryJoinSplit.PallasGroup (G forget lift forget_lift)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (fourWay)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value PointAt

/-- The independent curve-checked point hint equals the caller's scalar
multiple. Its four signed coefficients have a nonzero GLV denominator. -/
def result {C : ChipCircuit} (o : Ops C) (g : GroupMember C) (inv : Nat) (out : Bus) :
    Option (PLift (Result C g.group inv out)) := do
  let splitChild ← o.atPin inv 27599
  let scalar ← FourSplit.fromChild o.ix g.group inv splitChild o.split o.splitDef
  let qHint ← hinted o g inv
  let bases ← seeds o g inv
  let entries ← table o g inv
  let window ← Loop.run o g.group inv
  let corrected ← parity o g inv
  let eqn ← locateEquality g.group.body
  if h : inv<g.group.invocations ∧ out=BinaryWords.pins 766 510 then
    return ⟨by
      intro pub W sat layout point hp _ input k
      let w := g.group.pinVal W inv
      let p := lift point hp
      have pAt : PointAt w 1 (forget p) := by simpa only [p,forget_lift] using input
      obtain ⟨q,qAt⟩ := qHint.down sat layout
      have s := bases.down sat layout p q pAt qAt
      have acc := window.down sat layout p (-q) (entries.down sat layout p (-q) s)
      have target := corrected.down sat layout p (-q) s
      have holds := C.frameHolds_of_checkedPlacement layout sat g.member h.1
      have checked := accumulatorEq holds sat.1.2.2.1 eqn.prop acc target
      have denom := scalar.down sat layout
      have law := (fourWay _ _ _ _ _ p q denom.cRange denom.dRange denom.nonzero denom.equation).mp
        (FourWindows.extracted p q w checked)
      unfold PointAt at qAt
      have val := qAt k
      rw [law,asScale,show forget p=point from forget_lift ..] at val
      rw [h.2]
      simpa only [BinaryWords.pins,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some,PackedAdder.parity,
        Bool.xor_false] using val⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
