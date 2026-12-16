import Proofs.Curve.Addition.DoubleAdd.Formula
import Proofs.Curve.Addition.BatchPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.DoubleAddFrame
open PackedAdder PointSelectors PointFrame PositionalPorts PoseidonProof ParameterCheck RecoveryBlake2
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters Canonical.value
set_option maxRecDepth 8192

def mulCall (x y r : Nat) : FieldCall := ⟨.mul,fun j => if j=0 then .pin x else .pin y,r⟩

theorem mulRead {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList) {ix g inv x y r}
    (c : FieldWitness C ix g inv (mulCall x y r)) : Multiplies (g.pinVal W inv) x y r := by
  let w := g.pinVal W inv
  intro a b ha hb
  change natAt w x=a.val at ha
  change natAt w y=b.val at hb
  change natAt w r=(a*b).val
  have law := c.value sat layout (show 0<1 by decide)
  change natAt w r=((natAt w x : F)*(natAt w y : F)).val at law
  simpa only [ha,hb,ZMod.natCast_zmod_val] using law

theorem sqRead {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList) {ix g inv x r}
    (c : FieldWitness C ix g inv (squareCall x r)) : Squares (g.pinVal W inv) x r := by
  let w := g.pinVal W inv
  intro a ha
  change natAt w x=a.val at ha
  change natAt w r=(a*a).val
  have law := c.value sat layout (show 0<1 by decide)
  change natAt w r=((natAt w x : F)*(natAt w x : F)).val at law
  simpa only [ha,ZMod.natCast_zmod_val] using law


end Ironwood.R1CS.Circuit.JoinSplit.DoubleAddFrame
