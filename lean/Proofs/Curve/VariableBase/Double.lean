import Proofs.Curve.Addition.DoubleAdd.Calls
import Proofs.Curve.VariableBase.Contract

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Doubling
open PackedAdder PointSelectors PointFrame PositionalPorts PoseidonProof RecoveryBlake2
open DoubleAddFrame (fieldAdd fieldSub Multiplies Squares mulCall mulRead sqRead)
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩
attribute [local irreducible] Canonical.value
set_option maxRecDepth 8192
private theorem coordinatesResult (x y s : F) :
    (if y=0 then (0,0) else
      let u := s*s-(x+x)
      (u,s*(x-u)-y)) = coordinates (RecoveryJoinSplit.Tangent.result x y s) := by
  change _ = coordinates (if y=0 then Point.identity else
    let u : F := s*s-x-x
    let v : F := s*(x-u)-y
    Point.affine u v)
  by_cases hz : y=0
  · rw [ite_eq_left hz,ite_eq_left hz]
    rfl
  · rw [ite_eq_right hz,ite_eq_right hz]
    change (s*s-(x+x),_) = (s*s-x-x,_)
    rw [show s*s-(x+x)=s*s-x-x by ring]

theorem tangent (p : Point) (s : F) (x y : F) (xy : coordinates p=(x,y))
    (law : s*(y+y)=x*x+(x*x+x*x)) :
    (if y=0 then (0,0) else
      let u := s*s-(x+x)
      (u,s*(x-u)-y)) = coordinates (p.add p) := by
  rw [coordinatesResult]
  cases p with
  | identity =>
    cases xy
    rfl
  | affine a b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b)=(x,y) from xy)
    exact congrArg coordinates (RecoveryJoinSplit.Tangent.identityEntry_affine a b s (fun _ => law))


end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Doubling
