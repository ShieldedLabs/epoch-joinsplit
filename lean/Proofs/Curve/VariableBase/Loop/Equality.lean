import Proofs.Curve.VariableBase.Loop.Table

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PointFrame PositionalPorts PoseidonProof
open RecoveryJoinSplit.PallasGroup (G forget nonsingular affine_y_ne_zero)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192

private theorem samePoint {p q : G} (x : (coordinates (forget p)).1=(coordinates (forget q)).1)
    (y : (coordinates (forget p)).2=(coordinates (forget q)).2) : p=q := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | some u v h => exact False.elim (affine_y_ne_zero ((nonsingular u v).mp h) y.symm)
  | some u v h =>
    cases q with
    | zero => exact False.elim (affine_y_ne_zero ((nonsingular u v).mp h) y)
    | some a b k =>
      change u=a at x
      change v=b at y
      subst a b
      rfl

def checkEquality (b : ChipBody) (e : Nat) := equalWhen b e 0 109718 114308 &&
  equalWhen b (e+255) 0 109973 114563

def locateEquality (b : ChipBody) : Option {e // checkEquality b e} := Id.run do
  for e in [:64*b.packets] do
    if b.localB.pins e == #[109718,114308] then
      if h : checkEquality b e then return some ⟨e,h⟩
  return none

theorem accumulatorEq {b : ChipBody} {w : Nat → Bool} {e : Nat} (sat : b.LocalHolds w)
    (one : w 0=true) (ok : checkEquality b e) {p q : G}
    (acc : PointAt w 109718 (forget p)) (target : PointAt w 114308 (forget q)) : p=q := by
  simp only [checkEquality,Bool.and_eq_true] at ok
  have ex := congrArg BitVec.toNat (equalWhen_sound sat ok.1 one)
  have ey := congrArg BitVec.toNat (equalWhen_sound sat ok.2 one)
  exact samePoint (Fin.ext (acc.reads.1.symm.trans (ex.trans target.reads.1)))
    (Fin.ext (acc.reads.2.symm.trans (ey.trans target.reads.2)))

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
