import Proofs.Curve.Addition.DoubleAdd.Gates

namespace Ironwood.R1CS.Circuit.JoinSplit.DoubleAddFrame
open PackedAdder PointSelectors PointFrame
open RecoveryJoinSplit (baseModulus Point)
open RecoveryJoinSplit.PointAddition (coordinates F denominator numerator)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value

def Multiplies (w : Nat → Bool) (x y r : Nat) := ∀ a b : F,
  Reads w x a → Reads w y b → Reads w r (a*b)
def Squares (w : Nat → Bool) (x r : Nat) := ∀ a : F, Reads w x a → Reads w r (a*a)

theorem readAtRange {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true)
    {e x s : Nat} (h : Canonical.check b e x s baseModulus) : ∃ a : F, Reads w x a := by
  exact ⟨(⟨_,Canonical.sound sat one (by decide) h⟩ : RecoveryJoinSplit.Base),rfl⟩

theorem activeEq {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) {e k x y}
    (check : equalWhen b e k x y) (active : w k=true) {s t : F} (a : Reads w x s) (z : Reads w y t) : s=t :=
  Fin.ext (a.symm.trans ((congrArg BitVec.toNat (equalWhen_sound sat check active)).trans z))


end Ironwood.R1CS.Circuit.JoinSplit.DoubleAddFrame
