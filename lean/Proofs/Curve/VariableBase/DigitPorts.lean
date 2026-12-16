import Proofs.Curve.VariableBase.Points
import Proofs.Curve.VariableBase.Windows

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Digit
open PackedAdder PointFrame PositionalPorts PoseidonProof RecoveryBlake2
open RecoveryJoinSplit.PallasGroup (G forget)
open RecoveryJoinSplit.PointAddition (coordinates)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (combine)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value

def Cached (w : Nat → Bool) (pin : Nat) (p : G) := PointAt w pin (forget p) ∧ SquareAt w (pin+510) (forget p)

theorem selectedPoint {body : ChipBody} {out : Bus} {w : Nat → Bool} (sat : body.LocalHolds w)
    (unit : w 0=true) (cert : check body out) {q : G}
    (tag : RecoveryJoinSplit.PointAddition.F → RecoveryJoinSplit.PointAddition.F)
    (point : PointAt w (5+765*(index w).val) (forget q))
    (extra : ∀ k : Fin 255, w (5+765*(index w).val+510+k.val)=(tag (coordinates (forget q)).1).val.testBit k.val)
    (k : Fin 765) :
    let signed := if w 2 then q else -q
    parity w (out[k.val]?.getD #[]).toList =
      if h : k.val<510 then coordBit (coordinates (forget signed)) ⟨k.val,h⟩
      else (tag (coordinates (forget signed)).1).val.testBit (k.val-510) := by
  have result := sound sat unit cert point.reads.2 k
  simp only at result ⊢
  rw [result]
  by_cases isX : k.val<255
  · have hi : k.val<510 := by omega
    simp only [isX,ite_true,dite_eq_left hi]
    rw [point ⟨k.val,hi⟩]
    cases s : w 2 <;> simp [coordBit,isX,coordsNeg]
  by_cases isY : k.val<510
  · cases s : w 2 <;> simp [coordBit,isX,isY,coordsNeg]
  · have last := extra ⟨k.val-510,by omega⟩
    rw [show 5+765*(index w).val+k.val=5+765*(index w).val+510+(k.val-510) by omega]
    cases s : w 2 <;> simpa [s,isX,isY,coordsNeg] using last

structure Family (C : ChipCircuit) where
  member : GroupMember C
  chip : ChipDef
  checked : check member.group.body chip.output

def register (C : ChipCircuit) (defs : Array ChipDef) : Option (Family C) := do
  let g ← groupByName C "jsGlvDigit"
  let d ← defs.find? (·.body.name=="jsGlvDigit")
  if h : check g.group.body d.output then return ⟨g,d,h⟩ else none


end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Digit
