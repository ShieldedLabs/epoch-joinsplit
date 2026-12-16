import Proofs.Curve.VariableBase.Contract
import Proofs.Transaction.Notes.Inputs

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase
open PositionalPorts PackedAdder PoseidonProof RecoveryBlake2 PointFrame
open RecoveryJoinSplit (Point)
set_option maxRecDepth 8192

/-- This scope bit selects the internal viewing key on true and the external
viewing key on false. Both keys enter the same input frame as its nk. -/
def viewingKey (w : Nat → Bool) := if w 766 then natAt w 511 else natAt w 256

def inputGd : PrivatePoint.Site := ⟨769,0,false⟩

private def sourcePin (i : Nat) :=
  if i<255 then 769+i else if i<510 then 1025+(i-255) else 4673+(i-510)

def wires (C : ChipCircuit) (ix : PortIndex) (a : ChildUse) :=
  a.check C ix && a.site.args.size == 765 && a.site.retBits == 510 && a.site.retPin == 4928 &&
  (List.range 765).all (fun k => a.source k == wire a.parent a.parentIndex (sourcePin k))

/-- Assuming the child multiplier's isolated contract, its parent receives
the exact diversified key for the selected scope and this private base. -/
theorem receiver {C : ChipCircuit} {ix} {a : ChildUse} (valid : wires C ix a)
    (member : a.parent ∈ C.groups.toList) (active : a.parentIndex < a.parent.invocations)
    (mux : wordMux a.parent.body 2307 [766] 256 511 4673)
    (base : Global C fun W => let w := a.parent.pinVal W a.parentIndex; PrivatePoint.Valid inputGd w (inputGd.point w))
    (mul : Result C a.child a.childIndex a.definition.output) :
    Global C fun W => let w := a.parent.pinVal W a.parentIndex
      PointAt w 4928 ((inputGd.point w).scale (RecoveryJoinSplit.scalar (viewingKey w))) := by
  intro pub W sat layout
  let w := a.parent.pinVal W a.parentIndex
  let z := a.child.pinVal W a.childIndex
  let p := inputGd.point w
  have point : PrivatePoint.Valid inputGd w p := base sat layout
  obtain ⟨link,size,ret,retPin,src⟩ : a.check C ix ∧ a.site.args.size=765 ∧ a.site.retBits=510 ∧
      a.site.retPin=4928 ∧ ∀ i<765, a.source i = wire a.parent a.parentIndex (sourcePin i) := by
    simpa only [wires,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,and_assoc] using valid
  have lane (i : Nat) (hi : i<765) : z (1+i) = w (sourcePin i) := by
    have v := arithmeticInput sat link (i := i) (by omega)
    rw [src i hi] at v
    simpa [z,w,wire,eval,ChipGroup.pinVal] using v
  have gd : PointAt z 1 p := by
    intro k
    have bits := lane k.val (k.isLt.trans (by decide))
    rw [bits]
    by_cases hx : k.val < 255
    · simpa only [inputGd,sourcePin,ite_eq_left hx,coordBit] using readBit point.x hx
    · have hy := readBit point.y (i := k.val-255) (by have := k.isLt; omega)
      simpa only [inputGd,PrivatePoint.Site.y,sourcePin,ite_eq_right hx,ite_eq_left k.isLt,coordBit] using hy
  have scalarIn : natAt z 511 = natAt w 4673 := by
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
    simpa [sourcePin,show ¬510+i<255 by omega,← Nat.add_assoc] using lane (510+i) (by omega)
  have select := congrArg BitVec.toNat (wordMux_sound
    (C.frameHolds_of_checkedPlacement layout sat member active) mux)
  change natAt w 4673 = _ at select
  have chosen : natAt w 4673 = viewingKey w := by
    simp only [parity,Bool.xor_false,apply_ite BitVec.toNat] at select
    exact select
  change PointAt w 4928 (p.scale (RecoveryJoinSplit.scalar (viewingKey w)))
  intro k
  have answer := mul sat layout p point.onCurve (point.finite rfl) gd k
  change _ = coordBit (RecoveryJoinSplit.PointAddition.coordinates
    (p.scale (RecoveryJoinSplit.scalar (natAt z 511)))) k at answer
  rw [scalarIn,chosen] at answer
  have got := arithmeticReturn sat link (i := k.val) (by rw [ret]; exact k.isLt)
  rw [retPin,ChildUse.result,evalForm] at got
  exact got.trans answer

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase
