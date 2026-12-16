import Proofs.Curve.VariableBase.Loop.Table

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PackedAdder PointFrame PositionalPorts PoseidonProof RecoveryBlake2
open RecoveryJoinSplit.PallasGroup (G forget)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192

def Picked (w : Nat → Bool) (pin : Nat) (p : G) := PointAt w pin (forget p) ∧ FourAdd.TangentAt w (pin+510) p

private def tablePorts (a : ChildUse) := (List.finRange 8).all fun i =>
  block a (4+765*i.val) (tablePin i) 510 && block a (4+765*i.val+510) (tablePin i+2046) 255

def digit {C} (o : Ops C) (g : ChipGroup) (inv j : Nat) (raw : ChildUse) :
    Option (PLift (Global C fun W => ∀ p n : G, Table (g.pinVal W inv) p n →
      Picked (g.pinVal W inv) raw.site.retPin (FourWindows.bitSum p n (g.pinVal W inv) j))) := do
  let f := o.digit
  let a := {raw with parent:=g,parentIndex:=inv,child:=f.member.group,definition:=f.chip}
  if h : a.check C o.ix ∧ a.site.args.size=6124 ∧ a.site.retBits=765 ∧
      block a 0 (27665+j) 1 ∧ block a 1 (27599+j) 1 ∧ block a 2 (27797+j) 1 ∧
      block a 3 (27731+j) 1 ∧ tablePorts a ∧ a.childIndex<a.child.invocations then
    return ⟨by
      intro pub W sat layout p n entries
      obtain ⟨link,size,ret,lo1,lo0,lo3,lo2,ts,active⟩ := h
      let w := a.child.pinVal W a.childIndex
      let v := g.pinVal W inv
      let i := Digit.index w
      let q := FourWindows.entry p n i
      have hi := i.isLt
      have both := List.all_eq_true.mp ts i (List.mem_finRange _)
      simp only [Bool.and_eq_true] at both
      obtain ⟨pt,aux⟩ := both
      have src : PointAt w (5+765*i.val) (forget q) := by
        intro k
        have cp := (blockBit sat link pt (by omega) k).trans ((entries i).1 k)
        change w (1+(4+765*i.val)+k.val)=_ at cp
        simpa only [←Nat.add_assoc] using cp
      have support : FourAdd.TangentAt w (5+765*i.val+510) q := by
        intro k
        have h := (blockBit sat link aux (by omega) k).trans ((entries i).2 k)
        change w (1+(4+765*i.val+510)+k.val)=_ at h
        simpa only [←Nat.add_assoc] using h
      have s0 := blockBit sat link lo0 (by omega) (0:Fin 1)
      have s1 := blockBit sat link lo1 (by omega) (0:Fin 1)
      have s2 := blockBit sat link lo2 (by omega) (0:Fin 1)
      have s3 := blockBit sat link lo3 (by omega) (0:Fin 1)
      change w 1=v (27665+j) at s1
      change w 2=v (27599+j) at s0
      change w 3=v (27797+j) at s3
      change w 4=v (27731+j) at s2
      have selected : (if w 2 then q else -q) = FourWindows.bitSum p n v j := by
        rw [FourWindows.selected w sat.1.2.2.1 p n,s0,s1,s2,s3];rfl
      change (if f.member.group.pinVal W a.childIndex 2 then q else -q) = _ at selected
      have holds := C.frameHolds_of_checkedPlacement layout sat f.member.member active
      have read (k : Fin 765) := Digit.selectedPoint holds sat.1.2.2.1 f.checked
        (fun x => FourAdd.triple (x*x)) src support k
      have transfer (k : Fin 765) := arithmeticReturn sat link (i:=k.val) (by rw [ret];exact k.isLt)
      constructor
      · intro k
        let u : Fin 765 := ⟨k.val,by omega⟩
        have lane := transfer u
        rw [ChildUse.result,evalForm] at lane
        simpa only [u,selected,dite_eq_left k.isLt] using lane.trans (read u)
      · intro k
        let u : Fin 765 := ⟨510+k.val,by omega⟩
        have lane := transfer u
        rw [ChildUse.result,evalForm] at lane
        simpa only [u,selected,show ¬510+k.val<510 by omega,dite_false,Nat.add_sub_cancel_left,Nat.add_assoc]
          using lane.trans (read u)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
