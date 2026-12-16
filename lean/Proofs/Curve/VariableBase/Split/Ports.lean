import Proofs.Curve.VariableBase.Loop.Windows
import Proofs.Curve.VariableBase.Points

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
open PackedAdder PoseidonProof BinaryWords RecoveryBlake2 PositionalPorts
open RecoveryJoinSplit.PallasGroup.ScalarSplit (coefficient)
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value

structure Statement (w : Nat → Bool) : Prop where
  equation : coefficient (FourWindows.signed w 27599) (FourWindows.signed w 27665) ≡
    (natAt w 511:Int)*coefficient (FourWindows.signed w 27731) (FourWindows.signed w 27797)
       [ZMOD (RecoveryJoinSplit.scalarModulus:Int)]
  nonzero : ¬(FourWindows.signed w 27731=0 ∧ FourWindows.signed w 27797=0)
  cRange : -(2^65) ≤ FourWindows.signed w 27731 ∧ FourWindows.signed w 27731 ≤ 2^65
  dRange : -(2^65) ≤ FourWindows.signed w 27797 ∧ FourWindows.signed w 27797 ≤ 2^65

theorem samePart {v w : Nat → Bool} (off : Nat) (small : off+66≤264)
    (copy : ∀ i<264, w (27599+i)=v (256+i)) :
    FourWindows.signed w (27599+off)=part v (256+off) := by
  have bits : ∀ i<66, w (27599+off+i)=v (256+off+i) := fun i hi => by
    simpa only [Nat.add_assoc] using copy (off+i) (by omega)
  have d (n : Nat) (hn : n≤65) : Integer.digits w (27599+off) n=Integer.digits v (256+off) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Integer.digits,Integer.digits,ih (by omega),bits n (by omega)]
  unfold FourWindows.signed FourWindows.half part
  simp only [Nat.add_zero,d 65 (le_refl _),bits 65 (by decide)]
  norm_num [offset]

def fromChild {C} (ix : PortIndex) (g : ChipGroup) (inv : Nat) (raw : ChildUse)
    (child : GroupMember C) (definition : ChipDef) : Option (PLift (Global C fun W => Statement (g.pinVal W inv))) := do
  let a := {raw with parent:=g,parentIndex:=inv,child:=child.group,definition:=definition}
  let proof ← check child.group.body definition.output
  if h : a.check C ix ∧ a.site.args.size=255 ∧ a.site.retBits=264 ∧ a.site.retPin=27599 ∧
      block a 0 511 255 ∧ definition.output=pins 256 264 ∧ a.childIndex<a.child.invocations then
    return ⟨by
      intro pub W sat layout
      let v := a.child.pinVal W a.childIndex
      let w := g.pinVal W inv
      obtain ⟨link,size,ret,pin,args,output,active⟩ := h
      have scalar := proof.down v (C.frameHolds_of_checkedPlacement layout sat child.member active) sat.1.2.2.1
      have inputs : natAt w 511=natAt v 1 := by
        unfold natAt Canonical.value
        apply congrArg BitVec.toNat
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
        exact (blockBit sat link args (by omega) ⟨i,hi⟩).symm
      have copy (i : Nat) (hi : i<264) : w (27599+i)=v (256+i) := by
        have h := arithmeticReturn sat link (i:=i) (by omega)
        rw [pin,ChildUse.result,evalForm] at h
        change _=parity v (definition.output[i]?.getD #[]).toList at h
        simpa only [output,pins,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,parity,Bool.xor_false] using h
      have aeq := samePart 0 (by decide) copy
      have beq := samePart 66 (by decide) copy
      have ceq := samePart 132 (by decide) copy
      have deq := samePart 198 (by decide) copy
      simp only [Nat.reduceAdd,Nat.add_zero] at aeq beq ceq deq
      dsimp only [w] at aeq beq ceq deq inputs
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [inputs,aeq,beq,ceq,deq] using scalar.equation
      · simpa only [ceq,deq] using scalar.nonzero
      · simpa only [ceq] using partBound v 388
      · simpa only [deq] using partBound v 454⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
