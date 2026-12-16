import Proofs.Curve.VariableBase.Caller

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PackedAdder PositionalPorts PoseidonProof RecoveryBlake2 PointFrame RecoveryJoinSplit
open Epoch.Certified.Action (readBytes)

def outputGd : PrivatePoint.Site := ⟨257,0,false⟩
def outputPk : PrivatePoint.Site := ⟨3329,2049,true⟩

def outputNote (w : Nat → Bool) : Output :=
  ⟨⟨outputGd.point w,readBytes w output.seed 32,amount w output.value⟩,outputPk.point w⟩

def inputOpening (w : Nat → Bool) : Opening :=
  ⟨VariableBase.inputGd.point w,readBytes w input.seed 32,amount w input.value⟩

structure OutputSpec (w z : Nat → Bool) : Prop where
  diversifier : (outputNote w).toOpening.valid
  recipient : (outputNote w).pk.onCurve
  fields : readBytes z 1 72 = fields (outputNote w).gd (outputNote w).pk (outputNote w).value
  rho : natAt z 577 = natAt w output.rho
  seed : readBytes z 832 32 = (outputNote w).seed

structure InputSpec (w z : Nat → Bool) : Prop where
  diversifier : (inputOpening w).valid
  fields : readBytes z 1 72 = fields (inputOpening w).gd
    ((inputOpening w).gd.scale (RecoveryJoinSplit.scalar (VariableBase.viewingKey w))) (inputOpening w).value
  rho : natAt z 577 = natAt w input.rho
  seed : readBytes z 832 32 = (inputOpening w).seed

structure Inst (C : ChipCircuit) where
  parent : GroupMember C
  note : GroupMember C
  side : Nat
  index : Nat

def Inst.call {C} (i : Inst C) (raw : ChildUse) :=
  {raw with parent := i.parent.group,parentIndex := i.side,child := i.note.group,childIndex := i.index}

def verifyOutput {C} (i : Inst C) (ix : PortIndex) (use : ChildUse)
    (gd : Global C fun W => let w := i.parent.group.pinVal W i.side; PrivatePoint.Valid outputGd w (outputGd.point w))
    (pk : Global C fun W => let w := i.parent.group.pinVal W i.side; PrivatePoint.Valid outputPk w (outputPk.point w)) :
    Option (PLift (Global C fun W => OutputSpec (i.parent.group.pinVal W i.side) (i.note.group.pinVal W i.index))) := do
  let a := i.call use
  if ok : output.check a C ix then
    return ⟨by
      intro pub W sat layout
      have d := gd sat layout
      have p := pk sat layout
      have args := arguments sat ok (gd := outputGd.point _) (pk := outputPk.point _) ⟨d.x,d.y⟩ ⟨p.x,p.y⟩
      exact ⟨⟨d.onCurve,d.finite rfl⟩,p.onCurve,args.payload,args.rho,args.seed⟩⟩
  else none

def verifyInput {C} (i : Inst C) (ix : PortIndex) (use variableUse : ChildUse)
    (gd : Global C fun W => let w := i.parent.group.pinVal W i.side;
      PrivatePoint.Valid VariableBase.inputGd w (VariableBase.inputGd.point w)) :
    Option (PLift (VariableBase.Result C variableUse.child variableUse.childIndex variableUse.definition.output →
      Global C fun W => InputSpec (i.parent.group.pinVal W i.side) (i.note.group.pinVal W i.index))) := do
  let a := i.call use
  let v := {variableUse with parent := i.parent.group,parentIndex := i.side}
  if ok : input.check a C ix && VariableBase.wires C ix v && i.side < i.parent.group.invocations &&
      wordMux i.parent.group.body 2307 [766] 256 511 4673 then
    return ⟨by
      intro mul pub W sat layout
      simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
      obtain ⟨note,var,bound,mux⟩ := ok
      have d := gd sat layout
      let w := i.parent.group.pinVal W i.side
      let p := VariableBase.inputGd.point w
      have pk : PointAt w 4928 (p.scale (RecoveryJoinSplit.scalar (VariableBase.viewingKey w))) :=
        VariableBase.receiver var i.parent.member bound mux gd mul sat layout
      have args := arguments sat note (gd := p) (pk := _) ⟨d.x,d.y⟩ pk.reads
      exact ⟨⟨d.onCurve,d.finite rfl⟩,args.payload,args.rho,args.seed⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
