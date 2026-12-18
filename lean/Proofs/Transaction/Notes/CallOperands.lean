import Proofs.Transaction.Inputs.ParentData

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit NoteInput PositionalPorts PointFrame TransferPrf

structure CallOperands (pins : Pins) (w : Nat → Bool) (o : Opening) (p : Point) (r : Base) : Prop where
  gd : pins.gd.Holds w o.gd
  pk : pins.pk.Holds w p
  amount : ∀ k : Fin 64, w (pins.value+k.val)=o.value.getLsbD k.val
  rho : ∀ k : Fin 255, w (pins.rho+k.val)=r.val.testBit k.val
  seed : ∀ k : Fin 256, w (pins.seed+k.val)=Path.byteBitAt o.seed k.val

def argBit (o : Opening) (p : Point) (r : Base) (k : Nat) := if k<576 then Path.byteBitAt (fields o.gd p o.value) k
  else if k<831 then r.val.testBit (k-576) else Path.byteBitAt o.seed (k-831)

theorem CallOperands.atBit {pins w o pk rho} (a : CallOperands pins w o pk rho) (k : Fin 1087) :
    w (pins.pin k.val)=argBit o pk rho k.val := by
  by_cases old : k.val<576
  · rw [argBit,ite_eq_left old,fields,bytes_append]
    by_cases points : k.val<512
    · rw [ite_eq_left points,bytes_append]
      by_cases g : k.val<256
      · rw [ite_eq_left g,Pins.pin,ite_eq_left g]
        exact PointPins.bit a.gd ⟨k.val,g⟩
      · rw [ite_eq_right g,Pins.pin,ite_eq_right g,ite_eq_left points]
        exact PointPins.bit a.pk ⟨k.val-256,by omega⟩
    · rw [ite_eq_right points,Pins.pin,ite_eq_right (by omega : ¬k.val<256),ite_eq_right points,ite_eq_left old,
        le_bit 8 _ o.value.isLt,BitVec.testBit_toNat]
      exact a.amount ⟨k.val-512,by omega⟩
  · simp only [argBit,ite_eq_right old,Pins.pin,ite_eq_right (by omega : ¬k.val<256),ite_eq_right (by omega : ¬k.val<512)]
    by_cases r : k.val<831
    · simp only [ite_eq_left r];exact a.rho ⟨k.val-576,by omega⟩
    · simp only [ite_eq_right r];exact a.seed ⟨k.val-831,by omega⟩

theorem childArg {cm s t j w} (a : NoteParent.Values cm s t j w) (k : Fin 1087) :
    let v := noteOperands s t j
    w (1+k.val)=argBit v.1 v.2.1 v.2.2 k.val := by
  dsimp only
  by_cases low : k.val<576
  · rw [argBit,ite_eq_left low]
    exact a 0 k.val low
  · rw [argBit,ite_eq_right low]
    by_cases mid : k.val<831
    · rw [ite_eq_left mid,show 1+k.val=577+(k.val-576) by omega]
      exact a 1 (k.val-576) (by change k.val-576<255;omega)
    · rw [ite_eq_right mid,show 1+k.val=832+(k.val-831) by omega]
      exact a 2 (k.val-831) (by change k.val-831<256;omega)

def invocation (side : Fin 2) (old : Bool) : Fin 4 := ⟨2*side.val+(if old then 0 else 1),by split <;> omega⟩

attribute [local irreducible] keys Orchard.parameters NoteInput.recipient

theorem inputOperands (s : Statement) (t : Transfer) (j : Fin 2) :
    noteOperands s t (invocation j true) = ((t.inputs j).toOpening,
      recipient (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote,(t.inputs j).rho) := by
  fin_cases j <;> rfl

theorem outputOperands (s : Statement) (t : Transfer) (j : Fin 2) :
    noteOperands s t (invocation j false) = ((t.outputs j).toOpening,(t.outputs j).pk,s.nullifier j) := by
  fin_cases j <;> rfl

theorem inputArgs {g : RootGroups} {s t j w} (a : InputValues g.pins t j w) (op : transferRules Orchard.parameters s t) :
    let v := noteOperands s t (invocation j true)
    CallOperands NoteInput.input w v.1 v.2.1 v.2.2 := by
  have gd := inputGd (g:=g) a (op.2.2 j).1
  have pk : PointAt w 4928 (recipient (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote) := by
    intro k
    have h := a 7 k.val k.isLt
    change w (4928+k.val)=coordBit _ (Fin.ofNat 510 k.val) at h
    simpa only [Fin.ofNat_val_eq_self] using h
  rw [inputOperands]
  exact ⟨⟨gd.x,gd.y⟩,pk.reads,fun k => a 4 k.val k.isLt,fun k => a 5 k.val (by change k.val<256;omega),fun k => a 3 k.val k.isLt⟩

theorem outputArgs {g : RootGroups} {s t j w} (a : OutputValues g.pins s t j w) (op : transferRules Orchard.parameters s t) :
    let v := noteOperands s t (invocation j false)
    CallOperands NoteInput.output w v.1 v.2.1 v.2.2 := by
  have gd := outputGd (g:=g) a (op.2.2 j).2.1
  have pk := outputPk (g:=g) a (op.2.2 j).2.2.1
  rw [outputOperands]
  exact ⟨⟨gd.x,gd.y⟩,⟨pk.x,pk.y⟩,fun k => a 4 k.val k.isLt,fun k => a 0 k.val k.isLt,fun k => a 3 k.val k.isLt⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
