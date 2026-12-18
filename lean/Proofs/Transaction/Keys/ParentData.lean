import Proofs.Transaction.Notes.ParentWitness
import Proofs.Curve.Group

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyParent
open HashBased RecoveryJoinSplit TransferPrf PackedAdder
open RecoveryJoinSplit.PallasGroup

structure Layout where
  externalIvk : Nat
  internalIvk : Nat

def region (l : Layout) (i : Fin 18) : BusWriter.Region :=
  match i.val with
  | 0 => ⟨1,256⟩
  | 1 => ⟨257,512⟩
  | 2 => ⟨769,255⟩
  | 3 => ⟨1024,510⟩
  | 4 => ⟨2049,512⟩
  | 5 => ⟨2561,255⟩
  | 6 => ⟨2817,512⟩
  | 7 => ⟨3329,255⟩
  | 8 => ⟨3585,512⟩
  | 9 => ⟨4097,255⟩
  | 10 => ⟨l.externalIvk,255⟩
  | 11 => ⟨l.internalIvk,255⟩
  | 12 => ⟨l.externalIvk-510,510⟩
  | 13 => ⟨l.internalIvk-510,510⟩
  | 14 => ⟨l.externalIvk-765,255⟩
  | 15 => ⟨l.externalIvk+255,255⟩
  | 16 => ⟨l.internalIvk+255,255⟩
  | _ => ⟨4352,510⟩

def data (s : Statement) (t : Transfer) (i : Fin 18) (k : Nat) : Bool :=
  let materialFor := fun ix => material s t (.key ix)
  let key := keys Orchard.parameters t.spendingKey
  match i.val with
  | 0 => Path.byteBitAt t.spendingKey k
  | 1 => (NoteParent.digest (materialFor 0)).testBit k
  | 2 => (reduced (materialFor 0) (.key 0)).testBit k
  | 3 => PointFrame.coordBit (PointAddition.coordinates key.authorizationPoint) (Fin.ofNat 510 k)
  | 4 => (NoteParent.digest (materialFor 1)).testBit k
  | 5 => (reduced (materialFor 1) (.key 1)).testBit k
  | 6 => (NoteParent.digest (materialFor 2)).testBit k
  | 7 => (reduced (materialFor 2) (.key 2)).testBit k
  | 8 => (NoteParent.digest (materialFor 3)).testBit k
  | 9 => (reduced (materialFor 3) (.key 3)).testBit k
  | 10 => key.externalIvk.val.testBit k
  | 11 => key.internalIvk.val.testBit k
  | 12 => TransferInputs.TransferAddition.pointBit (TransferInputs.TransferAddition.viewPair s t false).2 k
  | 13 => TransferInputs.TransferAddition.pointBit (TransferInputs.TransferAddition.viewPair s t true).2 k
  | 14 => TransferInputs.TransferAddition.squareBit (TransferInputs.TransferAddition.viewPair s t false).1 k
  | 17 => TransferInputs.TransferAddition.pointBit (TransferInputs.TransferAddition.viewPair s t false).1 k
  | _ =>
    let a := TransferInputs.TransferAddition.viewPair s t (decide (i.val=16))
    TransferInputs.TransferAddition.pointBit (a.1.add a.2) (255+k)

def Values (l : Layout) (s : Statement) (t : Transfer) (w : Nat → Bool) :=
  ∀ (i : Fin 18) k, k<(region l i).width → w ((region l i).start+k)=data s t i k

private theorem existsBit (x : Nat) (small : x<2^255) (nz : x≠0) : ∃ k : Fin 255, x.testBit k.val=true := by
  by_contra h
  apply nz
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  by_cases lo : k<255
  · exact Bool.eq_false_iff.mpr (fun bit => h ⟨⟨k,lo⟩,bit⟩)
  · exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
attribute [local irreducible] Orchard.parameters expandSeed Point.scale
set_option maxRecDepth 8192

private theorem authCurve (sk : Bytes 32) : (keys Orchard.parameters sk).authorizationPoint.onCurve := by
  have h := Orchard.fixedBasesOnCurve.1
  have base : Orchard.parameters.spendGenerator.onCurve := by
    cases e : Orchard.parameters.spendGenerator <;> rw [e] at h
    case identity => trivial
    case affine => exact h.2
  have scaled := scale_eq (lift _ base) (RecoveryJoinSplit.scalar (expandSeed sk 6))
  rw [forget_lift] at scaled
  change (Orchard.parameters.spendGenerator.scale _).onCurve
  rw [scaled]
  exact forget_onCurve ((RecoveryJoinSplit.scalar (expandSeed sk 6)).val • lift _ base)

attribute [local irreducible] keys material

private theorem pointBit (p : Point) (curve : p.onCurve) (nonid : p≠.identity) :
    ∃ k : Fin 510, PointFrame.coordBit (PointAddition.coordinates p) k=true := by
  cases p with
  | identity => contradiction
  | affine x y =>
    have nz : y.val≠0 := by
      intro zero
      have eqn : (y : F)=0 := Fin.ext zero
      exact affine_y_ne_zero curve eqn
    obtain ⟨k,h⟩ := existsBit y.val (y.isLt.trans (by decide)) nz
    refine ⟨⟨255+k.val,by omega⟩,?_⟩
    simp only [PointFrame.coordBit,PointAddition.coordinates,ite_eq_right (by omega : ¬255+k.val<255),Nat.add_sub_cancel_left]
    exact h

theorem Values.nonzero {l s t w} (v : Values l s t w) (opening : transferRules Orchard.parameters s t) :
    (∃ k : Fin 510, w (1024+k.val)=true) ∧ (∃ k : Fin 255, w (l.externalIvk+k.val)=true) ∧
    (∃ k : Fin 255, w (l.internalIvk+k.val)=true) := by
  let key := keys Orchard.parameters t.spendingKey
  have valid : key.valid := opening.1
  obtain ⟨k,bit⟩ := pointBit key.authorizationPoint (authCurve _) valid.1
  have small (x : Base) := x.isLt.trans (by decide : baseModulus<2^255)
  obtain ⟨e,ext⟩ := existsBit key.externalIvk.val (small _) valid.2.1
  obtain ⟨i,inner⟩ := existsBit key.internalIvk.val (small _) valid.2.2
  exact ⟨⟨k,(v 3 k.val k.isLt).trans (by change PointFrame.coordBit (PointAddition.coordinates key.authorizationPoint) (Fin.ofNat 510 k.val)=true; rw [Fin.ofNat_val_eq_self];exact bit)⟩,
    ⟨e,(v 10 e.val e.isLt).trans ext⟩,⟨i,(v 11 i.val i.isLt).trans inner⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.KeyParent
