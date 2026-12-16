import Proofs.Curve.Addition.DoubleAdd.Last

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open FourAdd FourWindows FixedLookup PointFrame PositionalPorts PoseidonProof
open RecoveryJoinSplit.PallasGroup (G forget forget_onCurve forget_add)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192

def operand (i : Fin 64) (k : Nat) :=
  if k<510 then Four.Loop.accPin i.val+k else 28628+1275*i.val+(k-510)

def resultPin (i : Fin 64) := 29393+1275*i.val

theorem operandBound (i : Fin 64) (k : Fin 1275) : operand i k.val ≤ 110227 := by
  unfold operand
  split
  · cases i with
    | mk n h => cases n <;> simp only [Four.Loop.accPin] <;> omega
  · omega

structure Step (body : ChipBody) (i : Fin 64) (parent v : Nat → Bool) : Prop where
  unit : v 0=true
  sat : body.LocalHolds v
  products : ∀ j, (prodPins j).Ready false v
  args : ∀ k : Fin 1275, v (1+k.val)=parent (operand i k.val)
  returned : ∀ k : Fin 510, v (64636+k.val)=parent (resultPin i+k.val)

theorem Ready.step {C} {f : Family C} (prog : Writer f) {body w s p parent split digits}
    (r : Ready body w s p parent split digits) (i : Fin 64) :
    ∃ v, Step f.group.group.body i parent v := by
  let n := -((natAt w 511:Int) • p)
  let a := partialSum p n parent i.val
  let q := bitSum p n parent (63-i.val)
  let z (k : Nat) := if k=0 then true else parent (operand i (k-1))
  have early (k : Nat) : z (1+k)=parent (operand i k) := by simp [z]
  have late (k : Nat) (hk : k<765) : z (511+k)=packed q k := by
    let j : Fin 65 := ⟨63-i.val,by omega⟩
    rw [show 511+k=1+(510+k) by omega,early]
    have pos : operand i (510+k)=digitStart j+k := by
      simp only [j,operand,digitStart];split_ifs <;> omega
    rw [pos]
    exact r.correct j k hk
  have prev (k : Fin 510) : parent (Four.Loop.accPin i.val+k.val)=packed a k.val := by
    unfold a
    obtain ⟨m,hm⟩ := i
    cases m with
    | zero =>
      change parent (27863+k.val)=packed (partialSum p n parent 0) k.val
      rw [FourWindows.start]
      exact r.correct 64 k.val (by omega)
    | succ m => exact r.accumulator ⟨m,by omega⟩ k.val k.isLt
  have first : PointAt z 1 (forget a) := by
    intro k
    rw [early,operand,ite_eq_left k.isLt,prev]
    simp only [packed,dite_eq_left k.isLt]
  have other : PointAt z 511 (forget q) := by
    intro k
    rw [late k.val (by omega)]
    simp only [packed,dite_eq_left k.isLt]
  have cache : Reads z 1021 (triple ((coordinates (forget q)).1*(coordinates (forget q)).1)) := by
    apply readsOfBits
    intro k hk
    rw [show 1021+k=511+(510+k) by omega,late _ (by omega)]
    simp [packed]
  obtain ⟨v,keep,sat,products,out⟩ := prog.complete (forget_onCurve a) (forget_onCurve q) (w:=z) rfl
    ⟨first.reads.1,first.reads.2,other.reads.1,other.reads.2⟩ cache
  refine ⟨v,⟨(keep 0 (by decide)).symm,sat,products,fun k => (keep _ (by omega)).symm.trans (early _),?_⟩⟩
  intro k
  rw [out,resultPin,r.accumulator i k.val k.isLt,FourWindows.step p _ _ i.isLt]
  simp only [packed,dite_eq_left k.isLt,forget_add]
  rfl

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
