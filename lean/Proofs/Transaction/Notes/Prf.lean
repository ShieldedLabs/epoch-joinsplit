import Proofs.Transaction.Prf.Export
import Proofs.Transaction.Notes.Inputs

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open RecoveryBlake2 HashBased RecoveryJoinSplit PoseidonProof PointFrame PrfExport
open Epoch.Certified.Action (readBytes)
attribute [local irreducible] expandSeed readBytes
set_option maxRecDepth 8192

def payload (w : Nat → Bool) := readBytes w 1 72
def seed (w : Nat → Bool) := readBytes w 832 32

theorem recordSeed {C : ChipCircuit} (W : Witness C.numWords) (g : ChipGroup) (inv psi : Nat) (random : Bool) :
    seedBytes (noteRecord g inv psi random) W = seed (g.pinVal W inv) := by
  apply Path.bytesEq
  intro k hk
  cases random <;> simp [seedBytes,seed,noteRecord,Path.readBit _ _ _ _ (by omega : k<8*32),
    wire,eval,ChipGroup.pinVal]

private theorem fieldBit {C : ChipCircuit} (W : Witness C.numWords) (g : ChipGroup) (inv pin : Nat)
    (x : Base) (word : natAt (g.pinVal W inv) pin=x.val) (k : Fin 256) :
    eval W (fieldSource g inv pin k.val) = Path.byteBitAt (le 32 x.val) k.val := by
  rw [le_bit _ _ (x.isLt.trans (by decide : baseModulus < 2^(8*32)))]
  by_cases lo : k.val<255
  · rw [fieldSource,ite_eq_left lo]
    change (g.pinVal W inv (pin+k.val) ^^ false) = _
    rw [Bool.xor_false]
    exact PointFrame.readBit (a := x) word lo
  · have last : k.val=255 := by have := k.isLt; omega
    rw [fieldSource,ite_eq_right lo,last,Nat.testBit_lt_two_pow (x.isLt.trans (by decide : baseModulus<2^255))]
    rfl

theorem psiData {C : ChipCircuit} (W : Witness C.numWords) (g : ChipGroup) (inv psi : Nat)
    (rho : Base) (rh : natAt (g.pinVal W inv) 577 = rho.val) :
    dataBytes (noteRecord g inv psi false) W = le 32 rho.val := by
  apply Path.bytesEq
  intro k hk
  change Path.byteBitAt (readBytes (fun j => eval W (fieldSource g inv 577 j)) 0 32) k = _
  rw [Path.readBit _ _ 32 _ (by exact hk),Nat.zero_add]
  exact fieldBit W g inv 577 rho rh ⟨k,hk⟩

theorem rcmData {C : ChipCircuit} (W : Witness C.numWords) (g : ChipGroup) (inv pin : Nat)
    (rho psi : Base) (rh : natAt (g.pinVal W inv) 577 = rho.val) (ps : natAt (g.pinVal W inv) pin = psi.val) :
    dataBytes (noteRecord g inv pin true) W = payload (g.pinVal W inv) ++ le 32 rho.val ++ le 32 psi.val := by
  change readBytes _ 0 136 = _
  apply Path.bytesEq (n := 136)
  intro k hk
  have size : k<1088 := hk
  rw [Path.readBit _ _ 136 _ size,Nat.zero_add,bytes_append]
  by_cases mid : k<832
  · rw [ite_eq_left mid,bytes_append]
    by_cases low : k<576
    · rw [ite_eq_left low,payload,Path.readBit _ _ _ _ low]
      simp [noteRecord,low,wire,eval,ChipGroup.pinVal]
    · rw [ite_eq_right low]
      simpa [noteRecord,low,mid] using fieldBit W g inv 577 rho rh ⟨k-576,by omega⟩
  · rw [ite_eq_right mid]
    simpa [noteRecord,mid,show ¬k<576 by omega] using fieldBit W g inv pin psi ps ⟨k-832,by omega⟩

def psiValue (w : Nat → Bool) (rho : Base) := baseFromNat (expandSeed (seed w) 0x09 (le 32 rho.val).toArray)
def rcmValue (w : Nat → Bool) (rho psi : Base) := RecoveryJoinSplit.scalar (expandSeed (seed w) 0x0b
  ((payload w ++ le 32 rho.val ++ le 32 psi.val).toArray))

structure Randomness (w : Nat → Bool) (psi rcm : Nat) (rho : Base) : Prop where
  psiWord : natAt w psi = (psiValue w rho).val
  rcmWord : natAt w rcm = (rcmValue w rho (psiValue w rho)).val

/-- Exact field and scalar randomness used by one note, including both byte
encodings in the longer PRF. Both results are bound to caller return pins. -/
theorem randomness {C : ChipCircuit} {g : ChipGroup} {inv psi rcm : Nat}
    (short : Result C (noteRecord g inv psi false) baseModulus g inv psi)
    (long : Result C (noteRecord g inv psi true) scalarModulus g inv rcm) {pub W}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (rho : Base) (rh : natAt (g.pinVal W inv) 577 = rho.val) :
    Randomness (g.pinVal W inv) psi rcm rho := by
  have a := short sat layout
  rw [recordSeed W,psiData W g inv psi rho rh] at a
  have ps : natAt (g.pinVal W inv) psi = (psiValue _ rho).val := a
  have b := long sat layout
  rw [recordSeed W,rcmData W g inv psi rho _ rh ps] at b
  exact ⟨ps,b⟩

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
