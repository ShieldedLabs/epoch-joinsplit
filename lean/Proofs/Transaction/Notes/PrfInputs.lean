import Proofs.Transaction.Notes.PrfMessages
import Proofs.Transaction.Prf.InputCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteParent
open RecoveryJoinSplit TransferPrf RecoveryBlake2 PackedAdder

def AllInputs {C} (prf : Groups C) (note : ChipGroup) (cm : Nat) (ix : PortIndex) (W : Witness C.numWords) :=
  ∀ (j : Fin 4) (b : Bool), let c := (sites prf note cm j b).1
    Inputs (C:=C) c ix 0 (!b) W ∧ (b=true → Inputs (C:=C) c ix 1 true W)

set_option maxRecDepth 8192
attribute [local irreducible] Calls.checkBlock Inputs block personalCV noteOperands keys Orchard.parameters material

/-- All 19,968 physical compression-input copy lanes across the eight note
expansions. Each note uses one psi block and two randomness blocks. -/
theorem inputCopies {C prf s t W} (family : @TransferPrf.Placed C prf s t W)
    {note cm} (parents : ∀ j : Fin 4, Values cm s t j (note.pinVal W j.val)) (unit : W.bit 0 0=true)
    (ix : PortIndex) (checks : ∀ j b, (sites prf note cm j b).1.checkCalls C ix=true) :
    AllInputs prf note cm ix W := by
  intro j b
  let u := noteUse j b
  let c := (sites prf note cm j b).1
  let m := material s t u
  have bytes : c.record.bytes W=m.message := (parents j).record b
  have checked := checks j b
  have num : c.two=b := by cases b <;> rfl
  change c.checkCalls C ix=true at checked
  simp only [Calls.checkCalls,Bool.and_eq_true,num] at checked
  obtain ⟨⟨small,first⟩,second⟩ := checked
  have dataSize : c.record.size≤223 := of_decide_eq_true small
  let p := family u
  have length : m.message.size=33+c.record.size := bytes ▸ c.record.bytes_size W
  have initial (k : Fin 512) : wordsBit personalCV k.val=eval W (c.cvSource 0 k.val) :=
    (evalConstOfUnit unit _).symm
  by_cases two : b=true
  · have long : u.two=true := by simp [u,noteUse,two,Use.two]
    have extra : 95<c.record.size := of_decide_eq_true (num.trans two)
    have shortCount : c.count 0=128 := by unfold Calls.count;simp [Nat.min_eq_right (by omega : 128≤33+c.record.size)]
    have finalCount : c.count 1=m.message.size := by
      rw [Calls.count,length,Nat.min_eq_left];omega
    have firstBlock := p.firstBlock long
    have lastBlock := p.lastBlock long
    have link := p.chain long
    rw [long] at lastBlock link
    have block₀ : HonestBlock c.chip (c.group.pinVal W (c.first+0)) personalCV (block (c.record.bytes W) 0) (c.count 0) (!b) := by
      rw [shortCount,bytes,two]
      exact firstBlock
    have block₁ : HonestBlock c.chip (c.group.pinVal W (c.first+1)) (cv (c.group.pinVal W (c.first+1)))
        (block (c.record.bytes W) 1) (c.count 1) true := by
      rw [finalCount,bytes]
      exact lastBlock
    have secondOK : c.checkBlock C ix 1 true := by simpa only [two,↓reduceIte] using second
    refine ⟨block₀.copies first unit initial,fun _ => block₁.copies secondOK unit ?_⟩
    intro k
    rw [Calls.cvSource,ite_eq_right (by decide : (1:Nat)≠0),Fin.ofNat_val_eq_self,evalReturned]
    exact link k
  · have short : u.two=false := by simp [u,noteUse,two,Use.two]
    have below : c.record.size≤95 := by have q : c.two=false := num.trans (Bool.eq_false_iff.mpr two);simpa [Calls.two] using q
    have count : c.count 0=m.message.size := by rw [Calls.count,length,Nat.min_eq_left];omega
    have block₀ := p.onlyBlock short
    rw [short] at block₀
    have h : HonestBlock c.chip (c.group.pinVal W (c.first+0)) personalCV (block (c.record.bytes W) 0) (c.count 0) (!b) := by
      rw [count,bytes,Bool.eq_false_iff.mpr two]
      exact block₀
    exact ⟨h.copies first unit initial,fun h => False.elim (two h)⟩

end Ironwood.R1CS.Circuit.JoinSplit.NoteParent
