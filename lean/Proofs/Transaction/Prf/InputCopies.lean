import Proofs.Transaction.Notes.PrfCopies

namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder JoinSplit JoinSplit.NoteParent

/-- The compressed physical port for one input bit of a given bus. -/
def inputLane (c : Calls) (ix : PortIndex) (block reg : Nat) (source : Nat → Refs) (k : Nat) :=
  ix (busRefs c.group (c.first+block) reg source k)

def Inputs {C : ChipCircuit} (c : Calls) (ix : PortIndex) (b : Nat) (last : Bool) (W : Witness C.numWords) :=
  (∀ k : Fin 512, Path.ZeroLane W (inputLane c ix b 0 (c.cvSource b) k.val)) ∧
  (∀ k : Fin 1024, Path.ZeroLane W (inputLane c ix b 8 (fun j => c.record.src (1024*b+j)) k.val)) ∧
  (∀ k : Fin 64, Path.ZeroLane W (inputLane c ix b 24 (fun j => constant ((BitVec.ofNat 64 (c.count b)).getLsbD j)) k.val)) ∧
  (∀ k : Fin 64, Path.ZeroLane W (inputLane c ix b 25 (fun j => constant ((flags last).getLsbD j)) k.val))

private theorem bus {C} {W : Witness C.numWords} {c : Calls} {ix b reg width src}
    (checked : busCheck C ix c.group (c.first+b) reg width src) (k : Fin (64*width))
    (agree : c.group.pinVal W (c.first+b) (1+64*reg+k.val)=eval W (src k.val)) :
    Path.ZeroLane W (inputLane c ix b reg src k.val) :=
  copied (List.all_eq_true.mp checked k.val (List.mem_range.mpr k.isLt)) agree

private theorem inputBit (w : Nat → Bool) (reg j k : Nat) (hk : k<64) :
    w (1+64*reg+(64*j+k))=(word w (input (reg+j))).getLsbD k := by
  rw [word,decode_bit _ _ hk]
  simp only [input,consecutive,parity,Bool.xor_false]
  congr 1;omega

attribute [local irreducible] block cv message personalCV

/-- A complete compression's chaining words, padded message, byte counter
and final flag zero every checked packed input-copy lane. -/
theorem HonestBlock.copies {C} {W : Witness C.numWords} {c : Calls} {ix b last v}
    (ok : c.checkBlock C ix b last) (unit : W.bit 0 0=true)
    (frame : HonestBlock c.chip (c.group.pinVal W (c.first+b)) v (block (c.record.bytes W) b) (c.count b) last)
    (chain : ∀ k : Fin 512, wordsBit v k.val=eval W (c.cvSource b k.val)) : Inputs (C:=C) c ix b last W := by
  simp only [Calls.checkBlock,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨cvOk,msgOk⟩,nOk⟩,flagOk⟩ := ok
  let w := c.group.pinVal W (c.first+b)
  have wordAt (k : Nat) (reg : Nat) : w (1+64*reg+k)=(word w (input (reg+k/64))).getLsbD (k%64) := by
    have h := inputBit w reg (k/64) (k%64) (Nat.mod_lt _ (by decide))
    rwa [Nat.div_add_mod] at h
  refine ⟨fun k => bus cvOk k ?_,fun k => bus msgOk k ?_,fun k => bus nOk k ?_,fun k => bus flagOk k ?_⟩
  · rw [←chain k]
    have j : k.val/64<8 := by omega
    have val := congrArg (fun z : Vector Word 8 => z[k.val/64]) frame.chain
    simp only [cv,Vector.getElem_ofFn] at val
    change w (1+64*0+k.val)=_
    rw [wordAt,Nat.zero_add,val]
    simp [wordsBit,getElem!_pos v (k.val/64) j]
  · rw [c.record.srcOfUnit unit]
    have j : k.val/64<16 := by omega
    have val := congrArg (fun z : Vector Word 16 => z[k.val/64]) frame.payload
    simp only [message,block,Vector.getElem_ofFn] at val
    change w (1+64*8+k.val)=_
    rw [wordAt,val,readWordBit _ _ _ (Nat.mod_lt _ (by decide))]
    unfold byteBit
    rw [show 128*b+8*(k.val/64)+k.val%64/8=(1024*b+k.val)/8 by omega,
      show k.val%64%8=(1024*b+k.val)%8 by omega]
  · rw [evalConstOfUnit unit]
    change w (1+64*24+k.val)=_
    rw [wordAt,Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mod_eq_of_lt k.isLt,frame.count]
  · rw [evalConstOfUnit unit]
    change w (1+64*25+k.val)=_
    rw [wordAt,Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mod_eq_of_lt k.isLt,frame.flag]

end Ironwood.R1CS.Circuit.RecoveryBlake2
