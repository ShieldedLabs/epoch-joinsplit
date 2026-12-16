import Proofs.Hash.Blake2b.Calls

/-! The personalized ExpandSeed integer at the input of each field or scalar
reduction. All arguments, block links, counters, flags and result links are
certified with packed copy equations. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder HashBased RecoveryJoinSplit.Blake2b
open Epoch.Certified.Action (readBytes)

def Calls.two (c : Calls) := decide (95 < c.record.size)
def Calls.lastIndex (c : Calls) := if c.two then 1 else 0

def Calls.checkCalls (c : Calls) (C : ChipCircuit) (ix : PortIndex) : Bool :=
  decide (c.record.size ≤ 223) && c.checkBlock C ix 0 (!c.two) &&
    (if c.two then c.checkBlock C ix 1 true else true)

structure Reducer where
  caller : ChipGroup
  callerIndex : Nat
  retPin : Nat
  group : ChipGroup
  invocation : Nat
  resultPin : Nat

def Reducer.check (r : Reducer) (c : Calls) (C : ChipCircuit) (ix : PortIndex) : Bool :=
  (List.finRange 512).all fun k =>
    bound C ix (r.caller.pinRef r.callerIndex (r.retPin+k.val)) (returned c.chip c.group (c.first+c.lastIndex) k) &&
    bound C ix (r.group.pinRef r.invocation (1+k.val)) (wire r.caller r.callerIndex (r.retPin+k.val))

attribute [local irreducible] compress RecoveryJoinSplit.Blake2b.hash personalCV block serialize byteBit check Calls.checkBlock

theorem hashBits {C : ChipCircuit} {pub : Witness C.publicWords} {w : Witness C.numWords}
    (sat : C.Satisfies pub w) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (c : Calls) (member : c.group ∈ C.groups.toList) (body : c.group.body = c.chip.body) (chip : check c.chip)
    {ix} (active : c.first+c.lastIndex < c.group.invocations) (ok : c.checkCalls C ix) (k : Fin 512) :
    eval w (returned c.chip c.group (c.first+c.lastIndex) k) = byteBit (hash personal (c.record.bytes w)).toArray k.val := by
  simp only [Calls.checkCalls,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨small,first⟩,second⟩ := ok
  have sz := c.record.bytes_size w
  have init (i : Fin 512) : eval w (c.cvSource 0 i.val) = wordsBit personalCV i.val := by
    simpa [Calls.cvSource] using evalConst sat (wordsBit personalCV i.val)
  by_cases more : 95 < c.record.size
  · have two : c.two = true := decide_eq_true more
    simp only [two,↓reduceIte,Bool.not_true] at first second
    simp only [Calls.lastIndex,two,↓reduceIte] at active ⊢
    have n0 : c.count 0 = 128 := Nat.min_eq_right (by omega)
    have n1 : c.count 1 = (c.record.bytes w).size := sz ▸ Nat.min_eq_left (by omega)
    rw [hashTwo _ (by omega) (by omega),serializedBit]
    change _ = wordsBit (compress _ _ _ true) k.val
    have chain (i : Fin 512) : eval w (c.cvSource 1 i.val) =
        wordsBit (compress personalCV (block (c.record.bytes w) 0) 128 false) i.val := by
      have val := blockOutput sat layout c member body chip (b := 0) (by omega) false (by rw [n0]; decide)
        first personalCV init i
      simpa only [Calls.cvSource,show ¬(1 : Nat) = 0 by decide,↓reduceIte,Fin.ofNat_val_eq_self,
        Nat.add_zero,n0] using val
    have val := blockOutput sat layout c member body chip active true (by rw [n1];omega)
      second _ chain k
    rwa [n1] at val
  · have two : c.two = false := decide_eq_false more
    simp only [two,Bool.not_false] at first
    simp only [Calls.lastIndex,two,Bool.false_eq_true,↓reduceIte] at active ⊢
    have n0 : c.count 0 = (c.record.bytes w).size := sz ▸ Nat.min_eq_left (by omega)
    rw [hashOne _ (by omega),serializedBit]
    change _ = wordsBit (compress _ _ _ true) k.val
    have val := blockOutput sat layout c member body chip active true (by rw [n0];omega)
      first personalCV init k
    rwa [n0] at val

/-- The 512-bit operand consumed by a checked reduction is the exact integer
from the independent Recovery specification on its caller's seed, tag and data. -/
theorem expandSeedInput {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (c : Calls) (member : c.group ∈ C.groups.toList) (body : c.group.body = c.chip.body) (chip : check c.chip)
    {ix} (active : c.first+c.lastIndex < c.group.invocations) (ok : c.checkCalls C ix)
    (r : Reducer) (out : r.check c C ix) :
    (decode (r.group.pinVal W r.invocation) (consecutive 1) 512).toNat =
      RecoveryJoinSplit.expandSeed (readBytes (fun j => eval W (c.record.seed j)) 0 32) c.record.tag
        (readBytes (fun j => eval W (c.record.data j)) 0 c.record.size).toArray := by
  change _ = RecoveryJoinSplit.littleNat (hash personal (c.record.bytes W)).toArray
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat,littleBit]
  by_cases hi : i < 512
  · let k : Fin 512 := ⟨i,hi⟩
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp out k (List.mem_finRange k))
    have pubBit := bound_sound sat a
    have wireBit := bound_sound sat b
    rw [decode_bit _ _ hi]
    change parity (r.group.pinVal W r.invocation) [1+i] = _
    simp only [wire,eval,Bool.xor_false] at wireBit
    simpa only [parity,Bool.xor_false,ChipGroup.pinVal,k] using (wireBit.trans pubBit).trans (hashBits sat layout c member body chip active ok k)
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),byteBit,Array.getElem?_eq_none (by simp; omega)]
    simp

end Ironwood.R1CS.Circuit.RecoveryBlake2
