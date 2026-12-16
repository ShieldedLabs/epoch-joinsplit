import Rust.Absorption
import Rust.Leaf.Funs
import Boundary.EntryBytes

/-! The actual little-endian words copied by the two Rust loops. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Commitment
open Entry (le64 le128)
set_option maxHeartbeats 950000
set_option maxRecDepth 5100

theorem word_bytes (a : BitVec 64) : a.toLEBytes = le64 a := by
  apply List.ext_getElem
  · simp [le64,BitVec.toLEBytes_length]
  intro i hi hj
  simp only [le64,List.getElem_ofFn]
  have len : i < 8 := by simpa [le64] using hj
  apply BitVec.eq_of_getLsbD_eq
  intro j hj'
  have ht := BitVec.toLEBytes_getElem_testBit a i j hi ⟨hj',by omega⟩
  simp only [Byte.testBit,BitVec.testBit_toNat] at ht
  rw [BitVec.getLsbD_extractLsb',ht,BitVec.getLsbD_eq_getElem (by omega),decide_eq_true hj',Bool.true_and]

theorem field_bytes (a b : BitVec 64) :
    (b ++ a).toLEBytes = le128 (b ++ a) := by
  rw [Entry.pair]
  apply List.ext_getElem
  · simp [le64,BitVec.toLEBytes_length]
  intro i hi hj
  have len : i < 16 := by simpa [le64] using hj
  apply BitVec.eq_of_getLsbD_eq
  intro j hj'
  have ht := BitVec.toLEBytes_getElem_testBit (b ++ a) i j hi ⟨hj',by omega⟩
  simp only [Byte.testBit,BitVec.testBit_toNat] at ht
  rw [ht,← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append]
  by_cases h : i < 8
  · rw [List.getElem_append_left (by simpa [le64])]
    simp only [le64,List.getElem_ofFn,
      BitVec.getLsbD_extractLsb',ite_eq_left (by omega : 8*i+j < 64),decide_eq_true hj',Bool.true_and]
  · rw [List.getElem_append_right (by simp [le64]; omega)]
    simp only [le64,List.getElem_ofFn,BitVec.getLsbD_extractLsb',ite_eq_right (by omega : ¬8*i+j < 64),decide_eq_true hj',Bool.true_and]
    simp only [List.length_ofFn,show 8*(i-8)+j = 8*i+j-64 by omega]

def low (x : F128) := BitVec.ofFin (LaneCodec.halves x 0)
def high (x : F128) := BitVec.ofFin (LaneCodec.halves x 1)

theorem packed (x : F128) : high x ++ low x = LaneCodec.bits x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add,LaneCodec.bits_value,Nat.add_comm,Nat.mul_comm]
  rfl

theorem join (a b : BitVec 64) :
    (a.setWidth 128 ||| (b.setWidth 128 <<< 64)) = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or,BitVec.getLsbD_append,BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64
  · simp [BitVec.getLsbD_setWidth,hi,h]
  · simp [hi,h,show 64 ≤ i by omega,show i-64 < 128 by omega]

end Ironwood.Verifier.Rust.Framing
