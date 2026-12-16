import Proofs.Hash.Blake2b.Compression
import Spec.Recovery.Primitives
import Proofs.Transaction.Public.Bytes

/-! Word order, byte counters and block chaining for Recovery's
personalized BLAKE2b-512 hash. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open HashBased RecoveryJoinSplit.Blake2b PackedAdder

def byteBit (a : Array UInt8) (k : Nat) := (a[k/8]?.getD 0).toNat.testBit (k%8)
private def fromLE (bs : List UInt8) := bs.foldr (fun b x => b.toNat+256*x) 0

private theorem fromLE_bit (bs : List UInt8) (k : Nat) :
    (fromLE bs).testBit k = (bs[k/8]?.getD 0).toNat.testBit (k%8) := by
  induction bs generalizing k with
  | nil => simp [fromLE]
  | cons b bs ih =>
    change (b.toNat+256*fromLE bs).testBit k = _
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add (i := 8) (fromLE bs) b.toNat_lt]
    by_cases h : k < 8
    · simp [h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    · have hk : k/8 = (k-8)/8+1 := by omega
      simp [h,ih,hk,show (k-8)%8 = k%8 by omega]

theorem littleBit (a : Array UInt8) (k : Nat) : (RecoveryJoinSplit.littleNat a).testBit k = byteBit a k := by
  simpa [RecoveryJoinSplit.littleNat,fromLE,byteBit,Array.foldr_toList] using fromLE_bit a.toList k

theorem readWordBit (a : Array UInt8) (off k : Nat) (hk : k < 64) :
    (readWord a off).getLsbD k = (a[off+k/8]?.getD 0).toNat.testBit (k%8) := by
  let bs := (List.range 8).map fun i => a[off+i]?.getD 0
  have val : readWord a off = BitVec.ofNat 64 (fromLE bs) := by
    simp [readWord,bs,fromLE,List.foldr_map]
  rw [val,BitVec.getLsbD_ofNat,decide_eq_true hk,Bool.true_and,fromLE_bit]
  have hi : k/8 < 8 := by omega
  simp [bs,hi]

def personal : Bytes 16 := ⟨"Zcash_ExpandSeed".toUTF8.data,by decide⟩

def personalCV : Vector Word 8 := Vector.ofFn fun i =>
  iv.get i ^^^ if i.val = 0 then 0x01010040 else if i.val ≥ 6 then
    readWord personal.toArray (8*(i.val-6)) else 0

def block (a : Array UInt8) (i : Nat) : Vector Word 16 :=
  Vector.ofFn fun j => readWord a (128*i+8*j.val)

def serialize (s : Vector Word 8) : Bytes 64 :=
  Vector.ofFn fun i => (s[i.val/8]!.toNat >>> (8*(i.val%8))).toUInt8

theorem serializedBit (s : Vector Word 8) (k : Fin 512) :
    byteBit (serialize s).toArray k.val = s[k.val/64]!.getLsbD (k.val%64) := by
  unfold byteBit
  rw [Array.getElem?_eq_getElem (by simp; omega)]
  simp only [Vector.getElem_toArray,serialize,Vector.getElem_ofFn]
  change (BitVec.ofNat 8 (_ >>> _)).getLsbD (k.val%8) = _
  rw [BitVec.getLsbD_ofNat,decide_eq_true (by omega),Bool.true_and,Nat.testBit_shiftRight,
    BitVec.testBit_toNat]
  rw [show (k.val/8)/8 = k.val/64 by omega,show 8*(k.val/8%8)+k.val%8 = k.val%64 by omega]

attribute [local irreducible] compress readWord

/-- All Recovery calls except note-commitment randomness fit in one block. -/
theorem hashOne (a : Array UInt8) (fits : a.size ≤ 128) :
    hash personal a = serialize (compress personalCV (block a 0) a.size true) := by
  have blocks : max 1 ((a.size+127)/128) = 1 := by omega
  simp only [RecoveryJoinSplit.Blake2b.hash,blocks,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,Id.run_pure,pure_bind]
  change serialize (compress personalCV (block a 0) (min a.size 128) true) = _
  rw [Nat.min_eq_left fits]

/-- The note-commitment randomness call has 169 bytes. The second compression
takes the first digest as CV and a cumulative byte counter. -/
theorem hashTwo (a : Array UInt8) (lo : 128 < a.size) (hi : a.size ≤ 256) :
    hash personal a = serialize (compress (compress personalCV (block a 0) 128 false) (block a 1) a.size true) := by
  have blocks : max 1 ((a.size+127)/128) = 2 := by omega
  simp only [RecoveryJoinSplit.Blake2b.hash,blocks,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,Id.run_pure,pure_bind]
  change serialize (compress (compress personalCV (block a 0) (min a.size 128) false)
    (block a 1) (min a.size 256) true) = _
  rw [Nat.min_eq_right (by omega),Nat.min_eq_left hi]

end Ironwood.R1CS.Circuit.RecoveryBlake2
