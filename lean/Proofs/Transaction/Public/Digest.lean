import Proofs.Transaction.Public.Bytes
import Proofs.Hash.Blake3.Aligned

namespace Epoch.Certified.DirectHash
open HashBased HashBased.Relations HashBased.BLAKE3

def bits (v : Bytes n) : List Bool := List.ofFn fun i : Fin (8*n) =>
  (v.toArray[i.val / 8]?.getD 0).toNat.testBit (i.val % 8)

@[simp] theorem bits_length (v : Bytes n) : (bits v).length = 8*n := by simp [bits]
theorem bits_injective {a b : Bytes n} (eqb : bits a = bits b) : a = b := by
  apply bytes_ext
  intro i j
  let t := 8*i.val+j.val
  have ht : t < 8*n := by dsimp [t]; have := i.isLt; have := j.isLt; omega
  have e := congrArg (fun l : List Bool => l[t]?) eqb
  simp only [bits, List.getElem?_ofFn, dite_eq_left ht, Option.some.injEq] at e
  have d : t / 8 = i.val := by dsimp [t]; have := j.isLt; omega
  have r : t % 8 = j.val := by dsimp [t]; have := j.isLt; omega
  rw [d,r,Array.getElem?_eq_getElem (by simp),
    Array.getElem?_eq_getElem (by simp)] at e
  exact e
def keyCV (k : Digest) : CV := Vector.ofFn fun i => readWord k.toArray (4*i.val)
def blockWords (data : Array UInt8) (off : Nat) : State := fun i => readWord data (off+4*i.val)
def digestBytes (cv : CV) : Digest := Vector.ofFn fun i =>
  (cv[i.val/4]!.toNat >>> (8*(i.val%4))).toUInt8

attribute [local irreducible] compressValue

theorem single_chunk (k : CV) (mode : Nat) (a : Array UInt8) (small : a.size ≤ 1024) :
    hashValue k mode a = digestBytes (chunk k mode 0 a true) := by
  have cnt : max 1 ((a.size+1023)/1024) = 1 := by omega
  simp [hashValue, cnt, Array.range, digestBytes, Array.extract_eq_self_of_le small]

set_option maxHeartbeats 20000 in
theorem readWord_bit (a : Array UInt8) (s j : Nat) (hj : j < 32) :
    (readWord a s).getLsbD j = (a[s+j/8]?.getD 0).toNat.testBit (j%8) := by
  let b := fun k => (a[s+k]?.getD 0).toNat
  have bound (k) : b k < 256 := UInt8.toNat_lt _
  have repr : readWord a s = BitVec.ofNat 32
      (2^24*b 3 + (2^16*b 2 + (2^8*b 1 + b 0))) := by
    have val : (List.range 4).foldl (fun n k => n + (b k <<< (8*k))) 0 =
        2^24*b 3 + (2^16*b 2 + (2^8*b 1 + b 0)) := by
      change 0 + (b 0 <<< 0) + (b 1 <<< 8) + (b 2 <<< 16) + (b 3 <<< 24) = _
      simp only [Nat.shiftLeft_eq]
      omega
    exact congrArg (BitVec.ofNat 32) val
  rw [repr, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and]
  rw [Nat.testBit_two_pow_mul_add (b := 2^16*b 2 + (2^8*b 1 + b 0)) (i := 24) (b 3) (by have := bound 0; have := bound 1; have := bound 2; omega)]
  split_ifs with h24
  · rw [Nat.testBit_two_pow_mul_add (b := 2^8*b 1 + b 0) (i := 16) (b 2) (by have := bound 0; have := bound 1; omega)]
    split_ifs with h16
    · rw [Nat.testBit_two_pow_mul_add (i := 8) (b 1) (bound 0)]
      split_ifs with h8
      · change _ = (b (j/8)).testBit (j%8)
        rw [show j/8=0 by omega, Nat.mod_eq_of_lt h8]
      · change _ = (b (j/8)).testBit (j%8)
        rw [show j/8=1 by omega, show j%8 = j-8 by omega]
    · change _ = (b (j/8)).testBit (j%8)
      rw [show j/8=2 by omega, show j%8 = j-16 by omega]
  · change _ = (b (j/8)).testBit (j%8)
    rw [show j/8=3 by omega, show j%8 = j-24 by omega]

def wordsBits [NeZero k] (w : Fin k → Word) : List Bool := List.ofFn fun i : Fin (32*k) =>
  (w (Fin.ofNat k (i.val/32))).getLsbD (i.val%32)

@[simp] theorem wordsBits_length [NeZero k] (w : Fin k → Word) : (wordsBits w).length = 32*k := by simp [wordsBits]
set_option maxRecDepth 4096
set_option maxHeartbeats 250000
private theorem wordLength [NeZero k] (f : Fin k → Word) : (wordsBits f).length = 32*k :=
  List.length_ofFn

private theorem digest_get (v : CV) (i : Nat) (hi : i < 32) :
    ((digestBytes v).toArray[i]?.getD 0) = (v[i/4]!.toNat >>> (8*(i%4))).toUInt8 := by
  rw [Array.getElem?_eq_getElem (by simpa using hi),Option.getD_some]
  simp only [Vector.getElem_toArray,digestBytes,Vector.getElem_ofFn]

attribute [local irreducible] bits wordsBits digestBytes readWord blockWords keyCV

theorem digestBits (cv : CV) : bits (digestBytes cv) = wordsBits cv.get := by
  apply List.ext_getElem (by rw [bits_length,wordLength])
  intro i hi hj
  have bound : i < 256 := by simpa only [bits_length] using hi
  have byteBound : i/8 < 32 := by omega
  have wordBound : i/32 < 8 := by omega
  simp only [bits,wordsBits,List.getElem_ofFn,digest_get cv (i/8) byteBound]
  have rhs : cv.get (Fin.ofNat 8 (i/32)) = cv[i/32] := by
    change cv[(i/32)%8] = cv[i/32]
    simp [Nat.mod_eq_of_lt wordBound]
  rw [rhs]
  rw [show i/8/4 = i/32 by omega, getElem!_pos cv (i/32) wordBound]
  change (BitVec.ofNat 8 (cv[i/32].toNat >>> (8*(i/8%4)))).getLsbD (i%8) = _
  rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega : i%8 < 8), Bool.true_and, Nat.testBit_shiftRight,
    BitVec.testBit_toNat, show 8*(i/8%4)+i%8 = i%32 by omega]

end Epoch.Certified.DirectHash
