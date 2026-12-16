import Proofs.Transaction.Notes.PrivatePoint
import Proofs.Transaction.Membership.Correctness
import Proofs.Transaction.Public.StatementCodec

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open HashBased RecoveryJoinSplit PackedAdder PointFrame PoseidonProof
open RecoveryJoinSplit.PointAddition (coordinates)
open Epoch.Certified.Action (readBytes)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

/-- First 255 bits of the compressed point are x, followed by the low y bit.
The raw private y coordinate starts after a padding bit. Multiplier returns
place it immediately after x. -/
structure PointPins where
  x : Nat
  y : Nat

def PointPins.pin (p : PointPins) (k : Nat) := if k<255 then p.x+k else p.y
def PointPins.Holds (s : PointPins) (w : Nat → Bool) (p : Point) :=
  Reads w s.x (coordinates p).1 ∧ Reads w s.y (coordinates p).2

theorem le_bit (n k : Nat) {v : Nat} (small : v<2^(8*n)) :
    Path.byteBitAt (le n v) k = v.testBit k := by
  change RecoveryBlake2.byteBit _ _ = _
  rw [← RecoveryBlake2.littleBit,Statement.littleNat_le n v small]

theorem encodingBit (p : Point) (k : Fin 256) :
    Path.byteBitAt p.encode k.val = if k.val < 255 then (coordinates p).1.val.testBit k.val
      else (coordinates p).2.val.testBit 0 := by
  cases p with
  | identity =>
    change Path.byteBitAt (le 32 0) k.val = if k.val<255 then (0 : Nat).testBit k.val else (0 : Nat).testBit 0
    simp only [le_bit 32 _ (by decide : 0<2^(8*32)),Nat.zero_testBit,ite_self]
  | affine x y =>
    change Path.byteBitAt (le 32 (x.val + 2^255 * (y.val%2))) k.val = _
    have xSmall := x.isLt.trans (by decide : baseModulus<2^255)
    have yLow := Nat.mod_lt y.val (by decide : 0<2)
    rw [le_bit 32 _ (by omega),Nat.add_comm x.val,Nat.testBit_two_pow_mul_add _ xSmall]
    by_cases low : k.val < 255
    · simp only [ite_eq_left low,coordinates]; rfl
    · have last : k.val = 255 := by have := k.isLt; omega
      simp only [last,Nat.sub_self]
      change (y.val % 2^1).testBit 0 = y.val.testBit 0
      simp

theorem PointPins.bit {s : PointPins} {w p} (ok : s.Holds w p) (k : Fin 256) :
    w (s.pin k.val) = Path.byteBitAt p.encode k.val := by
  rw [encodingBit]
  by_cases low : k.val<255
  · simpa only [pin,ite_eq_left low] using PointFrame.readBit ok.1 low
  · simpa only [pin,ite_eq_right low,Nat.add_zero] using PointFrame.readBit ok.2 (by decide : 0<255)

theorem bytes_append {n m} (a : Bytes n) (b : Bytes m) (k : Nat) :
    Path.byteBitAt (a++b) k = if k<8*n then Path.byteBitAt a k else Path.byteBitAt b (k-8*n) := by
  unfold Path.byteBitAt
  rw [Vector.toArray_append]
  by_cases low : k<8*n
  · rw [ite_eq_left low,Array.getElem?_append_left (by simp;omega)]
  · rw [ite_eq_right low,Array.getElem?_append_right (by simp;omega),Vector.size_toArray]
    have off : (k-8*n)/8=k/8-n := by omega
    have bit : (k-8*n)%8=k%8 := by omega
    rw [off,bit]

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
