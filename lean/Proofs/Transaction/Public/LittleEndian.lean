import Mathlib.Data.Fintype.Fin
import Circuit.PublicInput
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace Ironwood.R1CS

def laneByte (w : BitVec 64) (k : ℕ) : UInt8 := ⟨w.extractLsb' (8 * k) 8⟩

private theorem extend_byte (x : UInt8) (s : ℕ) :
    BitVec.ofNat 64 (x.toNat <<< s) = x.toBitVec.setWidth 64 <<< s := by
  change _ = BitVec.ofNat 64 ((x.toBitVec.setWidth 64).toNat <<< s)
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  rfl

theorem readLe64_lane (pub : ByteArray) (off : ℕ) (k : Fin 8) :
    laneByte (readLe64 pub off) k = (pub[off + k.val]?).getD 0 := by
  unfold readLe64
  change laneByte (BitVec.ofNat 64 (([0,1,2,3,4,5,6,7] : List ℕ).foldl _ 0)) k = _
  simp only [List.foldl_cons, List.foldl_nil, BitVec.ofNat_or, extend_byte]
  fin_cases k <;> simp only [Nat.reduceMul, laneByte]
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    interval_cases bit <;> simp [BitVec.getLsbD_of_ge]


end Ironwood.R1CS
