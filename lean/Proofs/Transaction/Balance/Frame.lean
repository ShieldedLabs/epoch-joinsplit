import Circuit.JoinSplit
import Proofs.Transaction.Balance.Conservation
import Proofs.Arithmetic.Binary.PackedAdder

/-! The certificate checks the three sparse matrices of a compiled Recovery
JoinSplit balance frame. The assignment to intermediate sums is arbitrary.
Only the 320 input bits occur in the resulting signed conservation law. -/
namespace Ironwood.R1CS.Circuit.JoinSplit

open PackedAdder

private def amount (start : Nat) : PinWord := fun i => if i < 64 then [start + i] else []
private def signedNet : PinWord := fun i => [257 + min i 63]

/-- Exact signed balance certificate for a frame body. It inspects the
operands of all 198 constraints, including both high carry bits. -/
def checkBalanceBody (body : ChipBody) : Bool :=
  checkAdder 65 body 0 (amount 1) (amount 65) (consecutive 321) &&
  checkAdder 65 body 66 (amount 129) (amount 193) (consecutive 387) &&
  checkAdder 65 body 132 (consecutive 387) signedNet (consecutive 321)

/-- Decode one of the five 64-bit input words at its first local pin. -/
def balanceInput (pins : Nat → Bool) (start : Nat) : BitVec 64 :=
  decode pins (consecutive start) 64

theorem balanceInput_bit (pins : Nat → Bool) (start k : Nat) (hk : k < 64) :
    (balanceInput pins start).getLsbD k = pins (start+k) := by
  rw [balanceInput, decode_bit _ _ hk]
  simp [consecutive, parity]

private theorem decode_amount (pins : Nat → Bool) (start : Nat) :
    decode pins (amount start) 66 = (balanceInput pins start).zeroExtend 66 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp only [hi, decide_true, Bool.true_and, amount, ite_eq_left h, balanceInput, decode_bit _ _ h, consecutive]
  · simp [hi, amount, h, parity, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

private theorem decode_signedNet (pins : Nat → Bool) :
    decode pins signedNet 66 = (balanceInput pins 257).signExtend 66 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi, BitVec.getLsbD_signExtend]
  by_cases h : i < 64
  · simp only [hi, decide_true, Bool.true_and, ite_eq_left h, balanceInput, decode_bit _ _ h, signedNet,
      consecutive, Nat.min_eq_left (by omega : i ≤ 63)]
  · simp only [hi, decide_true, Bool.true_and, ite_eq_right h, balanceInput, BitVec.msb_eq_getLsbD_last,
      decode_bit _ _ (by decide : 63 < 64),
      signedNet, consecutive, Nat.min_eq_right (by omega : 63 ≤ i)]

/-- Soundness of the emitted balance constraints for arbitrary Boolean witness pins. -/
theorem balanceBody_sound {body : ChipBody} (checked : checkBalanceBody body)
    {pins : Nat → Bool} (sat : body.LocalHolds pins) (one : pins 0 = true) :
    ((balanceInput pins 1).toNat : Int) + (balanceInput pins 65).toNat =
      ((balanceInput pins 129).toNat : Int) + (balanceInput pins 193).toNat +
        (balanceInput pins 257).toInt := by
  obtain ⟨⟨a, b⟩, c⟩ := (by simpa only [checkBalanceBody, Bool.and_eq_true] using checked)
  apply (balanceFrameEquations_iff ..).mp
  exact ⟨_, _, by simpa only [Nat.reduceAdd,decode_amount] using checkAdder_sound a sat one,
    by simpa only [Nat.reduceAdd,decode_amount] using checkAdder_sound b sat one,
    by simpa only [Nat.reduceAdd,decode_signedNet] using checkAdder_sound c sat one⟩

/-- A satisfying global witness conserves value at every invocation of a
checked balance group in the compiled circuit. -/
theorem placedBalance_sound (C : ChipCircuit)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    {g : ChipGroup} (hg : g ∈ C.groups.toList) {i : Nat} (hi : i < g.invocations)
    (checked : checkBalanceBody g.body) :
    let pins := g.pinVal W i
    ((balanceInput pins 1).toNat : Int) + (balanceInput pins 65).toNat =
      ((balanceInput pins 129).toNat : Int) + (balanceInput pins 193).toNat +
        (balanceInput pins 257).toInt :=
  balanceBody_sound checked (C.frameHolds_of_checkedPlacement layout sat hg hi) sat.1.2.2.1

end Ironwood.R1CS.Circuit.JoinSplit
