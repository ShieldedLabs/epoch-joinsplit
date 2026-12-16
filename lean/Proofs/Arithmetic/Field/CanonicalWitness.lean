import Proofs.Arithmetic.Reduction.WitnessTrace
import Proofs.Hash.Poseidon.Add

namespace Ironwood.R1CS.Circuit.JoinSplit.Canonical
open PackedAdder Reduction
set_option maxRecDepth 8192

private theorem zeroGate {body : ChipBody} {e pin : Nat} {w : Nat → Bool}
    (ok : equalityGate body e pin none) (zero : w pin = false) : HoldsAt body w e := by
  obtain ⟨_,a,b,c⟩ := of_decide_eq_true ok
  change ((body.localA.pins e).foldl _ false && (body.localB.pins e).foldl _ false) = (body.localC.pins e).foldl _ false
  simp [a,b,c,zero]

theorem honestGates {body : ChipBody} {e x p pin : Nat} (w : Nat → Bool)
    (checked : Canonical.check body e x pin p) (unit : w 0 = true)
    (r : Nat) (rval : (value w x).toNat = r) (hr : r < p) (pmax : p ≤ 2^255)
    (sum : decode w (consecutive pin) 256 = BitVec.ofNat 256 (r+(2^255-p))) :
    ∀ j < 257, HoldsAt body w (e+j) := by
  obtain ⟨adder,top⟩ := Bool.and_eq_true_iff.mp checked
  have rv : decode w (consecutive x) 255 = BitVec.ofNat 255 r := by
    rw [← rval]; simp [value,BitVec.ofNat_toNat]
  intro i hi
  by_cases lo : i < 256
  · apply checkAdder_complete adder unit _ _ lo
    rw [sum,decodePadded,decodeLiteral unit,rv,BitVec.ofNat_add]
    rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 255 ≤ 256) (show r < 2^255 by omega)]
  · rw [show i = 256 by omega]
    apply zeroGate top
    have atTop := congrArg (fun (v : BitVec 256) => v.getLsbD 255) sum
    rw [decode_bit _ _ (by decide : 255 < 256),BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (show r+(2^255-p) < 2^255 by omega)] at atTop
    simpa [consecutive,parity] using atTop

/-- A canonical field element extends to an honest assignment for the complete
physical range check while preserving every earlier witness bit. -/
theorem complete {body : ChipBody} {e x p pin : Nat} (checked : check body e x pin p)
    (w : Nat → Bool) (unit : w 0=true) (before : x+255≤pin) (r : Nat)
    (av : (value w x).toNat=r) (hr : r<p) (small : p≤2^255) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree (pin+256) v z → ∀ i<257, HoldsAt body z (e+i) := by
  let v := install w pin (r+(2^255-p))
  have keep : Agree pin w v := install_keep w pin _
  refine ⟨v,keep,fun z ext => ?_⟩
  have old := agree_trans keep (agree_lower ext (Nat.le_add_right ..))
  have read : (value z x).toNat=r := (congrArg BitVec.toNat (FieldAdd.read_keep old before)).symm.trans av
  exact honestGates z checked ((old 0 (by omega)).symm.trans unit) r read hr small (installed ext)

end Ironwood.R1CS.Circuit.JoinSplit.Canonical
