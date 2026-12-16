import Proofs.Arithmetic.Binary.PackedAdder
import Proofs.Compiler.AffineEquality
import Spec.Recovery.Primitives

/-! From the physical 256-bit add and top-bit check, recover the canonical
255-bit integer used by the circuit's Pallas range checks. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Canonical
open PackedAdder

def value (w : Nat → Bool) (start : Nat) := decode w (consecutive start) 255
def check (body : ChipBody) (offset x sum modulus : Nat) : Bool :=
  checkAdder 255 body offset (padded x 255) (literal (2^255-modulus)) (consecutive sum) &&
    equalityGate body (offset+256) (sum+255) none

/-- Locate the contiguous carry constraints for a canonical 255-bit input
and an odd modulus. The first sum bit occurs in a three-term equation. -/
def locate (body : ChipBody) (x p : Nat) : Option (Nat × Nat) := Id.run do
  for e in [:64*body.packets] do
    if let #[0,a,s] := body.localB.pins e then
      if a == x && check body e x s p then return some (e,s)
  return none

/-- The checker accepts arbitrary pin offsets. The modulus may be the Pallas
base modulus or its scalar modulus. -/
theorem sound {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0 = true)
    {offset x sum p : Nat} (small : p ≤ 2^255) (ok : check body offset x sum p) : (value w x).toNat < p := by
  obtain ⟨add,top⟩ := Bool.and_eq_true_iff.mp ok
  have eq := (JoinSplit.addEquations_iff (by decide) ..).mp (checkAdder_sound add sat one)
  rw [decodePadded,decodeLiteral one] at eq
  change _ = (value w x).setWidth 256 + _ at eq
  let u := decode w (consecutive sum) 256
  have high : u.getLsbD 255 = false := by
    rw [decode_bit _ _ (by decide : 255 < 256)]
    simpa [consecutive,parity] using equalityGate_sound top sat one
  have max : u.toNat < 2^255 := by
    have msb : u.msb = false := by rwa [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.msb_eq_decide,Nat.reduceSub,decide_eq_false_iff_not] at msb
    omega
  have eqn : u.toNat = ((value w x).toNat + (2^255-p)) % 2^256 := by
    have c : 2^255-p < 2^256 := by omega
    simpa [u,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt ((value w x).toNat_lt_twoPow_of_le (by decide : 255 ≤ 256))] using congrArg BitVec.toNat eq
  have bound := (value w x).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at eqn
  omega

/-- An accepted packed circuit contains a canonical integer at this pin bus. -/
theorem placed {C : ChipCircuit} {group : ChipGroup} {i x p e s : Nat}
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : group ∈ C.groups.toList) (active : i < group.invocations)
    (ok : check group.body e x s p) (small : p ≤ 2^255)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W) :
    (value (group.pinVal W i) x).toNat < p :=
  sound (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 small ok

end Ironwood.R1CS.Circuit.JoinSplit.Canonical
