import Proofs.Arithmetic.Field.Add

namespace Ironwood.R1CS.Circuit.JoinSplit.FieldSub
open PackedAdder
def complement (a : PinWord) : PinWord := fun i => 0 :: a i

/-- Subtraction uses a 256-bit complemented sum. Its complemented high bit
conditionally adds the modulus to the low 255 bits. -/
def checkWith (body : ChipBody) (e : Nat) (x : PinWord) (y raw result p : Nat) : Bool :=
  checkAdder 255 body e (complement x) (padded y 255) (consecutive raw) &&
  checkAdder 254 body (e+256) (complement (consecutive raw))
    (fun k => if p.testBit k then [0,raw+255] else []) (consecutive result)

def check (body : ChipBody) (e x y raw result p : Nat) := checkWith body e (padded x 255) y raw result p

theorem decodeComplement {w : Nat → Bool} (one : w 0 = true) (a : PinWord) (bits : Nat) :
    decode w (complement a) bits = ~~~(decode w a bits) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode_bit _ _ hi,BitVec.getLsbD_not,decide_eq_true hi,Bool.true_and,complement,parity,one,Bool.true_xor]

theorem low {w : Nat → Bool} (start : Nat) :
    decode w (consecutive start) 255 = (decode w (consecutive start) 256).setWidth 255 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi,BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and,decode_bit _ _ (by omega : i<256)]

theorem correction {w : Nat → Bool} (one : w 0 = true) (raw p : Nat) :
    decode w (fun k => if p.testBit k then [0,raw+255] else []) 255 =
      if w (raw+255) then 0 else BitVec.ofNat 255 p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi]
  cases flag : w (raw+255) <;> cases bit : p.testBit i <;> simp only [Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,bit,parity,flag,one,Bool.xor_false,Bool.xor_self] <;> exact (BitVec.getLsbD_zero ..).symm

/-- The two physical word equations suffice to recover the canonical difference. -/
theorem equationsValue {w : Nat → Bool} {y raw result p a : Nat} {x : PinWord} (small : p ≤ 2^255)
    (hx : a<p) (hy : (Canonical.value w y).toNat<p) (read : (decode w x 256).toNat=a)
    (h : decode w (consecutive raw) 256 = ~~~(decode w x 256)+(Canonical.value w y).setWidth 256)
    (k : Canonical.value w result = ~~~((decode w (consecutive raw) 256).setWidth 255) +
      (if w (raw+255) then 0 else BitVec.ofNat 255 p)) :
    (Canonical.value w result).toNat = (a+p-(Canonical.value w y).toNat)%p := by
  let b := (Canonical.value w y).toNat
  let z := decode w (consecutive raw) 256
  have za := congrArg BitVec.toNat h
  change z.toNat = _ at za
  simp only [BitVec.toNat_add,BitVec.toNat_not,BitVec.toNat_setWidth] at za
  rw [read] at za
  change z.toNat = (2^256-1-a+b%2^256)%2^256 at za
  change a < p at hx
  change b < p at hy
  rw [Nat.mod_eq_of_lt (by omega : b<2^256)] at za
  have flag : w (raw+255) = decide (2^255 ≤ z.toNat) := by
    have top := BitVec.msb_eq_decide z
    rw [BitVec.msb_eq_getLsbD_last] at top
    change (decode w (consecutive raw) 256).getLsbD 255 = _ at top
    simpa only [decode_bit _ _ (by decide : 255<256),consecutive,parity,Bool.xor_false] using top
  rw [flag] at k
  have out := congrArg BitVec.toNat k
  change (Canonical.value w result).toNat =
    (~~~(z.setWidth 255) + (if decide (2^255 ≤ z.toNat) then 0 else BitVec.ofNat 255 p)).toNat at out
  change (Canonical.value w result).toNat = (a+p-b)%p
  by_cases ord : b ≤ a
  · have zv : z.toNat = 2^256-1-a+b := za.trans (Nat.mod_eq_of_lt (by omega))
    have high : 2^255 ≤ z.toNat := by omega
    simp only [high,decide_true,ite_true] at out
    rw [BitVec.toNat_add,BitVec.toNat_not,BitVec.toNat_setWidth] at out
    change _ = ((2^255-1-z.toNat%2^255+0)%2^255) at out
    rw [show a+p-b = a-b+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a-b<p)]
    omega
  · have large : 2^256 ≤ 2^256-1-a+b := by omega
    rw [Nat.mod_eq_sub_mod large,Nat.mod_eq_of_lt (by omega)] at za
    have high : ¬ 2^255 ≤ z.toNat := by omega
    simp only [high,decide_false,Bool.false_eq_true,ite_false,BitVec.toNat_add,BitVec.toNat_not,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat] at out
    rw [Nat.mod_eq_of_lt (by omega : a+p-b<p)]
    omega

theorem soundWith {body : ChipBody} {w : Nat → Bool} (one : w 0 = true) (sat : body.LocalHolds w)
    {e y raw result p a : Nat} {x : PinWord} (cert : checkWith body e x y raw result p) (small : p ≤ 2^255)
    (hx : a < p) (hy : (Canonical.value w y).toNat < p) (read : (decode w x 256).toNat=a) :
    (Canonical.value w result).toNat = (a+p-(Canonical.value w y).toNat)%p := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp cert
  have h := (addEquations_iff (by decide) ..).mp (checkAdder_sound first sat one)
  have k := (addEquations_iff (by decide) ..).mp (checkAdder_sound second sat one)
  rw [decodeComplement one,decodePadded] at h
  rw [decodeComplement one,low raw,correction one] at k
  exact equationsValue small hx hy read h k

theorem sound {body : ChipBody} {w : Nat → Bool} (one : w 0 = true) (sat : body.LocalHolds w)
    {e x y raw result p : Nat} (cert : check body e x y raw result p) (small : p ≤ 2^255)
    (hx : (Canonical.value w x).toNat < p) (hy : (Canonical.value w y).toNat < p) :
    (Canonical.value w result).toNat = ((Canonical.value w x).toNat+p-(Canonical.value w y).toNat)%p := by
  apply soundWith one sat cert small hx hy
  rw [decodePadded,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  rfl

end Ironwood.R1CS.Circuit.JoinSplit.FieldSub
