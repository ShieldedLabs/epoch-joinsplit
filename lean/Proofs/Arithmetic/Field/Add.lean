import Proofs.Arithmetic.Field.Canonical
import Proofs.Compiler.Wiring.Copies

/-! The Pallas field addition used by the Recovery nullifier computes a full
sum, adds a modulus-dependent bias, then selects the canonical result. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.FieldAdd
open PackedAdder

/-- The two full additions consume 256 and 257 consecutive gates. The following
255 gates select the low bits of the appropriate sum. -/
def checkWith (b : ChipBody) (e x : Nat) (y : PinWord) (s d result p : Nat) : Bool :=
  checkAdder 255 b e (padded x 255) y (consecutive s) &&
  checkAdder 256 b (e+256) (padded s 256) (literal (2^256-p)) (consecutive d) &&
  (List.range 255).all fun k => gateAt b (e+513+k) [d+256] [s+k,d+k] [result+k,s+k]

def check (b : ChipBody) (e x y s d result p : Nat) := checkWith b e x (padded y 255) s d result p

def locate (b : ChipBody) (x y result p : Nat) : Option Nat := Id.run do
  let s := result-513
  for e in [:64*b.packets] do
    if let #[_,_,u] := b.localB.pins e then
      if u == s && check b e x y s (s+256) result p then return some e
  return none

private theorem mux {b : ChipBody} {e x s d r p : Nat} {y : PinWord} {w : Nat → Bool}
    (sat : b.LocalHolds w) (ok : checkWith b e x y s d r p) :
    Canonical.value w r = (if w (d+256) then (decode w (consecutive d) 257).setWidth 255
      else (decode w (consecutive s) 256).setWidth 255) := by
  have gates := (Bool.and_eq_true_iff.mp ok).2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := gateAt_sound (List.all_eq_true.mp gates i (List.mem_range.mpr hi)) sat
  simp only [parity,Bool.xor_false] at h
  change (decode w (consecutive r) 255).getLsbD i = _
  rw [decode_bit _ _ hi]
  cases flag : w (d+256) <;> simp only [Bool.false_eq_true,↓reduceIte,BitVec.getLsbD_setWidth,
    hi,decide_true,Bool.true_and,decode_bit _ _ (show i < 257 by omega),
    decode_bit _ _ (show i < 256 by omega),consecutive,parity,Bool.xor_false] <;>
    revert h <;> cases w (r+i) <;> cases w (s+i) <;> cases w (d+i) <;> simp [flag]

/-- Exact field addition for arbitrary satisfying assignments, assuming only that
the two operands are canonical. The result is a canonical representative. -/
theorem soundWith {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {e x s d r p n : Nat} {y : PinWord} (small : p ≤ 2^255) (ok : checkWith b e x y s d r p)
    (hx : (Canonical.value w x).toNat < p) (hy : n < p) (rhs : (decode w y 256).toNat = n) :
    (Canonical.value w r).toNat = ((Canonical.value w x).toNat + n) % p := by
  obtain ⟨⟨first,second⟩,_⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  have a := (addEquations_iff (by decide) ..).mp (checkAdder_sound first sat one)
  have b' := (addEquations_iff (by decide) ..).mp (checkAdder_sound second sat one)
  rw [decodePadded] at a
  rw [decodePadded,decodeLiteral one] at b'
  let old := (Canonical.value w x).toNat + n
  let sum := decode w (consecutive s) 256
  let biased := decode w (consecutive d) 257
  have exactSum : sum.toNat = old := by
    have nat := congrArg BitVec.toNat a
    change sum.toNat = _ at nat
    simp only [BitVec.toNat_add,BitVec.toNat_setWidth,rhs] at nat
    change sum.toNat = ((Canonical.value w x).toNat % 2^256 + n) % 2^256 at nat
    rwa [Nat.mod_eq_of_lt (show (Canonical.value w x).toNat < 2^256 by omega),
      Nat.mod_eq_of_lt (by omega)] at nat
  have exactBias : biased.toNat = old+(2^256-p) := by
    have nat := congrArg BitVec.toNat b'
    change biased.toNat = (sum.setWidth 257 + BitVec.ofNat 257 (2^256-p)).toNat at nat
    simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat,exactSum] at nat
    dsimp only [old] at nat ⊢
    rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nat
  have flag : w (d+256) = decide (p ≤ old) := by
    have msb := BitVec.msb_eq_decide biased
    rw [BitVec.msb_eq_getLsbD_last] at msb
    change (decode w (consecutive d) 257).getLsbD 256 = decide (2^256 ≤ biased.toNat) at msb
    rw [decode_bit _ _ (by decide),exactBias] at msb
    simpa only [consecutive,parity,Bool.xor_false,show (2^256 ≤ old+(2^256-p)) ↔ (p ≤ old) by omega] using msb
  rw [mux sat ok,flag]
  change (if decide (p ≤ old) then biased.setWidth 255 else sum.setWidth 255).toNat = old % p
  by_cases hp : p ≤ old
  · simp only [hp,decide_true,↓reduceIte,BitVec.toNat_setWidth,exactBias]
    rw [Nat.mod_eq_sub_mod hp,Nat.mod_eq_of_lt (show old-p < p by dsimp [old] at *; omega)]
    have h : old + (2^256-p) = (old-p) + 2^255*2 := by omega
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by dsimp [old] at *; omega)]
  · simp only [hp,decide_false,Bool.false_eq_true,↓reduceIte,BitVec.toNat_setWidth,exactSum]
    rw [Nat.mod_eq_of_lt (show old < 2^255 by omega),Nat.mod_eq_of_lt (by omega)]

theorem sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {e x y s d r p : Nat} (small : p ≤ 2^255) (ok : check b e x y s d r p)
    (hx : (Canonical.value w x).toNat < p) (hy : (Canonical.value w y).toNat < p) :
    (Canonical.value w r).toNat = ((Canonical.value w x).toNat + (Canonical.value w y).toNat) % p := by
  apply soundWith sat one small ok hx hy
  rw [decodePadded,BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (show (Canonical.value w y).toNat < 2^256 by omega)

theorem soundLiteral {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {e x y s d r p : Nat} (small : p ≤ 2^255) (ok : checkWith b e x (literal y) s d r p)
    (hx : (Canonical.value w x).toNat < p) (hy : y < p) :
    (Canonical.value w r).toNat = ((Canonical.value w x).toNat + y) % p := by
  apply soundWith sat one small ok hx hy
  rw [decodeLiteral one,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- The addition inside an active input frame relates its decoded operands and
result under global satisfaction of the selected circuit. -/
theorem placed {C : ChipCircuit} {g : ChipGroup} {i e x y s d r : Nat}
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : g ∈ C.groups.toList) (active : i < g.invocations)
    (ok : check g.body e x y s d r RecoveryJoinSplit.baseModulus)
    (left right : RecoveryJoinSplit.Base)
    (a : (Canonical.value (g.pinVal W i) x).toNat = left.val)
    (b : (Canonical.value (g.pinVal W i) y).toNat = right.val) :
    (Canonical.value (g.pinVal W i) r).toNat = (left+right).val := by
  have h := sound (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 (by decide) ok
    (by rw [a]; exact left.isLt) (by rw [b]; exact right.isLt)
  rwa [a,b] at h

/-- One 255-bit coordinate in a particular compiled frame invocation. -/
structure Coordinate where
  group : ChipGroup
  invocation : Nat
  start : Nat

def Coordinate.ref (bus : Coordinate) (k : Nat) := bus.group.pinRef bus.invocation (bus.start+k)

def Coordinate.read {n : Nat} (bus : Coordinate) (w : Witness n) :=
  Canonical.value (bus.group.pinVal w bus.invocation) bus.start

def copied (C : ChipCircuit) (lane : BitRef → BitRef → CopyLane) (a b : Coordinate) : Bool :=
  (List.finRange 255).all fun k => (lane (a.ref k) (b.ref k)).binds C (a.ref k) (b.ref k)

theorem copied_sound {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {lane a b} (h : copied C lane a b) : a.read W = b.read W := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have pair := CopyLane.binds_sound sat (List.all_eq_true.mp h ⟨k,hk⟩ (List.mem_finRange _))
  simpa only [Coordinate.read,Canonical.value,decode_bit _ _ hk,consecutive,parity,Bool.xor_false,
    Coordinate.ref,ChipGroup.pinVal] using pair

attribute [local irreducible] Canonical.value

/-- Read operands at the producing note and Poseidon frames and the result at
the consuming fixed-base multiplication. The physical copy equations and both
adders establish precisely the spec's `poseidon + psi` scalar for these values. -/
theorem nullifierScalar {C : ChipCircuit} {g : ChipGroup} {i e x y s d r : Nat}
    {poseidon psi fixedBase : Coordinate} {lane : BitRef → BitRef → CopyLane}
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : g ∈ C.groups.toList) (active : i < g.invocations)
    (ok : check g.body e x y s d r RecoveryJoinSplit.baseModulus)
    (a : copied C lane poseidon ⟨g,i,x⟩) (b : copied C lane psi ⟨g,i,y⟩)
    (result : copied C lane ⟨g,i,r⟩ fixedBase) (h p : RecoveryJoinSplit.Base)
    (hashValue : (poseidon.read W).toNat = h.val) (psiValue : (psi.read W).toNat = p.val) :
    (fixedBase.read W).toNat = (h+p).val := by
  rw [← copied_sound sat result]
  rw [copied_sound sat a] at hashValue
  rw [copied_sound sat b] at psiValue
  exact placed sat layout member active ok h p hashValue psiValue

end Ironwood.R1CS.Circuit.JoinSplit.FieldAdd
