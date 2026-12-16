import Proofs.Curve.VariableBase.Contract
import Proofs.Arithmetic.Field.Subtract

/-! The eight-entry signed variable-base lookup, including the modular
negation of the selected y-coordinate. Both split implementations use it. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Digit
open PackedAdder PointSelectors PointFrame PositionalPorts PoseidonProof
open RecoveryJoinSplit (baseModulus)
local instance : NeZero baseModulus := ⟨by decide⟩
attribute [local irreducible] Canonical.value
set_option maxRecDepth 8192

def layer (b : ChipBody) (gate pairs src dst : Nat) (ctrl : List Nat) :=
  (List.range pairs).all fun j => (List.range 765).all fun k =>
    mux b (gate+765*j+k) (dst+765*j+k) ctrl [src+765*(2*j)+k] [src+765*(2*j+1)+k]

private theorem layerBit {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w)
    {gate pairs src dst ctrl} (checked : layer b gate pairs src dst ctrl)
    {j k : Nat} (inside : j<pairs) (bit : k<765) :
    w (dst+765*j+k) = w (src+765*(2*j+(parity w ctrl).toNat)+k) := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp checked j (List.mem_range.mpr inside)) k (List.mem_range.mpr bit)
  have h := mux_sound b sat c
  cases eqn : parity w ctrl <;> simpa [eqn,parity] using h

def selector (b : ChipBody) := layer b 0 4 5 6125 [0,2,3] && layer b 3060 2 6125 9185 [0,2,4] &&
  layer b 4590 1 9185 10715 [0,1,2]

def index (w : Nat → Bool) : Fin 8 :=
  let v := fun xs => (parity w xs).toNat
  ⟨2*(2*v [0,1,2]+v [0,2,4])+v [0,2,3],by
    have bound (xs : List Nat) : v xs ≤ 1 := Bool.toNat_le _
    have := bound [0,1,2];have := bound [0,2,4];have := bound [0,2,3];omega⟩

theorem selected {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (checked : selector b)
    {k : Nat} (bit : k<765) : w (10715+k) = w (5+765*(index w).val+k) := by
  obtain ⟨⟨a,b⟩,c⟩ := (by simpa only [selector,Bool.and_eq_true] using checked)
  let t := fun xs => (parity w xs).toNat
  have lim (xs : List Nat) : t xs ≤ 1 := Bool.toNat_le _
  have r₃ := layerBit sat c (j:=0) (by decide) bit
  have r₂ := layerBit sat b (j:=t [0,1,2]) (by have := lim [0,1,2];omega) bit
  have r₁ := layerBit sat a (j:=2*t [0,1,2]+t [0,2,4]) (by have := lim [0,1,2];have := lim [0,2,4];omega) bit
  simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at r₃
  exact r₃.trans (r₂.trans r₁)

def negation (b : ChipBody) (e src raw out : Nat) :=
  FieldSub.checkWith b e (literal 0) src raw out baseModulus

theorem negation_sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true)
    {e src raw out} (checked : negation b e src raw out) {y : F} (read : Reads w src y) :
    Reads w out (-y) := by
  have h := FieldSub.soundWith one sat checked (by decide) (a:=0) (by decide) (read.trans_lt y.isLt)
    (by rw [decodeLiteral one];rfl)
  rw [read] at h
  exact h.trans (by change _ = (baseModulus-y.val)%baseModulus; rfl)

def declared (out : Bus) :=
  out == Array.ofFn (fun i : Fin 765 =>
    if i.val<255 then #[10715+i.val] else if i.val<510 then #[11991+(i.val-255)] else #[10715+i.val])

def check (b : ChipBody) (out : Bus) := selector b && negation b 5355 10970 11480 11736 &&
    wordMux b 5866 [2] 11736 10970 11991 && declared out

/-- The caller supplies eight canonical y-coordinates. The x-coordinate
and the third field word are copied verbatim from the same selected entry. -/
theorem sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true)
    {out : Bus} (cert : check b out) {y : F} (input : Reads w (5+765*(index w).val+255) y) (k : Fin 765) :
    parity w (out[k.val]?.getD #[]).toList =
    if k.val<255 then w (5+765*(index w).val+k.val) else
      if k.val<510 then (if w 2 then y else -y).val.testBit (k.val-255)
      else w (5+765*(index w).val+k.val) := by
  simp only [check,Bool.and_eq_true,declared,beq_iff_eq,and_assoc] at cert
  obtain ⟨sel,neg,muxGate,rfl⟩ := cert
  have ry : Reads w 10970 y := readsOfBits fun i hi => by
    have h := selected sat sel (k:=255+i) (by omega)
    rw [show 5+765*(index w).val+(255+i)=5+765*(index w).val+255+i by omega] at h
    rw [show 10970+i=10715+(255+i) by omega]
    exact h.trans (readBit input hi)
  have signed := select sat muxGate (negation_sound sat one neg ry) ry
  simp only [parity,Bool.xor_false] at signed
  simp only [Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some]
  by_cases lo : k.val<255
  · simpa [lo,parity] using selected sat sel k.isLt
  by_cases mid : k.val<510
  · simpa [lo,mid,parity] using readBit signed (i:=k.val-255) (by omega)
  · simpa [lo,mid,parity] using selected sat sel k.isLt

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Digit
