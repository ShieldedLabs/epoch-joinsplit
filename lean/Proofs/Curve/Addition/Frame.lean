import Proofs.Curve.Addition.Controls
import Proofs.Arithmetic.Field.Subtract
import Proofs.Curve.Addition.Formula

namespace Ironwood.R1CS.Circuit.JoinSplit.PointFrame
open PackedAdder PointSelectors
open RecoveryJoinSplit (baseModulus)
open RecoveryJoinSplit.PointAddition (F)
set_option maxRecDepth 8192

def wordMux (b : ChipBody) (e : Nat) (ctrl : List Nat) (x y result : Nat) : Bool :=
  (List.range 255).all fun k => mux b (e+k) (result+k) ctrl [x+k] [y+k]

theorem wordMux_sound {b : ChipBody} {w : Nat → Bool} {e ctrl x y result}
    (sat : b.LocalHolds w) (cert : wordMux b e ctrl x y result) :
    Canonical.value w result = if parity w ctrl then Canonical.value w y else Canonical.value w x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h := mux_sound b sat (List.all_eq_true.mp cert k (List.mem_range.mpr hk))
  simp only [parity,Bool.xor_false] at h
  cases d : parity w ctrl <;> simp [d,Canonical.value,decode_bit _ _ hk,consecutive,parity] at h ⊢ <;> exact h

def equalWhen (b : ChipBody) (e guard x y : Nat) : Bool :=
  (List.range 255).all fun k => gateAt b (e+k) [guard] [x+k,y+k] []

theorem equalWhen_sound {b : ChipBody} {w : Nat → Bool} {e guard x y}
    (sat : b.LocalHolds w) (cert : equalWhen b e guard x y) (enabled : w guard = true) :
    Canonical.value w x = Canonical.value w y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h := gateAt_sound (List.all_eq_true.mp cert k (List.mem_range.mpr hk)) sat
  simp only [parity,Bool.xor_false,enabled,Bool.true_and] at h
  simp only [Canonical.value,decode_bit _ _ hk,consecutive,parity,Bool.xor_false]
  revert h
  cases w (x+k) <;> cases w (y+k) <;> decide

/-- Sparse constraints for the numerator, denominator and the enabled slope check. -/
def slopeGates (b : ChipBody) (c : Controls) : Bool :=
  FieldSub.check b 1784 766 256 3060 3316 baseModulus &&
  FieldAdd.check b 2295 1021 1021 3571 3827 4084 baseModulus &&
  FieldAdd.check b 3063 1021 4084 4339 4595 4852 baseModulus &&
  wordMux b 3831 c.sameX.output 3316 4852 5107 &&
  FieldSub.check b 4086 511 1 5362 5618 baseModulus &&
  FieldAdd.check b 4597 256 256 5873 6129 6386 baseModulus &&
  wordMux b 5365 c.sameX.output 5618 6386 6641 &&
  Canonical.check b 5620 6896 7151 baseModulus &&
  equalWhen b 5877 c.activePin 7407 5107

/-- Four field subtractions produce the coordinate buses used by the final selectors. -/
def formulaGates (b : ChipBody) (t : Tail) : Bool :=
  FieldSub.check b 6132 7662 1 7917 8173 baseModulus &&
  FieldSub.check b 6643 8173 511 8428 8684 baseModulus &&
  FieldSub.check b 7154 1 8684 8939 9195 baseModulus &&
  FieldSub.check b 7665 9450 256 9705 9961 baseModulus &&
  t.formulaBits == Array.ofFn (fun k : Fin 510 =>
    if k.val < 255 then #[8684+k.val] else #[9961+(k.val-255)])

def Reads (w : Nat → Bool) (pin : Nat) (v : F) : Prop := (Canonical.value w pin).toNat = v.val

private theorem ltMod (v : F) : v.val < baseModulus := v.isLt

theorem add {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {e x y s d r} (ok : FieldAdd.check b e x y s d r baseModulus)
    {a z : F} (hx : Reads w x a) (hy : Reads w y z) : Reads w r (a+z) := by
  unfold Reads at *
  change _ = (a.val+z.val)%baseModulus
  simpa only [hx,hy] using FieldAdd.sound sat one (by decide) ok (hx.trans_lt (ltMod a)) (hy.trans_lt (ltMod z))

theorem sub {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {e x y raw r} (ok : FieldSub.check b e x y raw r baseModulus)
    {a z : F} (hx : Reads w x a) (hy : Reads w y z) : Reads w r (a-z) := by
  unfold Reads at *
  have eqn := FieldSub.sound one sat ok (by decide) (hx.trans_lt (ltMod a)) (hy.trans_lt (ltMod z))
  rw [hx,hy] at eqn
  exact eqn.trans (by change _ = ((baseModulus-z.val+a.val)%baseModulus); congr 1; have := ltMod z; omega)

theorem same {w : Nat → Bool} {x y} {a z : F} (hx : Reads w x a) (hy : Reads w y z) :
    coordinateWord w x = coordinateWord w y ↔ a = z := by
  change Canonical.value w x = Canonical.value w y ↔ _
  rw [← BitVec.toNat_inj,hx,hy]
  exact Fin.val_inj

theorem zero {w : Nat → Bool} {x} {a : F} (hx : Reads w x a) :
    coordinateWord w x = 0 ↔ a = 0 := by
  change Canonical.value w x = 0 ↔ _
  rw [← BitVec.toNat_inj,hx]
  exact Fin.val_inj (a := (a : RecoveryJoinSplit.Base)) (b := 0)

theorem select {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w)
    {e ctrl x y r} (cert : wordMux b e ctrl x y r) {a z : F} (hx : Reads w x a) (hy : Reads w y z) :
    Reads w r (if parity w ctrl then z else a) := by
  unfold Reads
  rw [wordMux_sound sat cert]
  cases parity w ctrl <;> assumption

structure InputPoints (w : Nat → Bool) (a b : F × F) : Prop where
  x : Reads w 1 a.1
  y : Reads w 256 a.2
  u : Reads w 511 b.1
  v : Reads w 766 b.2

structure Inputs (w : Nat → Bool) (a b : F × F) : Prop extends InputPoints w a b where
  squareX : Reads w 1021 (a.1*a.1)

structure Branches (w : Nat → Bool) (c : Controls) (t : Tail) (a b : F × F) : Prop where
  left : parity w t.leftIdentity.toList = decide (a = (0,0))
  right : parity w t.rightIdentity.toList = decide (b = (0,0))
  sameX : parity w c.sameX.output = decide (a.1 = b.1)
  vertical : parity w t.vertical.toList = decide (RecoveryJoinSplit.PointAddition.vertical a b)
  active : w c.activePin = decide (a ≠ (0,0) ∧ b ≠ (0,0) ∧ ¬ RecoveryJoinSplit.PointAddition.vertical a b)

private theorem decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q :=
  Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)

theorem branches {w c t a b} (controls : Controls.Conditions w t c) (input : Inputs w a b) :
    Branches w c t a b := by
  have left := controls.leftZero
  have right := controls.rightZero
  have sameLeft : (coordinateWord w 1 = 0 ∧ coordinateWord w 256 = 0) ↔ a = (0,0) :=
    ((zero input.x).and (zero input.y)).trans ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  have left := left.trans (decide_congr sameLeft)
  have sameRight : (coordinateWord w 511 = 0 ∧ coordinateWord w 766 = 0) ↔ b = (0,0) :=
    ((zero input.u).and (zero input.v)).trans ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  have right := right.trans (decide_congr sameRight)
  have sameX := controls.sameX
  have sameX := sameX.trans (decide_congr (same input.x input.u))
  have v := controls.vertical
  have sameVertical : _ ↔ RecoveryJoinSplit.PointAddition.vertical a b :=
    (same input.x input.u).and (((same input.y input.v).and (not_congr (zero input.y))).not)
  have v := v.trans (decide_congr sameVertical)
  exact ⟨left,right,sameX,v,by rw [controls.active,left,right,v]; simp only [Bool.decide_and,decide_not,Bool.and_assoc]⟩

open RecoveryJoinSplit.PointAddition (numerator denominator slopeCheck)

/-- The local gates recover both operands of the slope equation, range-check the slope,
and impose the equation on all branches where the group law uses it. -/
theorem slope {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0 = true)
    {c t a b} (ctl : Branches w c t a b) (input : Inputs w a b)
    (cert : slopeGates body c) :
    Reads w 5107 (numerator a b) ∧ Reads w 6641 (denominator a b) ∧
    (Canonical.value w 6896).toNat < baseModulus ∧
    (∀ s : F, Reads w 7407 (s*denominator a b) → slopeCheck a b s) := by
  simp only [slopeGates,Bool.and_eq_true,and_assoc] at cert
  obtain ⟨vy,twice,triple,num,ux,yy,den,range,guard⟩ := cert
  have num' := select sat num (sub sat one vy input.v input.y)
    (add sat one triple input.squareX (add sat one twice input.squareX input.squareX))
  have den' := select sat den (sub sat one ux input.u input.x) (add sat one yy input.y input.y)
  rw [ctl.sameX] at num' den'
  simp only [decide_eq_true_eq] at num' den'
  refine ⟨num',den',Canonical.sound sat one (by decide) range,?_⟩
  intro s prod left right nonvertical
  have enabled : w c.activePin = true := ctl.active.trans (decide_eq_true ⟨left,right,nonvertical⟩)
  have eqn := equalWhen_sound sat guard enabled
  apply Fin.ext
  exact prod.symm.trans ((congrArg BitVec.toNat eqn).trans num')

def coordBit (a : F × F) (k : Fin 510) : Bool :=
  if k.val < 255 then a.1.val.testBit k.val else a.2.val.testBit (k.val-255)

theorem readBit {w : Nat → Bool} {pin i : Nat} {a : F} (h : Reads w pin a) (bound : i<255) :
    w (pin+i) = a.val.testBit i := by
  rw [← h,BitVec.testBit_toNat]
  simp [Canonical.value,decode_bit _ _ bound,consecutive,parity]

theorem pairBits {w : Nat → Bool} {pin : Nat} {a : F × F}
    (x : Reads w pin a.1) (y : Reads w (pin+255) a.2) (k : Fin 510) :
    w (pin+k.val) = coordBit a k := by
  unfold coordBit
  split
  · exact readBit x (by assumption)
  · rename_i hi
    have ki := k.isLt
    rw [show pin+k.val = pin+255+(k.val-255) by omega]
    exact readBit y (by omega)

/-- Equations provided by the two multiply calls and the square call, on the
actual values seen by the parent frame. -/
structure Products (w : Nat → Bool) (s : F) : Prop where
  slopeProduct : ∀ d, Reads w 6641 d → Reads w 7407 (s*d)
  square : Reads w 7662 (s*s)
  xDifferenceProduct : ∀ d, Reads w 9195 d → Reads w 9450 (s*d)

open RecoveryJoinSplit.PointAddition (coordinates formula result)

/-- Every returned bit of a satisfying validated-addition frame represents
the specified complete group sum, given its input ABI and three child results. -/
theorem sound {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0 = true)
    {c t out} (controlGates : Controls.check c body t) (tailGates : Tail.check t body out)
    (slopeChecked : slopeGates body c) (formulaChecked : formulaGates body t)
    {p q : RecoveryJoinSplit.Point} (hp : p.onCurve) (hq : q.onCurve)
    (input : Inputs w (coordinates p) (coordinates q)) (products : ∀ s, Reads w 6896 s → Products w s)
    (k : Fin 510) :
    parity w (out[k.val]?.getD #[]).toList =
    (if k.val < 255 then (coordinates (p.add q)).1.val.testBit k.val
     else (coordinates (p.add q)).2.val.testBit (k.val-255)) := by
  let a := coordinates p
  let b := coordinates q
  have ctl := branches (Controls.sound one sat controlGates) input
  obtain ⟨_,den,range,checked⟩ := slope sat one ctl input slopeChecked
  let s : F := (⟨_,range⟩ : RecoveryJoinSplit.Base)
  have pr := products s rfl
  have law := RecoveryJoinSplit.PointAddition.correct p q hp hq s (checked s (pr.slopeProduct _ den))
  change result a b s = _ at law
  simp only [formulaGates,Bool.and_eq_true,beq_iff_eq,and_assoc] at formulaChecked
  obtain ⟨sx,su,xrx,py,fs⟩ := formulaChecked
  have rx := sub sat one su (sub sat one sx pr.square input.x) input.u
  have ry := sub sat one py (pr.xDifferenceProduct _ (sub sat one xrx input.x rx)) input.y
  have fb : parity w (t.formulaBit k.val) = coordBit (formula a b s) k := by
    simp only [Tail.formulaBit,fs,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some]
    by_cases hi : k.val<255
    · simpa [hi,coordBit,formula,a,b,parity] using readBit rx hi
    · have ki := k.isLt
      simpa [hi,coordBit,formula,a,b,parity] using readBit ry (show k.val-255<255 by omega)
  change _ = coordBit (coordinates (p.add q)) k
  rw [← law,Tail.sound tailGates sat k,fb,ctl.left,ctl.right,ctl.vertical]
  have bitsL := pairBits (a := a) input.x input.y k
  have bitsR := pairBits (a := b) input.u input.v k
  rw [bitsL,bitsR]
  change (if decide (a=(0,0)) then _ else if decide (b=(0,0)) then _ else
    if decide (RecoveryJoinSplit.PointAddition.vertical a b) then _ else _) = _
  simp only [result,decide_eq_true_eq,apply_ite (fun v => coordBit v k)]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [coordBit]

end Ironwood.R1CS.Circuit.JoinSplit.PointFrame
