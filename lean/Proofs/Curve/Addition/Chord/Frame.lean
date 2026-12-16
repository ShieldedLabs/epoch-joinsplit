import Proofs.Curve.Addition.Chord.Formula

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PointFrame (InputPoints Reads coordBit)
open PackedAdder PointSelectors
open RecoveryJoinSplit (baseModulus Point)
open RecoveryJoinSplit.PointAddition (F coordinates formula)
open ResidueMajority (inv eval_inv)
set_option maxRecDepth 8192

/-- The tuned circuit embeds the square in the chord. Both implementations
use the same four field subtractions and three selectors following it. -/
structure FormulaLayout where
  square : Nat
  start : Nat
  gate : Nat

def FormulaLayout.formulaPin (l : FormulaLayout) (k : Nat) :=
  if k < 255 then l.start+767+k else l.start+2044+(k-255)

def FormulaLayout.checkBit (l : FormulaLayout) (c : Controls) (b : ChipBody) (k : Nat) : Bool :=
  mux b (l.gate+2044+k) (l.start+2299+k) (inv c.equalX.output) [] [l.formulaPin k] &&
  mux b (l.gate+2554+k) (l.start+2809+k) (inv c.rightY.output) [1+k] [l.start+2299+k] &&
  mux b (l.gate+3064+k) (l.start+3319+k) (inv c.leftY.output) [511+k] [l.start+2809+k]

def FormulaLayout.check (l : FormulaLayout) (c : Controls) (b : ChipBody) (out : Bus) : Bool :=
  FieldSub.check b l.gate l.square 1 l.start (l.start+256) baseModulus &&
  FieldSub.check b (l.gate+511) (l.start+256) 511 (l.start+511) (l.start+767) baseModulus &&
  FieldSub.check b (l.gate+1022) 1 (l.start+767) (l.start+1022) (l.start+1278) baseModulus &&
  FieldSub.check b (l.gate+1533) (l.start+1533) 256 (l.start+1788) (l.start+2044) baseModulus &&
  out == Array.ofFn (fun k : Fin 510 => #[l.start+3319+k.val]) &&
  (List.range 510).all (l.checkBit c b)

def FormulaLayout.locate (c : Controls) (d : ChipDef) : Option FormulaLayout := do
  let some #[pin] := d.output[0]? | none
  let start := pin-3319
  let square ← d.steps.findSome? fun
    | .addMasked s x _ _ => if s != start then none else do
      let some #[0,u] := x[0]? | none
      return u
    | _ => none
  for e in [:64*d.body.packets] do
    if (d.body.localB.pins e).contains start then
      let l : FormulaLayout := ⟨square,start,e⟩
      if l.check c d.body d.output then return l
  none

structure Products (l : FormulaLayout) (w : Nat → Bool) where
  slopeDen : ∀ s d : F, Reads w 2808 s → Reads w 2553 d → Reads w 3319 (s*d)
  square : ∀ s : F, Reads w 2808 s → Reads w l.square (s*s)
  slopeDiff : ∀ s d : F, Reads w 2808 s → Reads w (l.start+1278) d → Reads w (l.start+1533) (s*d)

/-- Every returned bit of every satisfying chord invocation equals the
specified group sum under its two canonical input points and its products. -/
theorem sound {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0 = true)
    {c : Controls} (controls : c.check body) (slope : slopeGates body c)
    {l : FormulaLayout} {out : Bus} (valid : l.check c body out)
    {p q : Point} (hp : p.onCurve) (hq : q.onCurve)
    (input : InputPoints w (coordinates p) (coordinates q)) (products : Products l w) (k : Fin 510) :
    parity w (out[k.val]?.getD #[]).toList = coordBit (coordinates (p.add q)) k := by
  let a := coordinates p
  let b := coordinates q
  obtain ⟨s,hs,hSum⟩ := slopeSum sat one controls slope hp hq input products.slopeDen
  simp only [FormulaLayout.check,Bool.and_eq_true,and_assoc,beq_iff_eq] at valid
  obtain ⟨sx,xu,xrx,py,rfl,bits⟩ := valid
  have rx := PointFrame.sub sat one xu (PointFrame.sub sat one sx (products.square s hs) input.x) input.u
  have ry := PointFrame.sub sat one py (products.slopeDiff s _ hs (PointFrame.sub sat one xrx input.x rx)) input.y
  have bit : w (l.formulaPin k.val) = coordBit (formula a b s) k := by
    by_cases lo : k.val < 255
    · simpa [FormulaLayout.formulaPin,coordBit,lo,formula,a,b] using PointFrame.readBit rx lo
    · have ki := k.isLt
      simpa [FormulaLayout.formulaPin,coordBit,lo,formula,a,b] using PointFrame.readBit ry (show k.val-255<255 by omega)
  have selectors := List.all_eq_true.mp bits k.val (List.mem_range.mpr k.isLt)
  simp only [FormulaLayout.checkBit,Bool.and_eq_true] at selectors
  obtain ⟨⟨v,r⟩,left⟩ := selectors
  have finite := mux_sound body sat v
  have rhs := mux_sound body sat r
  have lhs := mux_sound body sat left
  have ctl := Controls.sound sat one controls
  have hz (x : Bool) (y z : Bool) : (if !x then y else z) = (if x then z else y) := by cases x <;> rfl
  simp only [eval_inv w one,parity,Bool.xor_false,hz,ctl.equalX,ctl.rightZero,ctl.leftZero,
    decide_eq_true_eq] at finite rhs lhs
  have switch {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x y : Bool) :
      (if P then x else y) = (if Q then x else y) := by by_cases hp : P <;> simp [hp,h.mp,mt h.mpr]
  rw [switch (PointFrame.zero input.y)] at lhs
  rw [switch (PointFrame.zero input.v)] at rhs
  rw [switch (PointFrame.same input.x input.u)] at finite
  have bitsA := PointFrame.pairBits (a := a) input.x input.y k
  have bitsB := PointFrame.pairBits (a := b) input.u input.v k
  simp only [Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some,parity,Bool.xor_false,lhs,rhs,finite,bitsA,bitsB,bit]
  rw [← hSum]
  change (if a.2=0 then coordBit b k else if b.2=0 then coordBit a k else
    if a.1=b.1 then false else coordBit (formula a b s) k) = coordBit (RecoveryJoinSplit.Chord.output a b s) k
  simp only [RecoveryJoinSplit.Chord.output,apply_ite (fun x => coordBit x k)]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [coordBit]

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
