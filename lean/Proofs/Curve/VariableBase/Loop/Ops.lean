import Proofs.Curve.VariableBase.DigitPorts
import Proofs.Curve.VariableBase.Loop.AddCalls
import Proofs.Curve.VariableBase.Split.Ports

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PackedAdder PointFrame PositionalPorts PoseidonProof RecoveryBlake2
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PallasGroup (G lift forget forget_lift forget_add forget_onCurve)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value Coords.Holds

structure Ops (C : ChipCircuit) where
  ix : PortIndex
  fx : PortIndex
  mul : CertifiedArithmetic C .mul
  sq : CertifiedArithmetic C .square
  addition : AdditionFamily C
  doubleAdd : FourAdd.Family C
  digit : Digit.Family C
  split : GroupMember C
  splitDef : ChipDef
  uses : Nat → Array ChildUse
  fields : String → Nat → Array ChildUse

def Ops.atPin {C} (o : Ops C) (inv pin : Nat) := (o.uses inv).find? (·.site.retPin==pin)

def hintGates (b : ChipBody) := Canonical.check b 0 766 1276 baseModulus &&
  Canonical.check b 257 1021 1532 baseModulus && FieldAdd.checkWith b 514 2043 (literal 5) 2298 2554 2811 baseModulus &&
  equalWhen b 1282 0 3066 2811

def hinted {C} (o : Ops C) (g : GroupMember C) (inv : Nat) :
    Option (PLift (Global C fun W => ∃ q : G, PointAt (g.group.pinVal W inv) 766 (forget q))) := do
  let xx ← fieldWitness? o.ix g.group inv (o.uses inv) (squareCall 766 1788) o.sq
  let cube ← fieldWitness? o.ix g.group inv (o.uses inv) (DoubleAddFrame.mulCall 1788 766 2043) o.mul
  let yy ← fieldWitness? o.ix g.group inv (o.uses inv) (squareCall 1021 3066) o.sq
  if h : hintGates g.group.body ∧ inv<g.group.invocations then
    return ⟨by
      intro pub W sat layout
      let w := g.group.pinVal W inv
      have holds := C.frameHolds_of_checkedPlacement layout sat g.member h.2
      have one := sat.1.2.2.1
      obtain ⟨cx,cy,plus,eqn⟩ : Canonical.check g.group.body 0 766 1276 baseModulus ∧
          Canonical.check g.group.body 257 1021 1532 baseModulus ∧
          FieldAdd.checkWith g.group.body 514 2043 (literal 5) 2298 2554 2811 baseModulus ∧
          equalWhen g.group.body 1282 0 3066 2811 := by simpa only [hintGates,Bool.and_eq_true,and_assoc] using h.1
      obtain ⟨x,hx⟩ := DoubleAddFrame.readAtRange holds one cx
      obtain ⟨y,hy⟩ := DoubleAddFrame.readAtRange holds one cy
      have a := DoubleAddFrame.sqRead sat layout xx x hx
      have v := DoubleAddFrame.sqRead sat layout yy y hy
      have t := DoubleAddFrame.mulRead sat layout cube _ _ a hx
      have rhs := FieldAdd.soundLiteral holds one (by decide) plus (t.trans_lt (ZMod.val_lt _)) (by decide)
      change natAt w 2811=(natAt w 2043+5)%baseModulus at rhs
      change natAt w 2043=(x*x*x).val at t
      rw [t] at rhs
      have ok : (Point.affine x y).onCurve := by
        change y*y=x*x*x+5
        apply Fin.ext
        have e := congrArg BitVec.toNat (equalWhen_sound holds eqn one)
        exact v.symm.trans (e.trans rhs)
      refine ⟨lift (.affine x y) ok,?_⟩
      rw [forget_lift]
      exact fun k => pairBits (a:=coordinates (.affine x y)) hx hy k⟩
  else none

/-- Complete addition with an independent caller span for each coordinate.
Both negative endomorphisms and the final parity correction use this ABI. -/
def add {C} (o : Ops C) (g : ChipGroup) (inv : Nat) (l r : Coords) (xx retPin : Nat) :
    Option (PLift (Global C fun W => ∀ p q : G, l.Holds (g.pinVal W inv) p → r.Holds (g.pinVal W inv) q →
      SquareAt (g.pinVal W inv) xx (forget p) → PointAt (g.pinVal W inv) retPin (forget (p+q)))) := do
  let raw ← o.atPin inv retPin
  let f := o.addition
  let a := {raw with parent:=g,parentIndex:=inv,child:=f.member.group,definition:=f.chip}
  let calls ← invocation? o.fx f.member.group a.childIndex (o.fields "pallasAddValidated" a.childIndex) o.mul o.sq
  if h : a.check C o.ix ∧ a.site.args.size=1275 ∧ a.site.retBits=510 ∧
      block a 0 l.x 255 ∧ block a 255 l.y 255 ∧ block a 510 r.x 255 ∧ block a 765 r.y 255 ∧
      block a 1020 xx 255 ∧ a.childIndex<a.child.invocations ∧ a.site.retPin=retPin then
    return ⟨by
      intro pub W sat layout p q lp rp square k
      obtain ⟨link,size,ret,lx,ly,rx,ry,sq,active,pin⟩ := h
      unfold Coords.Holds at lp rp
      have input : Inputs (a.child.pinVal W a.childIndex) (coordinates (forget p)) (coordinates (forget q)) :=
        ⟨⟨wordCopy sat link lx (by omega) lp.1,wordCopy sat link ly (by omega) lp.2,
          wordCopy sat link rx (by omega) rp.1,wordCopy sat link ry (by omega) rp.2⟩,
          readsOfBits fun i hi => (blockBit sat link sq (by omega) ⟨i,hi⟩).trans (square ⟨i,hi⟩)⟩
      have value := PointFrame.placed sat layout f.member.member active calls f.controls f.result f.slope f.formula
        (forget_onCurve p) (forget_onCurve q) input k
      have lane := arithmeticReturn sat link (i:=k.val) (by rw [ret];exact k.isLt)
      rw [pin,ChildUse.result,evalForm] at lane
      rw [forget_add];exact lane.trans value⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
