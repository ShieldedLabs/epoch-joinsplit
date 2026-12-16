import Proofs.Curve.VariableBase.Digit
import Proofs.Curve.Addition.DoubleAdd.Calls
import Proofs.Curve.Endomorphism
import Proofs.Curve.ScalarSplit

/-! Chords and endomorphisms in the GLV table use independently wired x and
y coordinates. All claims below address a concrete pair of caller words. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase
open PoseidonProof PointFrame PositionalPorts RecoveryBlake2 PackedAdder
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates)
open RecoveryJoinSplit.PallasGroup (G forget forget_add)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩
attribute [local irreducible] Canonical.value
set_option maxRecDepth 8192

structure Coords where
  x : Nat
  y : Nat
  deriving Inhabited,DecidableEq

def Coords.word (pin : Nat) : Coords := ⟨pin,pin+255⟩

def Coords.Holds (s : Coords) (w : Nat → Bool) (p : G) :=
  Reads w s.x (coordinates (forget p)).1 ∧ Reads w s.y (coordinates (forget p)).2

theorem Coords.consecutive {w pin p} : (Coords.word pin).Holds w p ↔ PointAt w pin (forget p) :=
  ⟨fun h i => pairBits h.1 h.2 i,fun h => h.reads⟩

theorem coordsNeg (p : G) : coordinates (forget (-p))=((coordinates (forget p)).1,-(coordinates (forget p)).2) := by
  cases p with
  | zero => change ((0:F),0)=(0,-0);rw [neg_zero]
  | some x y h =>
    change (x,RecoveryJoinSplit.PallasGroup.curve.negY x y)=(x,-y)
    simp [RecoveryJoinSplit.PallasGroup.curve,WeierstrassCurve.Affine.negY]

def negated (s : Coords) (negY : Nat) : Coords := ⟨s.x,negY⟩

theorem negate {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true)
    {s : Coords} {e raw dst} (neg : Digit.negation b e s.y raw dst) {p : G} (read : s.Holds w p) :
    (negated s dst).Holds w (-p) := by
  unfold Coords.Holds
  rw [coordsNeg]
  exact ⟨read.1,Digit.negation_sound sat one neg read.2⟩

def zetaCall (src dst : Nat) : FieldCall :=
  ⟨.mul,fun i => if i=0 then .literal (zeta:F) else .pin src,dst⟩

theorem imageCoords (p : G) :
    coordinates (forget (image p))=((zeta:F)*(coordinates (forget p)).1,(coordinates (forget p)).2) := by
  rw [image,RecoveryJoinSplit.PallasGroup.forget_lift]
  cases p with
  | zero => exact (Prod.ext (mul_zero _).symm rfl)
  | some x y h => rfl

theorem endo {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList) {ix g inv dst} {s : Coords}
    (field : FieldWitness C ix g inv (zetaCall s.x dst)) {p : G} (read : s.Holds (g.pinVal W inv) p) :
    (Coords.mk dst s.y).Holds (g.pinVal W inv) (image p) := by
  let w := g.pinVal W inv
  have eqn := field.value sat layout (show 0<1 by decide)
  change natAt w dst=((((zeta:F).val:Nat):F)*(natAt w s.x:F)).val at eqn
  have xr : natAt w s.x=(coordinates (forget p)).1.val := read.1
  rw [xr,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at eqn
  unfold Coords.Holds
  rw [imageCoords]
  exact ⟨eqn,read.2⟩

theorem wordCopy {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    {ix a off pin} (valid : ChildUse.check a C ix) (link : block a off pin 255)
    (len : off+255≤a.site.args.size) {v : F} (read : Reads (a.parent.pinVal W a.parentIndex) pin v) :
    Reads (a.child.pinVal W a.childIndex) (1+off) v :=
  readsOfBits fun i hi => (blockBit sat valid link len ⟨i,hi⟩).trans (readBit read hi)

def chordCall {C : ChipCircuit} (ix fx : PortIndex) (f : ChordFamily C) (mul : CertifiedArithmetic C .mul)
    (sq : CertifiedArithmetic C .square) (inline : Option (ChordFrame.InlineSquare f.member.group.body f.l))
    (fields : Array ChildUse) (g : ChipGroup) (inv : Nat) (l r : Coords) (raw : ChildUse) :
    Option (PLift (Global C fun W => ∀ p q : G, l.Holds (g.pinVal W inv) p → r.Holds (g.pinVal W inv) q →
      PointAt (g.pinVal W inv) raw.site.retPin (forget (p+q)))) := do
  let a := {raw with parent:=g,parentIndex:=inv,child:=f.member.group,definition:=f.chip}
  let op ← ChordFrame.invocation? fx f.member.group a.childIndex f.l fields mul sq inline
  if h : a.check C ix ∧ a.site.args.size=1020 ∧ a.site.retBits=510 ∧
      block a 0 l.x 255 ∧ block a 255 l.y 255 ∧ block a 510 r.x 255 ∧ block a 765 r.y 255 ∧
      a.childIndex < f.member.group.invocations then
    return ⟨by
      intro pub W sat layout p q lp rp k
      obtain ⟨valid,size,ret,lx,ly,rx,ry,active⟩ := h
      let h := fun {off pin : Nat} (slot : block a off pin 255) (n : off+255≤a.site.args.size) =>
        @wordCopy C pub W sat ix a off pin valid slot n
      have input : InputPoints (a.child.pinVal W a.childIndex) (coordinates (forget p)) (coordinates (forget q)) :=
        ⟨h lx (by omega) lp.1,h ly (by omega) lp.2,h rx (by omega) rp.1,h ry (by omega) rp.2⟩
      have value := ChordFrame.placed sat layout f.member.member active op f.controls f.slope f.formula
        (RecoveryJoinSplit.PallasGroup.forget_onCurve p) (RecoveryJoinSplit.PallasGroup.forget_onCurve q) input k
      have lane := arithmeticReturn sat valid (i:=k.val) (by rw [ret];exact k.isLt)
      rw [ChildUse.result,evalForm] at lane
      rw [forget_add]
      exact lane.trans value⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase
