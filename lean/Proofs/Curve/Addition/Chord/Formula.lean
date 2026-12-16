import Proofs.Curve.Addition.Frame

namespace RecoveryJoinSplit.Chord
open PointAddition
local instance : NeZero baseModulus := ⟨by decide⟩

/-- The chord program uses the finite-input path only when both y-coordinates
are nonzero. At a shared x it requires opposite low y bits. -/
def admissible (a b : F × F) : Prop :=
  a.2 ≠ 0 → b.2 ≠ 0 → a.1 = b.1 → a.2.val.testBit 0 ≠ b.2.val.testBit 0

def slopeEquation (a b : F × F) (s : F) : Prop :=
  a.2 ≠ 0 → b.2 ≠ 0 → a.1 ≠ b.1 → s*(b.1-a.1) = b.2-a.2

def output (a b : F × F) (s : F) : F × F :=
  if a.2=0 then b else if b.2=0 then a else if a.1=b.1 then (0,0) else formula a b s

/-- On all accepted pairs of curve points the chord's three muxes give
complete addition. Equal finite inputs violate the parity constraint. -/
theorem correct (p q : Point) (hp : p.onCurve) (hq : q.onCurve) (s : F)
    (guard : admissible (coordinates p) (coordinates q))
    (slope : slopeEquation (coordinates p) (coordinates q) s) :
    output (coordinates p) (coordinates q) s = coordinates (p.add q) := by
  cases p with
  | identity => cases q <;> simp [coordinates,output,Point.add]
  | affine x y =>
    have hy := PallasGroup.affine_y_ne_zero hp
    cases q with
    | identity =>
      let a := coordinates (Point.affine x y)
      have nz : a.2 ≠ 0 := hy
      change output a (0,0) s = a
      simp only [output,ite_eq_right nz,ite_true]
    | affine u v =>
      have hv := PallasGroup.affine_y_ne_zero hq
      let a : F × F := (x,y)
      let b : F × F := (u,v)
      have ha : a ≠ (0,0) := fun e => hy (congrArg Prod.snd e)
      have hb : b ≠ (0,0) := fun e => hv (congrArg Prod.snd e)
      have vert : vertical a b ↔ x=u := by
        refine ⟨And.left,fun e => ⟨e,?_⟩⟩
        rintro ⟨same,_⟩
        exact guard hy hv e (congrArg (fun z : F => z.val.testBit 0) same)
      have equation : slopeCheck a b s := by
        intro _ _ ordinary
        have dx : (x : F) ≠ u := mt vert.mpr ordinary
        change s*(if (x:F)=u then _ else _) = (if (x:F)=u then _ else _)
        rw [ite_eq_right dx,ite_eq_right dx]
        exact slope hy hv dx
      apply Eq.trans _ (PointAddition.correct _ _ hp hq s equation)
      change output a b s = result a b s
      simp only [output,result,ite_eq_right ha,ite_eq_right hb]
      have ay : a.2 ≠ 0 := hy
      have by' : b.2 ≠ 0 := hv
      rw [ite_eq_right ay,ite_eq_right by']
      by_cases same : a.1=b.1
      · rw [ite_eq_left (vert.mpr same),ite_eq_left same]
      · rw [ite_eq_right (mt vert.mp same),ite_eq_right same]

end RecoveryJoinSplit.Chord

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
set_option maxRecDepth 8192
open PackedAdder PointSelectors
open ResidueMajority (inv eval_inv)

structure Controls where
  leftY : ProductTree
  rightY : ProductTree
  equalX : ProductTree
  finite : Nat
  active : Nat
  atSameX : Nat

def Controls.check (c : Controls) (b : ChipBody) : Bool :=
  c.leftY.checkLeaves b (zeros 256) && c.rightY.checkLeaves b (zeros 766) &&
  c.equalX.checkLeaves b (equal 1 511) &&
  gateAt b 508 (inv c.leftY.output) (inv c.rightY.output) [c.finite] &&
  gateAt b 763 [c.finite] (inv c.equalX.output) [c.active] &&
  gateAt b 764 [c.finite] c.equalX.output [c.atSameX] &&
  gateAt b 765 [c.atSameX] [0,256,766] []

def Controls.locate (b : ChipBody) : Option Controls := do
  return ⟨← ProductTree.locate b 0 (zeros 256),← ProductTree.locate b 254 (zeros 766),
    ← ProductTree.locate b 509 (equal 1 511),← (b.localC.pins 508)[0]?,
    ← (b.localC.pins 763)[0]?,← (b.localC.pins 764)[0]?⟩

structure Conditions (w : Nat → Bool) (c : Controls) : Prop where
  leftZero : parity w c.leftY.output = decide (coordinateWord w 256 = 0)
  rightZero : parity w c.rightY.output = decide (coordinateWord w 766 = 0)
  equalX : parity w c.equalX.output = decide (coordinateWord w 1 = coordinateWord w 511)
  active : w c.active = (!parity w c.leftY.output && !parity w c.rightY.output && !parity w c.equalX.output)
  parityGuard : coordinateWord w 256 ≠ 0 → coordinateWord w 766 ≠ 0 →
    coordinateWord w 1 = coordinateWord w 511 → w 256 ≠ w 766

theorem Controls.sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0 = true)
    {c : Controls} (cert : c.check b) : Conditions w c := by
  simp only [check,Bool.and_eq_true,and_assoc] at cert
  obtain ⟨lhs,rhs,xx,f,a,s,p⟩ := cert
  have l := ProductTree.matches_sound sat lhs
  have r := ProductTree.matches_sound sat rhs
  have x := ProductTree.matches_sound sat xx
  rw [zeros_sound w one] at l r
  rw [equal_sound w one] at x
  have finite := (gateAt_sound f sat).symm
  have active := (gateAt_sound a sat).symm
  have sameX := (gateAt_sound s sat).symm
  have guard := gateAt_sound p sat
  simp only [eval_inv w one,parity,Bool.xor_false,one,Bool.true_xor] at finite active sameX guard
  refine ⟨l,r,x,by rw [active,finite],?_⟩
  intro hy hv same eqn
  have flag : w c.atSameX = true := by
    rw [sameX,finite,l,r,x,decide_eq_false hy,decide_eq_false hv,decide_eq_true same]; rfl
  rw [flag,eqn] at guard
  simp only [Bool.xor_self] at guard
  exact Bool.noConfusion guard

open RecoveryJoinSplit.PointAddition (coordinates F)
open RecoveryJoinSplit (baseModulus)
open PointFrame (InputPoints Reads)

def slopeGates (body : ChipBody) (c : Controls) : Bool :=
  FieldSub.check body 766 766 256 1786 2042 baseModulus &&
  FieldSub.check body 1277 511 1 2297 2553 baseModulus &&
  Canonical.check body 1788 2808 3063 baseModulus &&
  PointFrame.equalWhen body 2045 c.active 3319 2042

/-- Identifies the mathematical chord selected by the physical control and
slope constraints. The field call here supplies the product of slope and dx. -/
theorem slopeSum {body : ChipBody} {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0 = true)
    {c : Controls} (controls : c.check body) (gates : slopeGates body c) {p q : RecoveryJoinSplit.Point}
    (hp : p.onCurve) (hq : q.onCurve) (inputs : InputPoints w (coordinates p) (coordinates q))
    (product : ∀ s d : F, Reads w 2808 s → Reads w 2553 d → Reads w 3319 (s*d)) :
    ∃ s : F, Reads w 2808 s ∧
      RecoveryJoinSplit.Chord.output (coordinates p) (coordinates q) s = coordinates (p.add q) := by
  let a := coordinates p
  let b := coordinates q
  have ctl := Controls.sound sat one controls
  simp only [slopeGates,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨dy,dx,range,guard⟩ := gates
  have num := PointFrame.sub sat one dy inputs.v inputs.y
  have den := PointFrame.sub sat one dx inputs.u inputs.x
  let s : F := (⟨_,Canonical.sound sat one (by decide) range⟩ : RecoveryJoinSplit.Base)
  have yp : a.2.val.testBit 0 = w 256 := (PointFrame.readBit inputs.y (i := 0) (by decide)).symm
  have yq : b.2.val.testBit 0 = w 766 := (PointFrame.readBit inputs.v (i := 0) (by decide)).symm
  refine ⟨s,rfl,RecoveryJoinSplit.Chord.correct p q hp hq s ?_ ?_⟩
  · intro ha hb hx
    change a.2.val.testBit 0 ≠ b.2.val.testBit 0
    rw [yp,yq]
    exact ctl.parityGuard (mt (PointFrame.zero inputs.y).mp ha) (mt (PointFrame.zero inputs.v).mp hb)
      ((PointFrame.same inputs.x inputs.u).mpr hx)
  · intro ha hb hx
    have ay := mt (PointFrame.zero inputs.y).mp ha
    have by' := mt (PointFrame.zero inputs.v).mp hb
    have xx := mt (PointFrame.same inputs.x inputs.u).mp hx
    have active : w c.active = true := by
      rw [ctl.active,ctl.leftZero,ctl.rightZero,ctl.equalX,decide_eq_false ay,decide_eq_false by',decide_eq_false xx]
      rfl
    have eqn := PointFrame.equalWhen_sound sat guard active
    apply Fin.ext
    exact (product s _ rfl den).symm.trans ((congrArg BitVec.toNat eqn).trans num)

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
