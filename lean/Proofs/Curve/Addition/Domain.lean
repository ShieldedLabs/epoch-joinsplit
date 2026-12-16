import Proofs.Curve.Addition.Ports
import Proofs.Curve.Addition.DoubleAdd.Correctness

/-! Slope witnesses for group arithmetic. The chord guard applies to
the ordinary chord alone. The sequential hash frame handles equal points
in its own branch, proved in Hash/Sinsemilla/Sequential/Step.lean. -/

namespace RecoveryJoinSplit.Chord
open PointAddition
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

/-- Nonzero opposite field elements have opposite low bits in their canonical
encodings, since the base modulus is odd. -/
theorem oppositeLow {v : F} (nv : v≠0) : (-v).val.testBit 0 ≠ v.val.testBit 0 := by
  let : NeZero v := ⟨nv⟩
  rw [ZMod.val_neg_of_ne_zero v]
  have small := ZMod.val_lt v
  have odd : baseModulus%2=1 := by decide
  intro same
  have parity : (baseModulus-v.val)%2=v.val%2 := by
    by_cases bit : v.val.testBit 0
    · have h1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr bit
      have h2 := Nat.mod_two_eq_one_iff_testBit_zero.mpr (same.trans bit)
      omega
    · have h1 := mt Nat.mod_two_eq_one_iff_testBit_zero.mp bit
      have h2 := mt Nat.mod_two_eq_one_iff_testBit_zero.mp (fun h => bit (same.symm.trans h))
      omega
  omega

private theorem roots {a b : F} (h : a^2=b^2) : a=b ∨ a= -b := sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- This is exactly the domain of the packed parity constraint on curve points. -/
theorem admissible_iff (p q : Point) (hp : p.onCurve) (hq : q.onCurve) :
    admissible (coordinates p) (coordinates q) ↔ p≠q ∨ p=.identity := by
  cases p with
  | identity => simp [admissible,coordinates]
  | affine x y =>
    have hy := PallasGroup.affine_y_ne_zero hp
    cases q with
    | identity => simp [admissible,coordinates]
    | affine u v =>
      have hv := PallasGroup.affine_y_ne_zero hq
      change (y≠0 → v≠0 → x=u → y.val.testBit 0≠v.val.testBit 0) ↔ _
      constructor
      · intro ok
        left
        intro equal
        obtain ⟨rfl,rfl⟩ := Point.affine.inj equal
        exact ok hy hy rfl rfl
      · rintro (diff|impossible)
        · intro _ _ same
          subst u
          have ys : (y:F)^2=(v:F)^2 := by
            change y*y=x*x*x+5 at hp
            change v*v=x*x*x+5 at hq
            simpa only [pow_two] using hp.trans hq.symm
          have dy : y≠v := fun e => diff (congrArg (Point.affine x) e)
          have neg := (roots (a:=y) (b:=v) ys).resolve_left dy
          rw [neg]
          exact oppositeLow hv
        · contradiction

/-- The ordinary slope is unconstrained at coincident x. Away from that
case, field division supplies its unique value. -/
def honestSlope (a b : F × F) : F := (b.2-a.2)/(b.1-a.1)

theorem honestEquation (a b : F × F) : slopeEquation a b (honestSlope a b) := by
  intro _ _ dx
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm dx))

theorem honest (p q : Point) (hp : p.onCurve) (hq : q.onCurve) (guard : p≠q ∨ p=.identity) :
    let a := coordinates p
    let b := coordinates q
    admissible a b ∧ slopeEquation a b (honestSlope a b) ∧
      output a b (honestSlope a b) = coordinates (p.add q) := by
  have admit := (admissible_iff p q hp hq).mpr guard
  exact ⟨admit,honestEquation (coordinates p) (coordinates q),correct p q hp hq _ admit (honestEquation (coordinates p) (coordinates q))⟩

end RecoveryJoinSplit.Chord

namespace RecoveryJoinSplit.PointAddition
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

def honestSlope (a b : F×F) := numerator a b / denominator a b

theorem denominator_ne {a b : F×F} (ay : a.2≠0) : denominator a b≠0 := by
  unfold denominator
  split
  · rw [←two_mul]
    exact mul_ne_zero (by decide) ay
  · rename_i hx
    exact sub_ne_zero.mpr (Ne.symm hx)

theorem honestEquation (p q : Point) (hp : p.onCurve) :
    slopeCheck (coordinates p) (coordinates q) (honestSlope (coordinates p) (coordinates q)) := by
  intro active _ _
  cases p with
  | identity => exact (active rfl).elim
  | affine x y =>
    exact div_mul_cancel₀ _ (denominator_ne (PallasGroup.affine_y_ne_zero hp))

/-- Complete addition includes identity, doubling and inverse inputs. -/
theorem honest (p q : Point) (hp : p.onCurve) (hq : q.onCurve) :
    result (coordinates p) (coordinates q) (honestSlope (coordinates p) (coordinates q)) = coordinates (p.add q) :=
  correct p q hp hq _ (honestEquation p q hp)

end RecoveryJoinSplit.PointAddition

namespace RecoveryJoinSplit.DoubleAdd
open PointAddition
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

/-- The fused double addition reads a finite table point. The
first denominator changes to twice y at equal x. The second denominator
is only enforced when the intermediate x differs from the input x. -/
theorem honest (p : Point) (u v : F) (hp : p.onCurve) (hq : (Point.affine u v).onCurve) :
    let a := coordinates p
    let b := (u,v)
    let s := honestSlope a b
    let t := (a.2+a.2)/(a.1-(formula a b s).1)
    (a.2≠0 → ¬inversePair a b → s*denominator a b=numerator a b) ∧
    (a.2≠0 → ¬inversePair a b → (formula a b s).1≠a.1 →
      t*(a.1-(formula a b s).1)=a.2+a.2) ∧
    output a b s t=coordinates ((p.add (.affine u v)).add p) := by
  dsimp only
  have first (hy : (coordinates p).2≠0) (_ : ¬inversePair (coordinates p) (u,v)) :=
    div_mul_cancel₀ (numerator (coordinates p) (u,v)) (denominator_ne (b:=(u,v)) hy)
  let r := formula (coordinates p) (u,v) (honestSlope (coordinates p) (u,v))
  have second (_ : (coordinates p).2≠0) (_ : ¬inversePair (coordinates p) (u,v)) (dx : r.1≠(coordinates p).1) :=
    div_mul_cancel₀ ((coordinates p).2+(coordinates p).2) (sub_ne_zero.mpr (Ne.symm dx))
  exact ⟨first,second,correct p u v _ _ hp hq first second⟩

end RecoveryJoinSplit.DoubleAdd

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open PointFrame PoseidonProof
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates)

/-- A plain chord invocation excludes equal finite inputs. -/
theorem chordGuard {C : ChipCircuit} {W pub} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix acc entry use} (link : chord C ix acc entry use)
    (member : use.child ∈ C.groups.toList) (active : use.childIndex < use.child.invocations)
    {c : ChordFrame.Controls} (control : c.check use.child.body)
    {p q : Point} (hp : p.onCurve) (hq : q.onCurve)
    (left : PointAt (use.parent.pinVal W use.parentIndex) acc p)
    (right : PointAt (use.parent.pinVal W use.parentIndex) entry q) : p≠q ∨ p=.identity := by
  let w := use.child.pinVal W use.childIndex
  have a : PointAt w 1 p := fun k => (chordInputs sat link k).1.trans (left k)
  have b : PointAt w 511 q := fun k => (chordInputs sat link k).2.trans (right k)
  have ctl := ChordFrame.Controls.sound (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 control
  apply (RecoveryJoinSplit.Chord.admissible_iff p q hp hq).mp
  intro fy gv eqx
  have h := ctl.parityGuard (mt (zero a.reads.2).mp fy) (mt (zero b.reads.2).mp gv)
    ((same a.reads.1 b.reads.1).mpr eqx)
  have ya : w 256 = (coordinates p).2.val.testBit 0 := readBit a.reads.2 (i:=0) (by decide)
  have yb : w 766 = (coordinates q).2.val.testBit 0 := readBit b.reads.2 (i:=0) (by decide)
  exact fun eqn => h (ya.trans (eqn.trans yb.symm))

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
