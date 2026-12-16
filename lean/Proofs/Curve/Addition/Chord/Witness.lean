import Proofs.Curve.Addition.Domain
import Proofs.Arithmetic.Binary.ForwardGates
import Proofs.Arithmetic.Field.SubtractWitness
import Proofs.Arithmetic.Field.CanonicalWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.PointSelectors.ProductTree
open PackedAdder Reduction

def gatesBefore : ProductTree → Nat → Bool
  | .leaf _,_ => true
  | .branch e _ l r,n => e<n && l.gatesBefore n && r.gatesBefore n

theorem prefixSound {b : ChipBody} {w n} (sat : PrefixHolds b w n) (t : ProductTree) (bounded : t.gatesBefore n)
    (ok : t.check b) : parity w t.output=t.leaves.all (parity w) := by
  induction t with
  | leaf f => simp [output,leaves]
  | branch e pin l r il ir =>
    simp only [gatesBefore,Bool.and_eq_true,decide_eq_true_eq] at bounded
    simp only [check,Bool.and_eq_true] at ok
    have out := (gateAt_iff ok.1.1 w).mp (sat e bounded.1.1)
    change parity w [pin]=(l.leaves++r.leaves).all (parity w)
    rw [List.all_append,←il bounded.1.2 ok.1.2,←ir bounded.2 ok.2]
    exact out.symm

theorem matchesPrefix {b : ChipBody} {w n t fs} (sat : PrefixHolds b w n) (bounded : gatesBefore t n)
    (ok : checkLeaves t b fs) : parity w t.output=fs.all (parity w) := by
  obtain ⟨leaves,cert⟩ := Bool.and_eq_true_iff.mp ok
  rw [←beq_iff_eq.mp leaves]
  exact prefixSound sat t bounded cert

end Ironwood.R1CS.Circuit.JoinSplit.PointSelectors.ProductTree

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PointFrame PointSelectors PackedAdder Reduction PositionalPorts
open ResidueMajority (inv eval_inv)
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates)
set_option maxRecDepth 8192

def controlSchedule (b : ChipBody) (c : Controls) := Forward.check b 0 1021 765 &&
  c.leftY.gatesBefore 765 && c.rightY.gatesBefore 765 && c.equalX.gatesBefore 765

private theorem finalGuard {b : ChipBody} {c : Controls} {w : Nat → Bool}
    (control : c.check b) (sched : controlSchedule b c) (sat : PrefixHolds b w 765) (one : w 0=true)
    {p q : Point} (inps : InputPoints w (coordinates p) (coordinates q))
    (admit : RecoveryJoinSplit.Chord.admissible (coordinates p) (coordinates q)) : HoldsAt b w 765 := by
  simp only [Controls.check,Bool.and_eq_true,and_assoc] at control
  simp only [controlSchedule,Bool.and_eq_true,and_assoc] at sched
  obtain ⟨ll,rr,xx,fg,_,sg,guard⟩ := control
  have l := ProductTree.matchesPrefix sat sched.2.1 ll
  have r := ProductTree.matchesPrefix sat sched.2.2.1 rr
  have x := ProductTree.matchesPrefix sat sched.2.2.2 xx
  rw [zeros_sound w one] at l r
  rw [equal_sound w one] at x
  have finite := ((gateAt_iff fg w).mp (sat 508 (by decide))).symm
  have sameX := ((gateAt_iff sg w).mp (sat 764 (by decide))).symm
  simp only [eval_inv w one,parity,Bool.xor_false] at finite sameX
  apply (gateAt_iff guard w).mpr
  simp only [parity,Bool.xor_false,sameX,finite,l,r,x,one,Bool.true_xor]
  by_cases hy : coordinateWord w 256=0
  · simp [hy]
  by_cases hv : coordinateWord w 766=0
  · simp [hv]
  by_cases eqx : coordinateWord w 1=coordinateWord w 511
  · have diff := admit (mt (PointFrame.zero inps.y).mpr hy) (mt (PointFrame.zero inps.v).mpr hv)
      ((PointFrame.same inps.x inps.u).mp eqx)
    have y : w 256=(coordinates p).2.val.testBit 0 := readBit inps.y (i:=0) (by decide)
    have v : w 766=(coordinates q).2.val.testBit 0 := readBit inps.v (i:=0) (by decide)
    have bits : w 256≠w 766 := fun eq => diff (y.symm.trans (eq.trans v))
    simp only [hy,hv,eqx,decide_false,decide_true,Bool.not_false,Bool.true_and]
    revert bits
    cases w 256 <;> cases w 766 <;> decide
  · simp [eqx]

/-- All 766 physical chord-control gates have an honest extension on the exact
legal domain, preserving the caller's unit and all 1,020 input bits. -/
theorem completeControls {b : ChipBody} {c : Controls} (controls : c.check b) (sched : controlSchedule b c)
    (w : Nat → Bool) (one : w 0=true) {p q : Point} (hp : p.onCurve) (hq : q.onCurve)
    (left : PointAt w 1 p) (right : PointAt w 511 q) (legal : p≠q ∨ p=.identity) :
    ∃ v, Agree 1021 w v ∧ ∀ z, Agree 1786 v z → PrefixHolds b z 766 := by
  have first : Forward.check b 0 1021 765 := (by simpa only [controlSchedule,Bool.and_eq_true,and_assoc] using sched :
    Forward.check b 0 1021 765 ∧ c.leftY.gatesBefore 765 ∧ c.rightY.gatesBefore 765 ∧ c.equalX.gatesBefore 765).1
  obtain ⟨v,keep,gates⟩ := Forward.complete first w
  refine ⟨v,keep,fun z ext e he => ?_⟩
  have s : PrefixHolds b z 765 := fun i hi => by simpa only [Nat.zero_add] using gates z ext i hi
  by_cases earlier : e<765
  · exact s e earlier
  have id : e=765 := by omega
  rw [id]
  have old := agree_trans keep (agree_lower ext (by decide))
  have p' : PointAt z 1 p := fun k => (old _ (by omega)).symm.trans (left k)
  have q' : PointAt z 511 q := fun k => (old _ (by omega)).symm.trans (right k)
  exact finalGuard controls sched s ((old 0 (by decide)).symm.trans one)
    ⟨p'.reads.1,p'.reads.2,q'.reads.1,q'.reads.2⟩ ((RecoveryJoinSplit.Chord.admissible_iff p q hp hq).mpr legal)

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
