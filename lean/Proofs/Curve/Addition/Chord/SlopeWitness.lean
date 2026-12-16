import Proofs.Curve.Addition.Chord.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.PointFrame
open PackedAdder Reduction
open RecoveryJoinSplit.PointAddition (F)
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

theorem installField {w z : Nat → Bool} {pin} (a : F)
    (ext : Agree (pin+255) (install w pin a.val) z) : Reads z pin a := by
  change (decode z (consecutive pin) 255).toNat=a.val
  rw [installed ext,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((ZMod.val_lt a).trans (by decide))]

theorem equalWhen_complete {b : ChipBody} {w : Nat → Bool} {e guard x y}
    (ok : equalWhen b e guard x y) (same : w guard=true → Canonical.value w x=Canonical.value w y) :
    ∀ i<255, HoldsAt b w (e+i) := by
  intro i hi
  apply (gateAt_iff (List.all_eq_true.mp ok i (List.mem_range.mpr hi)) w).mpr
  cases flag : w guard
  · simp [parity,flag]
  · have bit := congrArg (fun u : BitVec 255 => u.getLsbD i) (same flag)
    simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false] at bit
    simp [parity,flag,bit]

theorem subValue (a b : F) : (a.val+RecoveryJoinSplit.baseModulus-b.val)%RecoveryJoinSplit.baseModulus=(a-b).val := by
  change _ = (RecoveryJoinSplit.baseModulus-b.val+a.val)%RecoveryJoinSplit.baseModulus
  congr 1
  have := ZMod.val_lt b
  omega

end Ironwood.R1CS.Circuit.JoinSplit.PointFrame

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PointFrame PointSelectors PositionalPorts PackedAdder Reduction
open ResidueMajority (inv eval_inv)
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates F)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
attribute [local irreducible] Canonical.value

private theorem activeX {b : ChipBody} {c : Controls} {w : Nat → Bool} (one : w 0=true)
    (control : c.check b) (sched : controlSchedule b c) (sat : PrefixHolds b w 765)
    {a d : F×F} (inputs : InputPoints w a d) (enabled : w c.active=true) : a.1≠d.1 := by
  simp only [Controls.check,Bool.and_eq_true,and_assoc] at control
  simp only [controlSchedule,Bool.and_eq_true,and_assoc] at sched
  obtain ⟨_,_,xx,_,ag,_,_⟩ := control
  have x := ProductTree.matchesPrefix sat sched.2.2.2 xx
  rw [equal_sound w one] at x
  have active := ((gateAt_iff ag w).mp (sat 763 (by decide))).symm
  simp only [eval_inv w one,parity,Bool.xor_false,x] at active
  intro sameX
  have eq := (PointFrame.same inputs.x inputs.u).mpr sameX
  simp [eq,enabled] at active

private theorem inputAfter {w z : Nat → Bool} {p q : Point} (keep : Agree 1021 w z)
    (left : PointAt w 1 p) (right : PointAt w 511 q) : InputPoints z (coordinates p) (coordinates q) := by
  have a : PointAt z 1 p := fun k => (keep _ (by omega)).symm.trans (left k)
  have b : PointAt z 511 q := fun k => (keep _ (by omega)).symm.trans (right k)
  exact ⟨a.reads.1,a.reads.2,b.reads.1,b.reads.2⟩

/-- All arithmetic up to and including the enabled chord-slope check. This
also fixes the input slope and caller return of the first field multiplication. -/
theorem completeSlope {b : ChipBody} {c : Controls} (control : c.check b) (sched : controlSchedule b c)
    (gates : slopeGates b c) (w : Nat → Bool) (one : w 0=true) {p q : Point}
    (hp : p.onCurve) (hq : q.onCurve) (left : PointAt w 1 p) (right : PointAt w 511 q)
    (legal : p≠q ∨ p=.identity) :
    let a := coordinates p
    let d := coordinates q
    let slope := RecoveryJoinSplit.Chord.honestSlope a d
    ∃ v, Agree 1021 w v ∧ ∀ z, Agree 3574 v z → PrefixHolds b z 2300 ∧
      Reads z 2042 (d.2-a.2) ∧ Reads z 2553 (d.1-a.1) ∧ Reads z 2808 slope ∧ Reads z 3319 (slope*(d.1-a.1)) := by
  let a := coordinates p
  let d := coordinates q
  let slope := RecoveryJoinSplit.Chord.honestSlope a d
  let prod := slope*(d.1-a.1)
  simp only [slopeGates,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨ySub,xSub,range,eqGate⟩ := gates
  obtain ⟨s0,k0,ctr⟩ := completeControls control sched w one hp hq left right legal
  have args := inputAfter k0 left right
  have u0 := (k0 0 (by decide)).symm.trans one
  obtain ⟨s1,k1,num⟩ := FieldSub.complete ySub (by decide) s0 u0 (by decide) (by decide)
    d.2.val a.2.val args.v args.y (ZMod.val_lt _) (ZMod.val_lt _)
  have a1 := agree_trans k0 (agree_lower k1 (by decide))
  have x := inputAfter a1 left right
  have u1 := (a1 0 (by decide)).symm.trans one
  obtain ⟨s2,k2,den⟩ := FieldSub.complete xSub (by decide) s1 u1 (by decide) (by decide)
    d.1.val a.1.val x.u x.x (ZMod.val_lt _) (ZMod.val_lt _)
  let s3 := install s2 2808 slope.val
  have k3 : Agree 2808 s2 s3 := install_keep s2 2808 slope.val
  have slope3 : Reads s3 2808 slope := installField slope (fun _ _ => rfl)
  have a3 := agree_trans a1 (agree_trans (agree_lower k2 (by decide)) (agree_lower k3 (by decide)))
  obtain ⟨s4,k4,canon⟩ := Canonical.complete range s3 ((a3 0 (by decide)).symm.trans one) (by decide)
    slope.val slope3 (ZMod.val_lt _) (by decide)
  let s5 := install s4 3319 prod.val
  have k5 : Agree 3319 s4 s5 := install_keep s4 3319 prod.val
  refine ⟨s5,agree_trans a3 (agree_trans (agree_lower k4 (by decide)) (agree_lower k5 (by decide))),fun z ext => ?_⟩
  have z4 : Agree 3319 s4 z := agree_trans k5 (agree_lower ext (by decide))
  have z3 : Agree 3063 s3 z := agree_trans k4 (agree_lower z4 (by decide))
  have z2 : Agree 2808 s2 z := agree_trans k3 (agree_lower z3 (by decide))
  have z1 : Agree 2297 s1 z := agree_trans k2 (agree_lower z2 (by decide))
  have z0 : Agree 1786 s0 z := agree_trans k1 (agree_lower z1 (by decide))
  have old := agree_trans k0 (agree_lower z0 (by decide))
  have numZ := num z z1
  have denZ := den z z2
  have nRead : Reads z 2042 (d.2-a.2) := numZ.1.trans (subValue ..)
  have dRead : Reads z 2553 (d.1-a.1) := denZ.1.trans (subValue ..)
  have sRead : Reads z 2808 slope := installField slope z3
  have pRead : Reads z 3319 prod := installField prod ext
  refine ⟨?_,nRead,dRead,sRead,pRead⟩
  intro i hi
  by_cases ct : i<766
  · exact ctr z z0 i ct
  by_cases ny : i<1277
  · exact (show 766+(i-766)=i by omega) ▸ numZ.2 (i-766) (by omega)
  by_cases dx : i<1788
  · exact (show 1277+(i-1277)=i by omega) ▸ denZ.2 (i-1277) (by omega)
  by_cases check : i<2045
  · exact (show 1788+(i-1788)=i by omega) ▸ canon z z4 (i-1788) (by omega)
  rw [show i=2045+(i-2045) by omega]
  apply equalWhen_complete eqGate _ (i-2045) (by omega)
  intro flag
  have ne : a.1≠d.1 := activeX ((old 0 (by decide)).symm.trans one) control sched
    (fun j hj => ctr z z0 j (by omega)) (inputAfter old left right) flag
  have law : prod=d.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ne))
  simpa only [Canonical.value,coordinateWord] using (PointFrame.same pRead nRead).mpr law

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
