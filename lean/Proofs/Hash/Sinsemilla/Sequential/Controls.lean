import Proofs.Hash.Sinsemilla.Sequential.Step
import Proofs.Curve.Addition.Chord.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PackedAdder Reduction PointSelectors PointFrame
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192

/-- The actual three comparison trees, including the zero-test and low-y
guard. Their outputs are interleaved with two assertions in the schedule. -/
structure Controls where
  xx : ProductTree
  zeroY : ProductTree
  xd : ProductTree

def Controls.check (c : Controls) (b : ChipBody) :=
  c.xx.checkLeaves b (equal 1 511) && c.zeroY.checkLeaves b (zeros 256) &&
  c.xd.checkLeaves b (equal 1 1021) &&
  c.xx.gatesBefore 508 && c.zeroY.gatesBefore 508 && c.xd.gatesBefore 763 &&
  Forward.check b 0 1531 508 && Forward.check b 509 2039 254 &&
  gateAt b 508 [0] c.zeroY.output [] && gateAt b 763 [0] c.xd.output [] &&
  gateAt b 764 c.xx.output [256,766] []

def controls? (b : ChipBody) : Option {c : Controls // c.check b} := do
  let c : Controls := ⟨← ProductTree.locate b 0 (equal 1 511),
    ← ProductTree.locate b 254 (zeros 256), ← ProductTree.locate b 509 (equal 1 1021)⟩
  if h : c.check b then return ⟨c,h⟩ else none

theorem assertions {b : ChipBody} {c : Controls} (ok : c.check b)
    {w : Nat → Bool} (one : w 0 = true) {p t : G}
    (a : PointAt w 1 (forget p)) (u : PointAt w 511 (forget t))
    (d : PointAt w 1021 (forget (t+t))) (lo : PrefixHolds b w 508)
    (hi : ∀ i<254, HoldsAt b w (509+i)) :
    (HoldsAt b w 508 ∧ HoldsAt b w 763 ∧ HoldsAt b w 764) ↔ guard (xy p) (xy t) (xy (t+t)) := by
  simp only [Controls.check,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨xx,yy,dd,xBound,yBound,dBound,_,_,gy,gd,gp⟩ := ok
  have x := ProductTree.matchesPrefix lo xBound xx
  have y := ProductTree.matchesPrefix lo yBound yy
  have first : HoldsAt b w 508 ↔ (xy p).2 ≠ 0 := by
    rw [gateAt_iff gy,y,zeros_sound w one]
    simp only [parity,one,Bool.xor_false,Bool.true_and,decide_eq_false_iff_not]
    exact not_congr (PointFrame.zero a.reads.2)
  have rest (sat : HoldsAt b w 508) :
      (HoldsAt b w 763 ∧ HoldsAt b w 764) ↔
      (xy p).1 ≠ (xy (t+t)).1 ∧ ((xy p).1 = (xy t).1 →
        (xy p).2.val.testBit 0 = (xy t).2.val.testBit 0) := by
    have prior : PrefixHolds b w 763 := by
      intro i hi'
      by_cases e : i<508
      · exact lo i e
      by_cases same : i=508
      · exact same ▸ sat
      simpa only [show 509+(i-509)=i by omega] using hi (i-509) (by omega)
    have dbl := ProductTree.matchesPrefix prior dBound dd
    have y₁ : w 256 = (xy p).2.val.testBit 0 := readBit a.reads.2 (i:=0) (by decide)
    have y₂ : w 766 = (xy t).2.val.testBit 0 := readBit u.reads.2 (i:=0) (by decide)
    rw [gateAt_iff gd,gateAt_iff gp,dbl,x,equal_sound w one,equal_sound w one]
    simp [parity,one,y₁,y₂,PointFrame.same a.reads.1 d.reads.1,PointFrame.same a.reads.1 u.reads.1,xy]
  exact ⟨fun h => ⟨first.mp h.1,(rest h.1).mp h.2⟩,
    fun h => ⟨first.mpr h.1,(rest (first.mpr h.1)).mpr h.2⟩⟩

/-- An iff over the 765 actual prefix gates, for arbitrary fixed input
pins. The forward schedule constructs every internal comparison bit. -/
theorem controlsExact {b : ChipBody} {c : Controls} (ok : c.check b)
    {w : Nat → Bool} (one : w 0 = true) {p t : G} (ht : t ≠ 0)
    (a : PointAt w 1 (forget p)) (u : PointAt w 511 (forget t))
    (d : PointAt w 1021 (forget (t+t))) :
    (∃ v, Agree 1531 w v ∧ ∀ z, Agree 2293 v z → PrefixHolds b z 765) ↔ allowed p t := by
  rw [←guard_iff _ _ ht]
  have carry {z : Nat → Bool} (keep : Agree 1531 w z) (lo : PrefixHolds b z 508)
      (hi : ∀ i<254, HoldsAt b z (509+i)) :=
    assertions ok ((keep 0 (by decide)).symm.trans one) (p:=p) (t:=t)
      (fun k => (keep _ (by omega)).symm.trans (a k)) (fun k => (keep _ (by omega)).symm.trans (u k))
      (fun k => (keep _ (by omega)).symm.trans (d k)) lo hi
  constructor
  · rintro ⟨v,keep,all⟩
    have sat := all v (fun _ _ => rfl)
    exact (carry keep (fun i h => sat i (by omega)) (fun i h => sat _ (by omega))).mp
      ⟨sat 508 (by decide),sat 763 (by decide),sat 764 (by decide)⟩
  · intro legal
    simp only [Controls.check,Bool.and_eq_true,and_assoc] at ok
    obtain ⟨_,_,_,_,_,_,f,g,_⟩ := ok
    obtain ⟨v,keep,low⟩ := Forward.complete f w
    obtain ⟨u,keep',high⟩ := Forward.complete g v
    have saved := agree_trans keep (agree_lower keep' (by decide))
    refine ⟨u,saved,fun z ext => ?_⟩
    have lo : PrefixHolds b z 508 := fun i hi => by
      simpa only [Nat.zero_add] using low z (agree_trans keep' (agree_lower ext (by decide))) i hi
    have hi := high z ext
    obtain ⟨first,second,last⟩ := (carry (agree_trans saved (agree_lower ext (by decide))) lo hi).mpr legal
    intro i bound
    by_cases e : i<508
    · exact lo i e
    by_cases middle : 509 ≤ i ∧ i<763
    · simpa only [show 509+(i-509)=i by omega] using hi (i-509) (by omega)
    rcases (show i=508 ∨ i=763 ∨ i=764 by omega) with rfl|rfl|rfl <;> assumption

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
