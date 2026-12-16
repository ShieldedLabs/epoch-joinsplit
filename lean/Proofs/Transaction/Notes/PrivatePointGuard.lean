import Proofs.Transaction.Notes.PrivatePoint
import Proofs.Arithmetic.Field.CanonicalWitness
import Proofs.Transaction.Keys.GuardWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
open RecoveryJoinSplit PointSelectors PackedAdder Reduction PointFrame
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩

/-- Additional static schedules used to fill the identity product tree. -/
structure Writer (s : Site) (b : ChipBody) where
  tree : ProductTree
  shape : s.check b tree
  bounded : tree.gatesBefore (s.gate+1025)
  sequence : Forward.check b (s.gate+516) (s.x+1024) 509

def writer? (s : Site) (b : ChipBody) : Option (Writer s b) := do
  let tree ← ProductTree.locate b (s.gate+516) (zeros s.x ++ zeros s.y)
  if ok : s.check b tree ∧ tree.gatesBefore (s.gate+1025) ∧ Forward.check b (s.gate+516) (s.x+1024) 509 then
    return ⟨tree,ok.1,ok.2.1,ok.2.2⟩
  else none

private theorem zeroAt {b : ChipBody} {e pin} {z : Nat → Bool} (ck : equalityGate b e pin none) (zero : z pin=false) :
    HoldsAt b z e := by
  obtain ⟨_,a,bs,c⟩ := of_decide_eq_true ck
  change ((b.localA.pins e).foldl _ false && (b.localB.pins e).foldl _ false)=(b.localC.pins e).foldl _ false
  simp [a,bs,c,zero]

abbrev coords := PointAddition.coordinates

theorem guard {s : Site} {b : ChipBody} (wr : Writer s b) (w : Nat → Bool) (one : w 0=true)
    {p : Point} (v : Valid s w p) (prior : ∀ z, Agree (s.x+512) w z → PrefixHolds b z s.gate) :
    ∃ u, Agree (s.x+512) w u ∧ ∀ z, Agree (s.x+1533) u z →
      PrefixHolds b z s.plusGate ∧ parity z wr.tree.output=decide (p=.identity) := by
  have shape := wr.shape
  simp only [Site.check,Bool.and_eq_true,and_assoc] at shape
  obtain ⟨px,py,cx,cy,leaves,required,_,_⟩ := shape
  obtain ⟨a,first,okX⟩ := Canonical.complete cx w one (by omega) _ v.x (ZMod.val_lt _) (by decide)
  have readY : Reads a s.y (coords p).2 := (congrArg BitVec.toNat (FieldAdd.read_keep first (by dsimp [Site.y];omega))).symm.trans v.y
  obtain ⟨b',second,okY⟩ := Canonical.complete cy a ((first 0 (by omega)).symm.trans one) (by dsimp [Site.y];omega)
    _ readY (ZMod.val_lt _) (by decide)
  obtain ⟨u,third,tree⟩ := Forward.complete wr.sequence b'
  have k0 : Agree (s.x+512) w u :=
    agree_trans first (agree_trans (agree_lower second (by omega)) (agree_lower third (by omega)))
  refine ⟨u,k0,fun z ext => ?_⟩
  have k3 : Agree (s.x+1024) b' z := agree_trans third (agree_lower ext (by omega))
  have k2 : Agree (s.x+768) a z := agree_trans second (agree_lower k3 (by omega))
  have k1 := agree_trans first (agree_lower k2 (by omega))
  have x : Reads z s.x (coords p).1 := (congrArg BitVec.toNat (FieldAdd.read_keep k1 (by omega))).symm.trans v.x
  have y : Reads z s.y (coords p).2 := (congrArg BitVec.toNat (FieldAdd.read_keep k1 (by dsimp [Site.y];omega))).symm.trans v.y
  have zero := (k1 0 (by omega)).symm.trans one
  have before : PrefixHolds b z (s.gate+1025) := by
    intro e he
    by_cases old : e<s.gate
    · exact prior z k1 e old
    by_cases low : e=s.gate
    · exact low ▸ zeroAt px ((k1 _ (by omega)).symm.trans v.highX)
    by_cases high : e=s.gate+1
    · exact high ▸ zeroAt py ((k1 _ (by dsimp [Site.y];omega)).symm.trans v.highY)
    by_cases firstAdd : e<s.gate+259
    · have ok := okX z (by simpa only [Nat.add_assoc] using k2) (e-(s.gate+2)) (by omega)
      rwa [show s.gate+2+(e-(s.gate+2))=e by omega] at ok
    by_cases secondAdd : e<s.gate+516
    · have ok := okY z (by simpa only [Nat.add_assoc] using k3) (e-(s.gate+259)) (by omega)
      rwa [show s.gate+259+(e-(s.gate+259))=e by omega] at ok
    · have ok := tree z (by simpa only [Nat.add_assoc] using ext) (e-(s.gate+516)) (by omega)
      rwa [show s.gate+516+(e-(s.gate+516))=e by omega] at ok
  have root := ProductTree.matchesPrefix before wr.bounded leaves
  simp only [List.all_append,zeros_sound z zero,PointFrame.zero x,PointFrame.zero y,←Bool.decide_and] at root
  have isIdentity : ((coords p).1=0 ∧ (coords p).2=0) ↔ p=.identity := by
    cases p with
    | identity => simp [coords,PointAddition.coordinates]
    | affine a d => simp [coords,PointAddition.coordinates, PallasGroup.affine_y_ne_zero v.onCurve]
  have indicator : parity z wr.tree.output=decide (p=.identity) := by
    simpa only [isIdentity] using root
  refine ⟨?_,indicator⟩
  intro e he
  by_cases old : e<s.gate+1025
  · exact before e old
  have h := he
  unfold Site.plusGate at h
  cases flag : s.allowIdentity with
  | true => simp [flag] at h;omega
  | false =>
    have last : e=s.gate+1025 := by simp [flag] at h;omega
    rw [last]
    rw [flag,Bool.false_or] at required
    apply (gateAt_iff required z).mpr
    simp only [indicator,decide_eq_false (v.finite flag),Bool.and_false,parity]

end Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
