import Proofs.Curve.Addition.Chord.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyGuard
open PackedAdder Reduction PointSelectors

def zeros (start width : Nat) := (List.range width).map fun k => [0,start+k]

structure Checked (b : ChipBody) (e start width dst : Nat) where
  tree : ProductTree
  zero : tree.checkLeaves b (zeros start width)
  bound : tree.gatesBefore (e+(width-1))
  out : tree.output=[dst+(width-2)]
  schedule : Forward.check b e dst (width-1)
  assertion : gateAt b (e+(width-1)) [0] [dst+(width-2)] []
  operands : 0<start ∧ 1<width ∧ start+width≤dst

def check? (b : ChipBody) (e start width dst : Nat) : Option (Checked b e start width dst) := do
  let tree ← ProductTree.locate b e (zeros start width)
  if ck : tree.checkLeaves b (zeros start width)=true ∧ tree.gatesBefore (e+(width-1))=true ∧
      tree.output=[dst+(width-2)] ∧ Forward.check b e dst (width-1)=true ∧
      gateAt b (e+(width-1)) [0] [dst+(width-2)] []=true ∧ 0<start ∧ 1<width ∧ start+width≤dst then
    return ⟨tree,ck.1,ck.2.1,ck.2.2.1,ck.2.2.2.1,ck.2.2.2.2.1,ck.2.2.2.2.2⟩
  else none

/-- Construct the physical intermediate product bits and the final nonzero
assertion. The frame's seed, operands and every other address retain their
values. The resulting prefix stays valid after filling later pins. -/
theorem complete {b e start width dst} (c : Checked b e start width dst) (w : Nat → Bool)
    (unit : w 0=true) (nonzero : ∃ k : Fin width, w (start+k.val)=true)
    (prefixOK : ∀ y, Agree dst w y → PrefixHolds b y e) :
    ∃ z, (∀ p, p<dst ∨ dst+(width-1)≤p → z p=w p) ∧
      ∀ y, Agree (dst+(width-1)) z y → PrefixHolds b y (e+width) := by
  let n := width-1
  obtain ⟨src,keep,built⟩ := Forward.complete c.schedule w
  let z (p : Nat) := if p<dst+n then src p else w p
  have fromW : Agree dst w z := fun p hp => (keep p hp).trans (by simp [z,show p<dst+n by omega])
  refine ⟨z,fun p outside => ?_,fun y after => ?_⟩
  · rcases outside with lo|hi
    · exact (fromW p lo).symm
    · simp [z,show ¬p<dst+n from Nat.not_lt.mpr hi]
  · have fromS : Agree (dst+n) src y := fun p hp => (show src p=z p by simp [z,hp]).trans (after p hp)
    have old : Agree dst w y := agree_trans keep (agree_lower fromS (by omega))
    have prior := prefixOK y old
    have through : PrefixHolds b y (e+(width-1)) := by
      intro g hg
      by_cases early : g<e
      · exact prior g early
      · have eqn := built y fromS (g-e) (by omega)
        rwa [show e+(g-e)=g by omega] at eqn
    intro g hg
    by_cases node : g<e+(width-1)
    · exact through g node
    · have operand := c.operands
      have last : g=e+(width-1) := by omega
      rw [last]
      apply (gateAt_iff c.assertion y).mpr
      obtain ⟨k,on⟩ := nonzero
      have no : ¬(zeros start width).all (parity y)=true := by
        intro all
        have bit := List.all_eq_true.mp all [0,start+k.val] (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩)
        simp only [parity,Bool.xor_false,←old 0 (by omega),unit,←old (start+k.val) (by omega),on] at bit
        contradiction
      have out := ProductTree.matchesPrefix through c.bound c.zero
      rw [c.out,Bool.eq_false_iff.mpr no] at out
      change (parity y [0] && parity y [dst+(width-2)])=false
      rw [out,Bool.and_false]

end Ironwood.R1CS.Circuit.JoinSplit.KeyGuard
