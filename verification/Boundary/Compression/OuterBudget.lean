import Boundary.Compression.OuterPipe

/-! The generous upper bound is independent of the proof size.
Each opening is priced for an entirely unshared path at every leaf.
The raw verifier still issues only the actual occupied hashes. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Pipe
open Drift Folding Security Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 6500

def rightCost := Linkage.cost (s := Second.schedule) Commitment.LaneCodec.second Third.shape
  (Second.shape.fresh 0)
def leftCost := Linkage.cost (s := First.schedule) Commitment.LaneCodec.first Second.shape
  (First.shape.fresh 0)
def total := Lane.invoice First.shape First.shape.depth + (leftCost + (rightCost + (Last.price (Format.vector 96))))

theorem charges : leftCost = 3478 ∧ rightCost = 2341 ∧ (Last.price (Format.vector 96)) = 837 ∧ total = 6753 := by
  decide

variable (u : Online.Setup) (a b : Digest) (x : A) (y : B)

attribute [local irreducible] Linkage.game Last.game Lane.game

theorem second_cap (cv : Digest) (w : WireIn) (count : y.count = Second.shape.fresh 0) :
    (second u a b x cv w y).within (rightCost + (Last.price (Format.vector 96))) := by
  unfold second rightCost
  rw [← count]
  refine Linkage.within _ _ _ _ _ _ _ (by decide) ?_
  intro root d v z _
  exact Last.within (Format.vector 96) z root (exit a b root x y z) d v

theorem first_cap (cv : Digest) (w : WireIn) (count : x.count = First.shape.fresh 0) :
    (first u a cv w x).within (leftCost + (rightCost + (Last.price (Format.vector 96)))) := by
  unfold first leftCost
  rw [← count]
  refine Linkage.within _ _ _ _ _ _ _ (by decide) ?_
  intro root d v z size
  exact second_cap u a root x z d v size

variable (circ : Public → Composition.Circuit) (layout : Public → Composition.Layout)

theorem within (i : Input) : (run u circ layout i).within total := by
  unfold run total
  refine Lane.within _ _ _ _ ?_
  intro d w exit count
  rw [ite_eq_right (by decide : First.shape.depth ≠ 0)] at count
  exact first_cap u i.commitment.digest exit d w count

theorem bounded (key : Security.Setup) : Tail.Bounded (finish circ layout) key := by
  intro i _
  exact Squeeze.weaken (within (basisSetup i.commitment.basis) circ layout i) (by rw [charges.2.2.2]; decide)

end Ironwood.Boundary.Simulator.Flow.Pipe
