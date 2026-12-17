import Boundary.Compression.OuterSplit
import Boundary.Compression.PositionOrder

/-! Link weights use the public wire order. Pull the final segment
back along the sorting permutation of the ideal positions. The first
two segments, the tag, all residual bits and the resulting claim are
unchanged. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Folding FieldStream Ironwood.Inner Outer Outer.Link PositionSwap
open scoped Classical
set_option maxHeartbeats 920000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 6300

namespace LinkWeights
variable {I : Type} [LinearOrder I] {s : Shape} {j : ℕ}
    (x : State GF128 s 0) (e : Fin j ↪ I)

def order : Equiv.Perm (Index x j) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (slot e))

def values : Split (Fin (2^13) × (Index x j → GF128)) :=
  (Split.link s.anchors x.count j).map (Equiv.prodCongr (Equiv.refl _)
    (Equiv.arrowCongr (order x e).symm (Equiv.refl _)))

theorem tag (f : Channel.Table) (b : Block) :
    ((values x e).read f b).1.val = 0 ↔ (Verifier.Query.eight (f (key b 0)) 7).val < 2^51 :=
  divide_zero (by decide : 13 ≤ 64) _

theorem permute (f : Channel.Table) (b : Block) :
    ((values x e).read f b).2 =
      ((Split.link s.anchors x.count j).read f b).2 ∘ order x e := rfl

variable {K : Type} {t : Shape} (L : Link GF128 I K s t j) (y : Fin j → GF128)

theorem additional (i : Index x j) :
    (Link.batchAt (b := t) L.old.encode L.layout x e (y ∘ slot e)).extra i =
    (Link.batchAt (b := t) L.old.encode L.layout x (sorted e) y).extra (order x e i) := by
  rcases i with i | i | i
  · rfl
  · rfl
  · let atPosition := fun (k : I) (v : GF128) =>
      (⟨((LinearMap.proj k).comp
        (L.old.encode.comp (LinearMap.proj Fin.elim0))).comp L.layout.symm.toLinearMap,v⟩ :
        Equation GF128 t.m t.depth)
    change atPosition (e i) (y (slot e i)) = atPosition (sorted e (slot e i)) (y (slot e i))
    rw [at_slot]

theorem claim (w : Index x j → GF128) :
    ((Link.batchAt (b := t) L.old.encode L.layout x e (y ∘ slot e)).mix (w ∘ order x e)).claim =
    ((Link.batchAt (b := t) L.old.encode L.layout x (sorted e) y).mix w).claim := by
  apply congrArg Equation.claim
  let b := Link.batchAt (b := t) L.old.encode L.layout x (sorted e) y
  simp only [Outer.Batch.mix,Function.comp_apply,additional x e L y]
  rw [Equiv.sum_comp (order x e) (fun i => w i • (b.extra i).lhs),
    Equiv.sum_comp (order x e) (fun i => w i * (b.extra i).rhs)]
  rfl

end LinkWeights
end Ironwood.Boundary.Simulator
