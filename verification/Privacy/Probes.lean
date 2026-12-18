import Privacy.Sources

/-! Each short OOD point is the low part of a current or inherited
probe. Under this indexing and the scalar checks, the actual field
transcript determines all the local OOD observations. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Block
open Concrete Fold Ironwood.Coding
open scoped Classical

variable {n : ℕ} {i : Fin 13} {p : Plan} {z : Draws n}
  {w : Masks} {v : Fin (recovery i).prefixSize → F} (b : Block n i)

def Sources (p : Plan) (z : Draws n) : Prop := ∀ j, Source p i (b.point z j)

theorem probe_zero {claim : Claim} (src : b.Sources p z) (eq : Offline.Equations p claim)
    (view : p.view (scatter w) = 0)
    (layer : layerMap p i.val w = layerMap p i.val (Fold.change i p v)) :
    b.probe z v = 0 := by
  funext j
  refine Eq.trans ?_ ((src j).zero eq view layer)
  unfold probe Crossing.reading Evaluation.value DriftLab.Coding.mle
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_comm]
  apply congrArg
  change state p w i.val = state p (Fold.change i p v) i.val at layer
  rw [layer]
  dsimp only
  split
  · rename_i h
    exact ((change_effect i p v ⟨_,h⟩ (scale_ne eq i.isLt.le)
      (regular eq i)).1.symm.trans (endpoint i v p 1 ⟨_,h⟩).symm)
  · rename_i h
    exact (outside i v p _ (by omega)).symm

end Ironwood.Privacy.RS.Query.Block
