module
public import Ironwood.Privacy.Algebra.Coordinates
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Finset.Sort

/-! Both XOF masks and public weights enumerate the same marked
addresses in increasing flat order. -/
@[expose] public section
noncomputable section
namespace Ironwood.Privacy.Mask.Weights
open Ironwood.Commitment.Address
open scoped Classical

def linear : Privacy.Mask.Addresses 16 4 13 ≃ Positions 13 :=
  (Privacy.Mask.address 16 4).subtypeEquiv fun ⟨i,j⟩ => by
    change marked 13 (flat i j) ↔ marked 13 (Privacy.Mask.address 16 4 (i,j)).val
    rw [address_val]

theorem size : Fintype.card (Positions 13) = 2696 :=
  (Fintype.card_congr linear).symm.trans draw_size

def order : Fin 2696 ≃o Positions 13 := Fintype.orderIsoFinOfCardEq _ size

def slot : Privacy.Mask.Addresses 16 4 13 ≃ Fin 2696 := linear.trans order.symm.toEquiv

theorem increasing (i j : Privacy.Mask.Addresses 16 4 13) :
    slot i < slot j ↔ flat i.val.1 i.val.2 < flat j.val.1 j.val.2 := by
  change order.symm (linear i) < order.symm (linear j) ↔ _
  rw [OrderIso.lt_iff_lt]
  change (Privacy.Mask.address 16 4 i.val).val < (Privacy.Mask.address 16 4 j.val).val ↔ _
  rw [address_val,address_val]

open DriftLab.Binary

theorem inside (i : Bits 4) (j : Bits 16) : flat i j < 128 * 2^13 := by
  rw [← address_val]
  exact (address 16 4 (i,j)).isLt

/-- Scatter in flat index order, without building an address equivalence. -/
def place {F : Type} [Zero F] (w : Fin 2696 → F) : Table F 16 4 := fun i j =>
  if h : marked 13 (flat i j) then w (order.symm ⟨⟨flat i j,inside i j⟩,h⟩) else 0

theorem place_eq {F : Type} [Field F] (w : Fin 2696 → F) :
    place w = scatter (fun i : Addresses 16 4 13 => w (slot i)) := by
  funext i j
  change place w i j = if h : marked 13 (flat i j) then w (slot ⟨(i,j),h⟩) else 0
  unfold place
  split
  · apply congrArg w
    change order.symm _ = order.symm (linear ⟨(i,j),by assumption⟩)
    apply congrArg order.symm
    exact Subtype.ext (Fin.ext (address_val i j).symm)
  · rfl

end Ironwood.Privacy.Mask.Weights
