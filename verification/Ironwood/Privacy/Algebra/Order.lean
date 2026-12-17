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

variable (z : Profile)

def linear : Privacy.Mask.Addresses z 16 4 13 ≃ Positions z 13 :=
  (Privacy.Mask.address 16 4).subtypeEquiv fun ⟨i,j⟩ => by
    change marked z 13 (flat i j) ↔ marked z 13 (Privacy.Mask.address 16 4 (i,j)).val
    rw [address_val]

def order : Fin z.size ≃o Positions z 13 :=
  Fintype.orderIsoFinOfCardEq _ ((Fintype.card_congr (linear z)).symm.trans (draw_size z))

def slot : Privacy.Mask.Addresses z 16 4 13 ≃ Fin z.size := (linear z).trans (order z).symm.toEquiv

theorem increasing (i j : Privacy.Mask.Addresses z 16 4 13) :
    slot z i < slot z j ↔ flat i.val.1 i.val.2 < flat j.val.1 j.val.2 := by
  change (order z).symm (linear z i) < (order z).symm (linear z j) ↔ _
  rw [OrderIso.lt_iff_lt]
  change (Privacy.Mask.address 16 4 i.val).val < (Privacy.Mask.address 16 4 j.val).val ↔ _
  rw [address_val,address_val]

end Ironwood.Privacy.Mask.Weights
