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

def order : Fin 3597 ≃o Positions 13 :=
  Fintype.orderIsoFinOfCardEq _ ((Fintype.card_congr linear).symm.trans draw_size)

def slot : Privacy.Mask.Addresses 16 4 13 ≃ Fin 3597 := linear.trans order.symm.toEquiv

theorem increasing (i j : Privacy.Mask.Addresses 16 4 13) :
    slot i < slot j ↔ flat i.val.1 i.val.2 < flat j.val.1 j.val.2 := by
  change order.symm (linear i) < order.symm (linear j) ↔ _
  rw [OrderIso.lt_iff_lt]
  change (Privacy.Mask.address 16 4 i.val).val < (Privacy.Mask.address 16 4 j.val).val ↔ _
  rw [address_val,address_val]

end Ironwood.Privacy.Mask.Weights
