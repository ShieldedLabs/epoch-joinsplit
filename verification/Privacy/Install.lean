import Privacy.Propagation

/-! Public batching is linear in the mask weights. At each layer, add
the folded weight word to the coefficients obtained without that word.
The OOD and link mixes belong to the weight-independent part. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Ironwood.Commitment.Address
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Fold
variable (p : Plan) (α : F) (w : Masks)

def attach {s : Outer.Schedule} (last : ℕ) (c : Coins s) : Coins s :=
  { c with coeff := fun j x y => c.coeff j x y + α * state p w (last-j.val) (flat x y) }

def install : Plan where
  parent := p.parent
  weights := w
  first := attach p α w 3 p.first
  second := attach p α w 7 p.second
  third := attach p α w 12 p.third

theorem round_install (i : Fin 13) :
    (round i (install p α w)).1 = (round i p).1 := by
  unfold round
  split
  · rfl
  split <;> rfl

theorem gain_install (i : Fin 13) :
    gain i (install p α w) = gain i p := by
  unfold gain scale
  apply Finset.prod_congr rfl
  intro j _
  simp [challenge,round_install]

private theorem at_layer {s : Outer.Schedule} (c : Coins s) (d : ℕ)
    (j : Fin s.shape.depth) (a : ℕ) (h : a < 2^s.shape.m * 2^(j.val+1)) :
    (layer (attach p α w d c) j).2 a =
      (layer c j).2 a + α * state p w (d-j.val) a := by
  simp only [layer,dite_eq_left h,attach]
  rw [← Mask.address_val,Prod.mk.eta,Equiv.apply_symm_apply]

private theorem fits (i : Fin 13) :
    2 * (recovery i).prefixSize ≤ 128 * 2^(13-i.val) := by
  fin_cases i <;> decide +kernel

theorem coefficient (i : Fin 13) (a : ℕ) (ha : a < 2 * (recovery i).prefixSize) :
    (round i (install p α w)).2 a = (round i p).2 a + α * state p w i.val a := by
  have bound := ha.trans_le (fits i)
  unfold round
  split
  · rw [show (install p α w).first = attach p α w 3 p.first from rfl, at_layer]
    · simp only [show 3-(3-i.val) = i.val by omega]
    · change a < 2^16 * 2^(3-i.val+1)
      rw [← pow_add,show 16+(3-i.val+1) = 7+(13-i.val) by omega,pow_add]
      exact bound
  split
  · rw [show (install p α w).second = attach p α w 7 p.second from rfl, at_layer]
    · simp only [show 7-(7-i.val) = i.val by omega]
    · change a < 2^12 * 2^(7-i.val+1)
      rw [← pow_add,show 12+(7-i.val+1) = 7+(13-i.val) by omega,pow_add]
      exact bound
  · rw [show (install p α w).third = attach p α w 12 p.third from rfl, at_layer]
    · simp only [show 12-(12-i.val) = i.val by omega]
    · change a < 2^7 * 2^(12-i.val+1)
      rw [show 12-i.val+1 = 13-i.val by omega]
      exact bound

end Fold
/-- The public weights enter only through the initial linear claim.
Folding and adding public claims propagate them independently. -/
def prepare {n : ℕ} (base : Crossing.Input n → Plan) (z : Draws n) :=
  Fold.install (base (Draws.ordinary z)) (Draws.alpha z) (Draws.weights z)

end Ironwood.Privacy.RS.Query
