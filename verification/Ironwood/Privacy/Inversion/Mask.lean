module
public import Ironwood.Commitment.Address
public import Ironwood.Outer.Block

@[expose] public section
namespace Ironwood.Privacy.Mask
open DriftLab.Binary Ironwood.Commitment.Address

/-- Free pairs in forward fold order. The terminal column adds 128 masks. -/
def counts : List ℕ := [456,236,124,68,319,194,105,58,216,143,89,62,50]

/-- k counts the folds remaining after this one. -/
def count (k : ℕ) := counts[12-k]?.getD 0

/-- Each fold carries the successor masks at even addresses and adds
a prefix at odd addresses. Placement uses this same predicate. -/
def reserved : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i => if i%2 = 0 then reserved k (i/2) else decide (i/2 < count k)

def marked (k i : ℕ) : Prop := reserved k i = true

theorem odd_slot (k i : ℕ) : marked (k+1) (2*i+1) ↔ i < count k := by
  simp only [marked, reserved, show (2*i+1)/2 = i by omega,
    show (2*i+1)%2 = 1 by omega, one_ne_zero, ite_false, decide_eq_true_eq]

theorem even_slot (k i : ℕ) : marked (k+1) (2*i) ↔ marked k i := by
  simp only [marked, reserved, show (2*i)/2 = i by omega, show (2*i)%2 = 0 by omega, ite_true]

end Ironwood.Privacy.Mask
