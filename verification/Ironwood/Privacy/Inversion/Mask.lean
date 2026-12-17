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

/-- Every terminal entry is marked. Inverting a fold carries these marks
to even positions and marks both entries of each free pair. -/
def marked : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, i => i/2 < count k ∨ (i%2 = 0 ∧ marked k (i/2))

theorem odd_slot (k i : ℕ) : marked (k+1) (2*i+1) ↔ i < count k := by
  rw [marked,show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]
  simp

theorem even_slot (k i : ℕ) : marked (k+1) (2*i) ↔ i < count k ∨ marked k i := by
  rw [marked,show (2*i)/2 = i by omega,show (2*i)%2 = 0 by omega]
  simp

/-- Each prefix carries at least half of each preceding prefix.
Consequently an even address is marked exactly when its child is. -/
theorem even_iff {k : ℕ} (hk : k < 13) (i : ℕ) :
    marked (k+1) (2*i) ↔ marked k i := by
  rw [even_slot,or_iff_right_iff_imp]
  intro hi
  cases k with
  | zero => trivial
  | succ k =>
    have carry : ∀ j : Fin 12, count (j.val+1) ≤ 2 * count j.val := by decide +kernel
    have bound : count (k+1) ≤ 2 * count k := carry ⟨k,by omega⟩
    exact Or.inl (by omega : i/2 < count k)

end Ironwood.Privacy.Mask
