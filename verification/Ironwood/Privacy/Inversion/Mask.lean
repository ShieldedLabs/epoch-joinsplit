module
public import Ironwood.Commitment.Address
public import Ironwood.Outer.Block

@[expose] public section
namespace Ironwood.Privacy.Mask
open DriftLab.Binary Ironwood.Commitment.Address

/-- Both profiles use the same folding schedule. These are the counts
of free pairs at each fold in execution order. -/
inductive Profile where
  | standard
  | tight
  deriving DecidableEq

def Profile.size : Profile → ℕ
  | .standard => 3597
  | .tight => 2248

def counts : Profile → List ℕ
  | .standard => [534,269,137,72,457,229,115,58,823,412,206,103,54]
  | .tight => [456,236,124,68,319,194,105,58,216,143,89,62,50]

variable (z : Profile)

def count (k : ℕ) := (counts z)[12-k]?.getD 0

/-- Every terminal entry is marked. Inverting a fold carries these marks
to even positions and marks both entries of each free pair. -/
def marked : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, i => i/2 < count z k ∨ (i%2 = 0 ∧ marked k (i/2))

theorem odd_slot (k i : ℕ) : marked z (k+1) (2*i+1) ↔ i < count z k := by
  rw [marked,show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]
  simp

theorem even_slot (k i : ℕ) : marked z (k+1) (2*i) ↔ i < count z k ∨ marked z k i := by
  rw [marked,show (2*i)/2 = i by omega,show (2*i)%2 = 0 by omega]
  simp

/-- Both profiles carry at least half of each preceding prefix.
Consequently an even address is marked exactly when its child is. -/
theorem even_iff {k : ℕ} (hk : k < 13) (i : ℕ) :
    marked z (k+1) (2*i) ↔ marked z k i := by
  rw [even_slot,or_iff_right_iff_imp]
  intro hi
  cases k with
  | zero => trivial
  | succ k =>
    have carry : ∀ j : Fin 12, count z (j.val+1) ≤ 2 * count z j.val := by cases z <;> decide +kernel
    have bound : count z (k+1) ≤ 2 * count z k := carry ⟨k,by omega⟩
    exact Or.inl (by omega : i/2 < count z k)

end Ironwood.Privacy.Mask
