module
public import Ironwood.Commitment.Address
public import Ironwood.Outer.Block

@[expose] public section
namespace Ironwood.Privacy.Mask
open DriftLab.Binary Ironwood.Commitment.Address

/-- The allocator computes a demand at each fold, then carries at
least half the previous count. The pair records remaining depth and count. -/
def allocate (prev reserve depth : ℕ) (counts : List (ℕ × ℕ)) :=
  (List.range depth).foldl (fun acc i =>
    let n := depth - (i+1)
    let entry := if prev = 0 then 2 else 3 + prev
    let need := 4 + (if i = 0 then entry else 1) + reserve * 2^n + (if n = 0 then 1 else 0)
    let carry := (acc.getLast?.getD (0,0)).2
    acc ++ [(n,max need ((carry+1)/2))]) counts

def schedule := allocate 48 48 5 (allocate 66 48 4 (allocate 0 66 4 []))

theorem size_rs : (schedule.map Prod.snd).sum + 128 = 3597 := by decide +kernel

/-- k folds remain after this one. The schedule is in forward order. -/
def count (k : ℕ) := (schedule[12-k]?.getD (0,0)).2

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

/-- The allocator carries at least half of each preceding prefix.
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
