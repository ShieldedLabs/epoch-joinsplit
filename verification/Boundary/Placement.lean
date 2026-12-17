import Proofs.Recovery.Coverage
import Ironwood.Composition.Layout
import Ironwood.Privacy.Algebra.Coordinates

/-! A placement is public data, fixed before choosing the statement.
Validate the result of the allocator independently of its search strategy.
The first N entries give a physical address per logical pair (N means
absent). The rest are the 114 pads and three helpers in allocation order. -/
namespace Ironwood.Boundary.Placement
open Ironwood.Composition Ironwood.Privacy

variable (z : Mask.Profile)

def reserved : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, j => decide (j/2 < Mask.count z k) || (j%2 == 0 && reserved k (j/2))

theorem reserved_iff (k j : ℕ) : reserved z k j = true ↔ Mask.marked z k j := by
  induction k generalizing j with
  | zero => simp [reserved, Mask.marked]
  | succ k ih => simp [reserved, Mask.marked, ih]

/-- The reverse index is only a candidate. Checking the left inverse
at every occupied entry suffices, even if this builder changes. -/
private def owners (a : Array ℕ) : Array ℕ := Id.run do
  let mut inv := Array.replicate N size
  for i in [:a.size] do
    inv := inv.setIfInBounds (a.getD i N) i
  return inv

private def valid (inv : Array ℕ) (i j : ℕ) : Bool :=
  if j = N then decide (i < N)
  else decide (13 ≤ i ∧ 16384 ≤ j ∧ j < N) && !reserved z 13 j && inv[j]? == some i

def check (a : Array ℕ) : Bool :=
  a.size == size &&
    let inv := owners a
    (Array.range size).all fun i => valid z inv i (a.getD i N)

structure Checked (profile : Mask.Profile) where
  data : Array ℕ
  ok : check profile data

namespace Checked
variable {z : Mask.Profile} (p : Checked z)

def entry (i : ℕ) := p.data.getD i N

private theorem at_entry (i : ℕ) (h : i < size) :
    valid z (owners p.data) i (p.entry i) := by
  have ok := p.ok
  simp only [check,Bool.and_eq_true,Array.all_eq_true] at ok
  have all := ok.2
  have bound : i < (Array.range size).size := by rw [Array.size_range]; exact h
  have at_i := all i bound
  rw [Array.getElem_range] at at_i
  exact at_i

theorem required (i : ℕ) (lo : N ≤ i) (hi : i < size) : p.entry i ≠ N := by
  intro e
  have ok := p.at_entry i hi
  simp [valid,e,not_lt.mpr lo] at ok

theorem occupied {i : ℕ} (hi : i < size) (used : p.entry i ≠ N) :
    (13 ≤ i ∧ 16384 ≤ p.entry i ∧ p.entry i < N) ∧
      ¬Mask.marked z 13 (p.entry i) ∧ (owners p.data)[p.entry i]? = some i := by
  have ok := p.at_entry i hi
  simpa only [valid,ite_eq_right used,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',beq_iff_eq,← reserved_iff,Bool.not_eq_true,and_assoc] using ok

theorem unique {i k : ℕ} (hi : i < size) (hk : k < size)
    (used : p.entry i ≠ N) (same : p.entry i = p.entry k) : i = k := by
  have left := (p.occupied hi used).2.2
  rw [same] at left
  exact Option.some.inj (left.symm.trans (p.occupied hk (same ▸ used)).2.2)

end Checked
end Ironwood.Boundary.Placement
