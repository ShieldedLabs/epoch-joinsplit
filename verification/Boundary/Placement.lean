import Proofs.Recovery.Coverage
import Ironwood.Composition.Layout
import Ironwood.Privacy.Algebra.Coordinates

/-! A placement is public data, fixed before the sender runs.
Validate the result of the allocator independently of its search strategy.
The first N entries give a physical address per logical pair (N means
absent). The rest are the 114 pads and three helpers in allocation order. -/
namespace Ironwood.Boundary.Placement
open Ironwood.Composition Ironwood.Privacy

/-- Pads and helpers must be present. Occupied addresses avoid the public
prefix and mask, and no two logical entries share an address. -/
structure Checked where
  data : Array ℕ
  length : data.size = size
  required : ∀ i, N ≤ i → i < size → data.getD i N ≠ N
  occupied : ∀ {i}, i < size → data.getD i N ≠ N →
    (13 ≤ i ∧ 16384 ≤ data.getD i N ∧ data.getD i N < N) ∧ ¬Mask.marked 13 (data.getD i N)
  unique : ∀ {i k}, i < size → k < size → data.getD i N ≠ N → data.getD i N = data.getD k N → i = k

def Checked.entry (p : Checked) (i : ℕ) := p.data.getD i N

/-- The reverse index is only a candidate. Checking the left inverse
at every occupied entry suffices, even if this builder changes. -/
private def owners (a : Array ℕ) : Array ℕ := Id.run do
  let mut inv := Array.replicate N size
  for i in [:a.size] do
    inv := inv.setIfInBounds (a.getD i N) i
  return inv

private def valid (inv : Array ℕ) (i j : ℕ) : Bool :=
  if j = N then decide (i < N)
  else decide (13 ≤ i ∧ 16384 ≤ j ∧ j < N) && !Mask.reserved 13 j && inv[j]? == some i

def check (a : Array ℕ) : Bool :=
  a.size == size &&
    let inv := owners a
    (Array.range size).all fun i => valid inv i (a.getD i N)

/-- Each successful check supplies exactly the original table. -/
def ofCheck (a : Array ℕ) (ok : check a) : Checked := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true] at ok
  have at_entry (i : ℕ) (hi : i < size) : valid (owners a) i (a.getD i N) := by
    have h := ok.2 i (by simpa using hi)
    rwa [Array.getElem_range] at h
  have used {i : ℕ} (hi : i < size) (ne : a.getD i N ≠ N) :
      (13 ≤ i ∧ 16384 ≤ a.getD i N ∧ a.getD i N < N) ∧
        ¬Mask.marked 13 (a.getD i N) ∧ (owners a)[a.getD i N]? = some i := by
    simpa only [valid,ite_eq_right ne,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',beq_iff_eq,Mask.marked,Bool.not_eq_true,and_assoc] using at_entry i hi
  refine ⟨a,ok.1,?_,?_,?_⟩
  · intro i lo hi eq
    have h := at_entry i hi
    simp [valid,eq,not_lt.mpr lo] at h
  · intro i hi ne
    exact ⟨(used hi ne).1,(used hi ne).2.1⟩
  · intro i k hi hk ne same
    have left := (used hi ne).2.2
    rw [same] at left
    exact Option.some.inj (left.symm.trans (used hk (same ▸ ne)).2.2)

theorem ofCheck_data (a : Array ℕ) (ok : check a) : (ofCheck a ok).data = a := rfl

end Ironwood.Boundary.Placement
