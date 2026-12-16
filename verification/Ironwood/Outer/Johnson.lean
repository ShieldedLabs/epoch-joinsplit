module
public import Ironwood.Outer.Certified
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-! An integer Johnson certificate from determination alone. The terminal
can instead use subset counting when the denominator is nonpositive. -/
@[expose] public section
namespace Ironwood.Outer.Schedule
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {j : ℕ}

/-- Clip each agreement set to exactly j points. Count incidence pairs
at each position and charge the diagonal separately. -/
private theorem moment [DecidableEq I] {H : Type*} (A : Finset H) (s : H → Finset I) (d : ℕ)
    (dj : d ≤ j) (size : ∀ p ∈ A, (s p).card = j)
    (apart : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (s p ∩ s q).card ≤ d) :
    (A.card * j)^2 ≤ Fintype.card I * (A.card * (A.card * d + (j - d))) := by
  let v := fun (p : H) (i : I) => if i ∈ s p then (1 : ℕ) else 0
  let c := fun i => ∑ p ∈ A, v p i
  have total : ∑ i, c i = A.card * j := by
    unfold c
    rw [sum_comm]
    simp [v, sum_congr rfl size]
  have row (p : H) (hp : p ∈ A) :
      ∑ q ∈ A, ∑ i, v p i * v q i ≤ A.card * d + (j - d) := by
    calc
      _ ≤ ∑ q ∈ A, (d + if q = p then j - d else 0) := by
        apply sum_le_sum
        intro q hq
        have eq : ∑ i, v p i * v q i = (s p ∩ s q).card := by
          simp [v, ← ite_and, ← mem_inter, inter_comm]
        rw [eq]
        by_cases e : q = p
        · simp [e,size p hp,Nat.add_sub_of_le dj]
        · simpa [e] using apart p hp q hq (Ne.symm e)
      _ = _ := by simp [sum_add_distrib,hp]
  have square : ∑ i, c i ^ 2 ≤ A.card * (A.card * d + (j - d)) := by
    simp only [c, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply le_trans (b := ∑ _p ∈ A, (A.card * d + (j - d)))
    · exact sum_le_sum fun p hp => by rw [sum_comm]; simpa only [mul_comm] using row p hp
    · simp
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := c)
  rw [total, card_univ, Nat.cast_id] at h
  exact h.trans (Nat.mul_le_mul_left _ square)

theorem of_johnson {F : Type} [Field F] [Fintype F] {a : Schedule}
    {enc : a.Encoder F} {k : ℕ}
    (unique : ∀ S : Finset a.Position, k ≤ S.card → ∀ x y,
      (∀ i ∈ S, enc x i = enc y i) → x = y)
    (dim : k ≤ a.cutoff + 1) (above : a.positions * (k - 1) < (a.cutoff + 1)^2)
    (fits : a.positions * (a.cutoff + 1 - (k - 1)) /
      ((a.cutoff + 1)^2 - a.positions * (k - 1)) ≤ a.scalar) : a.CodeBounds enc := by
  refine ⟨?_,fun S h => unique S (dim.trans h)⟩
  intro word
  let hits (p : a.Column F) := univ.filter fun i => enc p i = word i
  let L := univ.filter fun p => a.cutoff < (hits p).card
  let j := a.cutoff + 1
  have clip (p : a.Column F) := exists_subset_card_eq (s := hits p) (min_le_right j _)
  choose s sub size using clip
  have exactSize (p) (hp : p ∈ L) : (s p).card = j :=
    (size p).trans (min_eq_left (mem_filter.mp hp).2)
  have m := moment L s (k - 1) (by omega : k - 1 ≤ j) exactSize (by
    intro p _ q _ ne
    by_contra! large
    apply ne
    apply unique (s p ∩ s q) (by omega)
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    exact (mem_filter.mp (sub p l)).2.trans (mem_filter.mp (sub q r)).2.symm)
  rw [Fintype.card_fin] at m
  change L.card ≤ _
  apply le_trans _ fits
  by_cases pos : 0 < L.card
  · apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt above)).mpr
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    apply Nat.le_of_mul_le_mul_left _ pos
    convert m using 1 <;> ring
  · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

end Ironwood.Outer.Schedule
