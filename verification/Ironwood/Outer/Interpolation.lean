module
public import Ironwood.Outer.Third
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The last stage uses polynomial interpolation. Each candidate owns a disjoint family
of k-subsets of the agreeing positions. Counting these subsets yields the
scalar bound for every received word, with no random setup hypothesis. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Finset
open scoped Classical

/-- Every candidate with at least A hits contributes at least A.choose k
sets. Interpolation ensures that no other candidate can use any of them. -/
theorem count_agreements {I X Y : Type} [Fintype I] [Fintype X]
    (encode : X → I → Y) {k A : ℕ}
    (unique : ∀ S : Finset I, k ≤ S.card → ∀ x y,
      (∀ i ∈ S, encode x i = encode y i) → x = y) (received : I → Y) :
    #{x | A ≤ #{i | encode x i = received i}} * A.choose k ≤ (Fintype.card I).choose k := by
  let hits (x : X) := univ.filter fun i => encode x i = received i
  let candidates := univ.filter fun x => A ≤ (hits x).card
  let sets (x : X) := (hits x).powersetCard k
  have disjoint : (↑candidates : Set X).PairwiseDisjoint sets := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro S hx hy
    obtain ⟨sx,size⟩ := mem_powersetCard.mp hx
    obtain ⟨sy,_⟩ := mem_powersetCard.mp hy
    apply ne
    apply unique S size.ge
    intro i hi
    exact (mem_filter.mp (sx hi)).2.trans (mem_filter.mp (sy hi)).2.symm
  have sub : candidates.biUnion sets ⊆ univ.powersetCard k := by
    intro S h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩
  have le := card_le_card sub
  rw [card_biUnion disjoint,card_powersetCard,card_univ] at le
  apply le_trans _ le
  change candidates.card * A.choose k ≤ _
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [show sets x = (hits x).powersetCard k from rfl,card_powersetCard]
  exact Nat.choose_le_choose _ (mem_filter.mp hx).2

namespace Third
variable {F D : Type} [Field F] [Fintype F]
  (encode : Column F →ₗ[F] (Position → F))

def Interpolates := ∀ S : Finset Position, 128 ≤ S.card → ∀ x y,
  (∀ i ∈ S, encode x i = encode y i) → x = y

theorem list_size : (2^logN).choose 128 ≤ 2^1428 * Nat.choose 134 128 := by
  rw [Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option exponentiation.threshold 1428 in
theorem of_interpolation (h : Interpolates encode) : CodeBounds encode := by
  constructor
  · intro y
    have le := count_agreements (A := 134) (fun x i => encode x i) h y
    rw [Fintype.card_fin] at le
    have bound := Nat.le_of_mul_le_mul_right (le.trans list_size) (Nat.choose_pos (by decide))
    exact bound
  · intro S size
    exact h S (le_trans (show 128 ≤ 134 by decide) size)

variable (word : schedule.Word F) (O : D → Type)
  [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

theorem sound_of_interpolation (card : Fintype.card F = Schedule.Q)
    (h : Interpolates encode) : Accounted (stage encode word O) (Log.weightedCount price) :=
  sound card encode word O (of_interpolation encode h)

end Third
end Ironwood.Outer
