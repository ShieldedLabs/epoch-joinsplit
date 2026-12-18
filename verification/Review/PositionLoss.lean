import Review.RankCriterion
import Review.RankBound
import Review.RoundLoss

/-! Fix the last two samples before averaging over the first. This
avoids an independence assumption at the middle commitment. -/
noncomputable section
namespace Review.Fields.Tests
open DriftLab Ironwood Outer Finset
open Privacy.RS Privacy.RS.Concrete
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
attribute [local irreducible] Finset.expect
open Query Offline Columns

theorem eligible_iff (xs : Query.Positions) :
    Query.Sender.Eligible xs ↔ ∀ i, Fold.FullRank ⟨(Fold.profile i).val,Query.Sender.atFold xs i⟩
      (Query.Sender.inheritedAt xs i) (Fold.profile i).property := by
  unfold Query.Sender.Eligible
  apply forall_congr'
  intro i
  exact (rank_iff (i := i) ⟨(Fold.profile i).val,Query.Sender.atFold xs i⟩
    (Fold.profile i).property (Query.Sender.inheritedAt xs i)).symm

private theorem eligible (x : Sample S₁) (y : Sample S₂) (z : Sample S₃)
    (a : Columns.Rank (i := 4) ⟨(Fold.profile 4).val,y⟩ (Fold.profile 4).property Outer.RS.primary x)
    (b : Columns.Rank (i := 8) ⟨(Fold.profile 8).val,z⟩ (Fold.profile 8).property Outer.RS.secondary y) :
    Query.Sender.Eligible (x,y,z) := by
  apply (eligible_iff _).mpr
  intro i
  by_cases hit : i = 4
  · subst i; exact a
  by_cases last : i = 8
  · subst i; exact b
  have empty : Fold.inherited i = 0 := by
    rw [Fold.inherited,ite_eq_right (show i.val ≠ 4 from fun e => hit (Fin.ext e)),
      ite_eq_right (show i.val ≠ 8 from fun e => last (Fin.ext e))]
  let : IsEmpty (Fin (Fold.inherited i)) := by rw [empty]; infer_instance
  exact ⟨isEmptyElim,by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩

private theorem join {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : X → Y → Prop) (Q : Y → Prop) (R : X → Y → Prop)
    (ok : ∀ x y, P x y → Q y → R x y)
    {a b : ℝ} (le : a ≤ 1) (left : ∀ y, (𝔼 x, miss (P x y)) ≤ a)
    (right : (𝔼 y, miss (Q y)) ≤ b) :
    (𝔼 x, 𝔼 y, miss (R x y)) ≤ a + (1-a)*b := by
  rw [expect_comm]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr le)) _)
  rw [mul_expect,← Fintype.expect_const (ι := Y) a,← expect_add_distrib]
  simp only [Fintype.expect_const]
  apply expect_le_expect
  intro y _
  by_cases h : Q y
  · simp only [miss,h,not_true,ite_false,mul_zero,add_zero]
    refine le_trans ?_ (left y)
    apply expect_le_expect
    intro x _
    by_cases p : P x y
    · simp [miss,p,ok x y p h]
    simp [miss,p]; split <;> simp
  simp only [miss,h,not_false_eq_true,ite_true,mul_one,add_sub_cancel]
  apply expect_le univ_nonempty
  intro x _
  split <;> simp

theorem positionLoss_le :
    positionLoss ≤ 38844 / 2^20 + (1 - 38844 / 2^20) * (15004 / 2^18) := by
  unfold positionLoss
  rw [← univ_product_univ,expect_product]
  let P := fun x (yz : Sample S₂ × Sample S₃) =>
    Columns.Rank (i := 4) ⟨(Fold.profile 4).val,yz.1⟩ (Fold.profile 4).property Outer.RS.primary x
  let Q := fun yz : Sample S₂ × Sample S₃ =>
    Columns.Rank (i := 8) ⟨(Fold.profile 8).val,yz.2⟩ (Fold.profile 8).property Outer.RS.secondary yz.1
  refine join P Q _ (fun x yz => eligible x yz.1 yz.2) (by norm_num) (fun yz => Columns.first yz.1) ?_
  rw [← univ_product_univ,expect_product,expect_comm]
  exact expect_le univ_nonempty fun z _ => Columns.second z

/-- Round up once, with room for the other losses in either experiment. -/
theorem rounded : 1890 / 2^128 + positionLoss ≤ 9216 / 100000 :=
  (add_le_add_right positionLoss_le _).trans (by norm_num)

theorem honestBound (r : ℝ) : 255 / 2^128 + r + positionLoss ≤ 9216 / 100000 + r := by
  rw [add_right_comm]
  exact add_le_add_left ((add_le_add_left (by norm_num) positionLoss).trans rounded) _

end Review.Fields.Tests
