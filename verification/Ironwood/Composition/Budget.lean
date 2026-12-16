module
public import Ironwood.Composition.Knowledge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Replace the detailed fees with a bound in the length of the shared
ideal log. Raw compression trials and structured trials are counted together. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Outer.Family Online Finset
open scoped Classical

private theorem trial (i : Masked) : rate i ≤ 1 / 2^128 := by
  rw [rate_eq]
  rcases i.publicKey.1 with e|⟨j,k⟩
  · cases e with
    | later a =>
      rcases a with a|h|u
      · simp only [Inner.cost]; split <;> norm_num [work,Inner.target128]
      · norm_num [Inner.cost,work,Inner.target128]
      · contradiction
    | packet _ | mix _ _ | skip _ => norm_num [Inner.cost,work,Inner.target128]
  · simp only [Inner.cost]; split <;> norm_num [work,Inner.target128]

private theorem weighted {Q : Type} {O : Q → Type} (r : Q → ℝ)
    (le : ∀ i, r i ≤ 1 / 2^128) (l : DriftLab.Log O) :
    DriftLab.Log.weightedCount r l ≤ (l.length : ℝ) / 2^128 := by
  induction l with
  | nil => simp [DriftLab.Log.weightedCount]
  | cons e l ih =>
    change r e.input + DriftLab.Log.weightedCount r l ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_div,add_comm]
    exact add_le_add ih (le _)

private theorem lengths {C : Type} [Fintype C] {K : C → Type} {O : ∀ c, K c → Type}
    (h : History O) :
    ∑ i, (slice h i).length = h.length := by
  induction h using List.reverseRecOn with
  | nil => simp [slice]
  | append_singleton h e ih =>
    obtain ⟨⟨b,i⟩,x⟩ := e
    rw [List.length_append,List.length_singleton,← ih,← add_sum_erase _ _ (mem_univ b),
      ← add_sum_erase _ (fun j => (slice h j).length) (mem_univ b),same]
    have rest : ∑ j ∈ univ.erase b, (slice (h ++ [⟨⟨b,i⟩,x⟩]) j).length =
        ∑ j ∈ univ.erase b, (slice h j).length := by
      apply sum_congr rfl
      intro j hj
      rw [other h x (show b ≠ j from (mem_erase.mp hj).1.symm)]
    rw [rest,List.length_append,List.length_singleton]
    omega

theorem structured_only (h : Online.Log) :
    (attempts h : ℝ) / 2^128 + Book.total charge h + (Online.raw h).length / (2:ℝ)^128 ≤
      (h.length : ℝ) / 2^128 := by
  have all : attempts h = ∑ i, count h i := by
    rw [← sum_erase_add _ _ (mem_univ Context.raw)]
    exact (Nat.add_zero _).symm
  have raw_sum : ((Online.raw h).length : ℝ) = ∑ i : Context,
      if i = .raw then ((slice h i).length : ℝ) else 0 := by simp [Online.raw]
  unfold Book.total
  rw [← lengths h, all, raw_sum,
    Nat.cast_sum,Nat.cast_sum,Finset.sum_div,Finset.sum_div,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases i with
  | inner a p =>
    simp [count]
    exact weighted rate trial (slice h (.inner a p))
  | bridge a p =>
    simp [count]
    apply weighted price
    intro i; cases i <;> norm_num [price]
  | raw => simp [count,charge]
  | _ => simp [count,charge]

theorem structured (h : Online.Log) :
    (attempts h : ℝ) / 2^128 + Book.total charge h ≤ (h.length : ℝ) / 2^128 :=
  le_trans (le_add_of_nonneg_right (by positivity)) (structured_only h)

private theorem roots (h : Online.Log) : (exposed h).card ≤ 3*h.length := by
  induction h using List.reverseRecOn with
  | nil => simp [exposed]
  | append_singleton h e ih =>
    obtain ⟨⟨b,i⟩,x⟩ := e
    rw [exposed_append,List.length_append,List.length_singleton]
    have cap : b.roots.card ≤ 3 := by
      have two (x y : FiatShamir.Blake3.Digest) : (#{x,y} : ℕ) ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      have three (x y z : FiatShamir.Blake3.Digest) : (#{x,y,z} : ℕ) ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (two y z) 1)
      cases b with
      | second a b => exact (two _ _).trans (by decide)
      | third a b c | terminal a b c => exact three _ _ _
      | _ => simp [Context.roots]
    exact (card_union_le _ _).trans (by omega)

private theorem guesses (h : Online.Log) :
    exposure h ≤ 2 * (h.length : ℝ) * (h.length + 1) / 2^256 := by
  induction h using List.reverseRecOn with
  | nil => simp [exposure,DriftLab.Log.sumFresh]
  | append_singleton h e ih =>
    have cap : ((guessesAt h).card : ℝ) ≤ 3 * h.length := by
      exact_mod_cast (card_filter_le _ _).trans (roots h)
    have single : Online.fee h e ≤ 3 * (h.length : ℝ) / 2^256 := by
      obtain ⟨⟨c,k⟩,a⟩ := e
      cases c with
      | raw => exact div_le_div_of_nonneg_right cap (by positivity)
      | _ => simp only [Online.fee]; positivity
    rw [show exposure (h ++ [e]) = exposure h + Online.fee h e by
          simp [exposure,DriftLab.Log.sumFresh],List.length_append,List.length_singleton,
        Nat.cast_add,Nat.cast_one]
    apply (add_le_add ih single).trans
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) h.length]

def ceiling (n : ℕ) : ℝ := (n : ℝ) / 2^128 + 4 * n * (n + 1) / 2^256

theorem bound_le (h : Online.Log) : bound h ≤ ceiling h.length := by
  have n : ((raw h).length : ℝ) ≤ h.length := by
    exact_mod_cast (List.length_filterMap_le (f := select Context.raw) (l := h))
  have ch : Commitment.cost (raw h) ≤ 2 * (h.length : ℝ) * (h.length + 1) / 2^256 := by
    unfold Commitment.cost
    dsimp only
    rw [← mul_assoc]
    gcongr
  unfold bound Online.bound ceiling
  linarith only [ch,guesses h,structured h]

theorem ceiling_mono : Monotone ceiling := by
  intro a b h
  unfold ceiling
  gcongr

theorem Adaptive.budget (f : Adaptive.Policy) {s : Setup} (ok : Valid s)
    {X : Type} (p : Algo Online.Oracle X) :
    p.prob (fun h _ => Adaptive.Failure f s h) ≤ p.expect [] (fun h _ => ceiling h.length) :=
  (Adaptive.knowledge f ok p).trans (p.expect_mono _ _ _ (fun l _ => bound_le l))

end Ironwood.Composition
