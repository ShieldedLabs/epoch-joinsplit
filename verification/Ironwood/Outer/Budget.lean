module
public import Ironwood.Outer.Oracle
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the size of the candidate pool to an adaptive probe budget.
There are two separate estimates. Fresh points control the sum over all
endpoint replies. The tag controls the cost of any one nonce trial.
The final theorem combines them for any stage shape. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Budget
open DriftLab Binary Folding Coding Finset
open scoped Classical BigOperators

variable {F I : Type} [Field F] [Fintype F] [Fintype I] {s : Shape} {n : ℕ}
  (v : View F I s.m s.depth) (x : State F s (n+1)) (a : Packet F s)
  (w : Weights F n (s.fresh n)) {B K : ℝ}

/-- Reserve enough for every endpoint vector before one is selected. -/
theorem fresh (six : 6 ≤ B)
    (width : ((Fintype.card I - v.cutoff : ℕ) : ℝ) / v.width.val ≤ B)
    (pin : v.ambiguity s.depth (fun i => (x.pins i).point) = 0)
    (pool : (poolSize v x a : ℝ) ≤ K)
    (points : 128 * ((((n : ℝ) + s.m) / q F)^s.fresh n * K^3) ≤ 3 * B * (B - 1)) :
    128 * (𝔼 p, ∑ e, excess B (gain v x a p e w)) ≤ 1 := by
  have pos : 0 < 3 * B * (B - 1) := by
    have : 0 < B - 1 := by linarith
    have : 0 < B := by linarith
    positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one,mul_left_comm]
  apply le_trans _ points
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (fresh_bound v x a w six width pin).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pool 3) (by positivity))

/-- The raw tag budget covers the ramp and, on interior folds, mixing.
The remaining excess is shared among the nonces for this reply. -/
theorem trial (pool : (poolSize v x a : ℝ) ≤ K)
    (tag : B + (if n = 0 then 0 else K / q F) ≤ 2^s.workBits)
    (p : Points F s n) (e : Reply F s n) :
    max 0 (q F * (𝔼 c, increase v x a p e c) - 1) ≤
      excess B (gain v x a p e w) / 2^s.workBits := by
  apply max_le (div_nonneg (le_max_left ..) (by positivity))
  apply sub_le_iff_le_add'.mpr
  apply (le_div_iff₀' (qpos F)).mp
  apply (close_bound v x a p e w B).trans
  rw [div_right_comm,add_div]
  apply div_le_div_of_nonneg_right _ (qpos F).le
  apply add_le_add_left
  apply (div_le_one (by positivity)).mpr
  apply le_trans _ tag
  apply add_le_add_right
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right pool (qpos F).le

/-- The nonce space has 128 times as many elements as the tag space. -/
theorem nonce_sum (s : Shape) (E : ℝ) :
    (∑ _ : Nonce s, E / 2^s.workBits) = 128 * E := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have h : (2 : ℝ)^s.workBits ≠ 0 := by positivity
  rw [mul_comm ((2 : ℝ)^s.workBits),mul_assoc,mul_div_cancel₀ _ h]
  norm_num

/-- One shared bound for all replies and nonces, including abandoned attempts. -/
theorem probe (six : 6 ≤ B)
    (width : ((Fintype.card I - v.cutoff : ℕ) : ℝ) / v.width.val ≤ B)
    (pin : v.ambiguity s.depth (fun i => (x.pins i).point) = 0)
    (pool : (poolSize v x a : ℝ) ≤ K)
    (points : 128 * ((((n : ℝ) + s.m) / q F)^s.fresh n * K^3) ≤ 3 * B * (B - 1))
    (tag : B + (if n = 0 then 0 else K / q F) ≤ 2^s.workBits) :
    (𝔼 p, ∑ k : Reply F s n × Nonce s,
      max 0 (q F * (𝔼 c, increase v x a p k.1 c) - 1)) ≤ 1 := by
  obtain ⟨weights⟩ : Nonempty (Weights F n (s.fresh n)) := by
    cases n <;> simp only [Weights] <;> infer_instance
  have bound := fresh v x a weights six width pin pool points
  rw [mul_expect] at bound
  apply le_trans _ bound
  refine expect_le_expect fun p _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← nonce_sum s]
  exact sum_le_sum fun _ _ => trial v x a weights pool tag p e

end Ironwood.Outer.Budget
