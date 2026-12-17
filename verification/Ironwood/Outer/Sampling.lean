module
public import Ironwood.Outer.Disclosure
public import Ironwood.Outer.Stages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sample counts include an 18-bit tag. Within each interval use the
largest numerator and the largest remaining deficit, rounding outwards. -/
@[expose] public section
namespace Ironwood.Outer.Disclosure
open DriftLab
noncomputable section

private def Covers (N k w j : ℕ) (a : ℕ) :=
  ∃ u r : ℕ, a ≤ u ∧ 2*w ≤ a-k+r ∧
    u.descFactorial j * r * 2^110 ≤ 2*w * N.descFactorial j

/-- Each endpoint closes one inclusive interval. Its left endpoint
determines how much of the agreement deficit can remain. -/
def checkIntervals (N k w j : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (k + 2*w ≤ lo)
  | lo, hi :: rest =>
    decide (hi.descFactorial j * (2*w - (lo-k)) * 2^110 ≤ 2*w * N.descFactorial j)
      && checkIntervals N k w j (hi+1) rest

private theorem intervals {N k w j a lo : ℕ} {ends : List ℕ}
    (ok : checkIntervals N k w j lo ends) (low : lo ≤ a) (small : a < k + 2*w) :
    Covers N k w j a := by
  induction ends generalizing lo with
  | nil => simp only [checkIntervals,decide_eq_true_eq] at ok; omega
  | cons hi rest ih =>
    simp only [checkIntervals,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : a ≤ hi
    · exact ⟨hi,2*w - (lo-k),h,by omega,ok.1⟩
    · exact ih ok.2 (by omega)

theorem certify {N k w j : ℕ} (pos : 0 < w) (size : j ≤ N)
    (ends : List ℕ) (ok : checkIntervals N k w j 0 ends) :
    Price N k w j Schedule.Q := by
  intro a
  have den : (0:ℝ) < N.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.mpr size
  have ww : (0:ℝ) < 2*w := by positivity
  rw [show (2^18 : ℝ) / Schedule.Q = 1 / 2^110 by norm_num [Schedule.Q]]
  by_cases h : a < k + 2*w
  · obtain ⟨u,r,hi,gap,verified⟩ := intervals ok (Nat.zero_le a) h
    have rem : 1 - min 1 (((a-k : ℕ) : ℝ) / (2*w)) ≤ (r:ℝ)/(2*w) := by
      have gap' : (2:ℝ)*w ≤ ((a-k : ℕ) : ℝ) + r := by exact_mod_cast gap
      rw [sub_le_comm,le_min_iff]
      refine ⟨sub_le_self _ (by positivity),?_⟩
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀ ww,one_mul]
      exact gap'
    have bound := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr (Nat.descFactorial_le j hi)) rem
      (sub_nonneg.mpr (min_le_left _ _)) (by positivity)
    refine (div_le_div_of_nonneg_right bound den.le).trans ?_
    rw [div_le_div_iff₀ den (by positivity),one_mul,← mul_div_assoc,div_mul_eq_mul_div,
        div_le_iff₀' ww]
    exact_mod_cast verified
  · have gap : (2:ℝ)*w ≤ ((a-k : ℕ) : ℝ) := by exact_mod_cast (show 2*w ≤ a-k by omega)
    rw [min_eq_left ((one_le_div ww).mpr gap),sub_self,mul_zero,zero_div]
    positivity

theorem third : Price Third.schedule.positions Third.schedule.cutoff
    Third.schedule.width Third.schedule.queries Schedule.Q :=
  certify (by decide) (by decide) [133,134,136,140] (by decide +kernel)

end
end Ironwood.Outer.Disclosure
