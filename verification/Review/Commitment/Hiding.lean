import Review.Commitment.LastKey
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! For each fixed public transcript, one raw key can predict at most
one choice of the secret. Charge the safety of the compression history once,
including the hidden prefixes appended after the observer stops. -/
noncomputable section
namespace Review.Raw.Leaves
open Drift FiatShamir.Blake3 Ironwood Commitment Finset
open scoped Classical BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {I R : Type} (s : Leaves I) [Fintype R] [Nonempty R]
  (x : R → s.Data) (inj : ∀ i, Function.Injective fun r => x r i)

include inj in
private theorem guesses (h : History) :
    (𝔼 r, if ∃ e ∈ h, s.Predicts h e.input (x r) then (1:ℝ) else 0) ≤
      (h.length : ℝ) / Fintype.card R := by
  let P := fun r => ∃ e ∈ h, s.Predicts h e.input (x r)
  let pick := fun r : {r // P r} => (⟨r.2.choose,List.mem_toFinset.mpr r.2.choose_spec.1⟩ : ↥h.toFinset)
  have one : Function.Injective pick := by
    intro a b eq
    have same := congrArg Subtype.val eq
    change a.2.choose = b.2.choose at same
    apply Subtype.ext
    exact s.unique h _ x inj a.2.choose_spec.2 (same.symm ▸ b.2.choose_spec.2)
  have card : Fintype.card {r // P r} ≤ h.length := by
    refine (Fintype.card_le_of_injective pick one).trans ?_
    simpa only [Fintype.card_coe] using List.toFinset_card_le h
  rw [expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (Fintype.card_subtype P ▸ card : (univ.filter P).card ≤ h.length)

variable [Fintype I] (prior : History) (clean : prior.Clean)
include clean

omit [Fintype R] [Nonempty R] in
private theorem unsafeScan (r : R) (g : Algo Answer Bool) (q : ℕ)
    (cap : Boundary.Reference.maxCalls g ≤ q) :
    (𝔼 t : Oracle, bad s.iv (trace (fill prior t) (s.check (x r)) (trace (fill prior t) g prior))) ≤
      (bad s.iv prior + fee (prior.length + q + s.extra)) := by
  have lim (t : Oracle) : (trace t (g.bind fun _ => s.check (x r)) prior).length ≤ prior.length + q + s.extra := by
    rw [trace_bind]
    refine (s.size _ _ _).trans (Nat.add_le_add_right ?_ _)
    exact (length t g prior).trans (Nat.add_le_add_left cap _)
  have bound := unsafeBound s.iv _ prior clean _ lim
  simpa only [trace_bind] using bound

include inj in
theorem hitBound (g : Algo Answer Bool) (q : ℕ) (cap : Boundary.Reference.maxCalls g ≤ q) :
    (𝔼 r, 𝔼 t : Oracle, if (s.slots (x r)).hit (fill prior t) (trace (fill prior t) g prior) then (1:ℝ) else 0) ≤
      ((prior.length + q : ℕ):ℝ) / Fintype.card R + (bad s.iv prior + fee (prior.length + q + s.extra)) := by
  let guess := fun (r : R) (t : Oracle) =>
    if ∃ e ∈ trace (fill prior t) g prior, s.Predicts (trace (fill prior t) g prior) e.input (x r) then (1:ℝ) else 0
  let fail := fun (r : R) (t : Oracle) =>
    bad s.iv (trace (fill prior t) (s.check (x r)) (trace (fill prior t) g prior))
  refine le_trans (b := 𝔼 r, 𝔼 t, (guess r t + fail r t)) ?_ ?_
  · apply expect_le_expect
    intro r _
    apply expect_le_expect
    intro t _
    unfold guess fail bad
    split_ifs <;> norm_num
    rename_i hit miss safe
    exact (miss (s.predict _ _ _ (ran _ g prior (filled _ _)).1 safe hit)).elim
  simp only [expect_add_distrib]
  apply add_le_add
  · rw [expect_comm]
    apply expect_le univ_nonempty
    intro t _
    refine (s.guesses x inj _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    exact (length (fill prior t) g prior).trans (Nat.add_le_add_left cap _)
  · exact expect_le univ_nonempty fun r _ => s.unsafeScan x prior clean r g q cap

variable [DecidableEq I]

include inj in
/-- Every unused leaf is replaced at once. The observer can make
arbitrary adaptive compression queries and compute parent hashes. -/
theorem hide (run : (I → Block) → Algo Answer Bool) (q : ℕ)
    (cap : ∀ z, Boundary.Reference.maxCalls (run z) ≤ q) :
    |(𝔼 r, 𝔼 t : Oracle, if eval (fill prior t) (run ((s.slots (x r)).read (fill prior t))) then (1:ℝ) else 0) -
      (𝔼 z, (run z).expect prior fun _ b => if b then 1 else 0)| ≤
      ((prior.length + q : ℕ):ℝ) / Fintype.card R + (bad s.iv prior + fee (prior.length + q + s.extra)) := by
  rw [← Fintype.expect_const (ι := R) (𝔼 z, (run z).expect prior fun _ b => if b then (1:ℝ) else 0),
    ← expect_sub_distrib]
  refine (abs_expect_le ..).trans ?_
  refine (expect_le_expect (fun r _ => (s.slots (x r)).hide prior run)).trans ?_
  rw [expect_comm]
  exact expect_le univ_nonempty fun z _ => s.hitBound x inj prior clean (run z) q (cap z)

end Review.Raw.Leaves
