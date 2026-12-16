import Boundary.Counters

/-! Tighten the separate completeness estimate for the 64-draw sampler.
A failed tape is determined by k representative indices, their values,
and the choice of a representative for each remaining index. -/
noncomputable section
namespace Ironwood.Verifier.Positions
open Finset Ironwood.Outer
open scoped BigOperators

variable {I : Type} [DecidableEq I] [Fintype I] {k m : ℕ}

theorem dictionary (fits : k ≤ m) :
    #{t : Fin m → I | (select (k+1) t).card < k+1} ≤
      m.choose k * (Fintype.card I ^ k * k ^ (m-k)) := by
  classical
  let build (s : Finset (Fin m)) (z : (s → I) × (↥sᶜ → s)) (i : Fin m) :=
    if h : i ∈ s then z.1 ⟨i,h⟩ else z.1 (z.2 ⟨i,mem_compl.mpr h⟩)
  let tapes (s : Finset (Fin m)) := univ.image (build s)
  let sets := powersetCard k (univ : Finset (Fin m))
  have bound : #(sets.biUnion tapes) ≤ _ := card_biUnion_le_card_mul sets tapes
      (Fintype.card I ^ k * k ^ (m-k)) (by
    intro s hs
    have sz := (mem_powersetCard.mp hs).2
    exact card_image_le.trans (by simp [sz])
  )
  rw [show #sets = m.choose k by simp [sets]] at bound
  apply le_trans _ bound
  apply card_le_card
  intro t bad
  let vals := select (k+1) t
  have values : vals = (List.ofFn t).toFinset := by
    simpa [vals,select] using full (k := k+1) ∅ (List.ofFn t) (mem_filter.mp bad).2
  have seen (i : Fin m) : t i ∈ vals := by
    rw [values]
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have onto (v : vals) : ∃ i, t i = v.val := by
    have hit : v.val ∈ (List.ofFn t).toFinset := by simpa only [← values] using v.property
    exact List.mem_ofFn.mp (List.mem_toFinset.mp hit)
  choose rep eq using onto
  obtain ⟨s,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ (univ.image rep))
    (n := k) (card_image_le.trans (by
      rw [card_univ,Fintype.card_coe]
      exact Nat.le_of_lt_succ (mem_filter.mp bad).2)) (by simpa using fits)
  let ref (i : ↥sᶜ) : s := ⟨rep ⟨t i,seen i⟩,sub (mem_image_of_mem rep (mem_univ _))⟩
  refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  refine mem_image.mpr ⟨(fun i => t i,ref),mem_univ _,?_⟩
  funext i
  dsimp only [build]
  split
  · rfl
  · exact eq ⟨t i,seen i⟩

private theorem at_stage (s : Schedule) (k b : ℕ) (he : s.queries = k+1)
    (fits : k ≤ 64)
    (cert : Nat.choose 64 k * (s.positions ^ k * k ^ (64-k)) * 2^b ≤ s.positions^64) :
    exhaustion (Fin s.positions) s.queries 64 ≤ 1 / 2^b := by
  have : NeZero s.positions := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  have pos := Fintype.card_pos (α := Fin s.positions)
  rw [he,exhaustion,expect_eq_sum_div_card,sum_boole,card_univ,Fintype.card_fun,Fintype.card_fin 64,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← Fintype.card_fin s.positions] at cert
  exact_mod_cast (Nat.mul_le_mul_right (2^b) (dictionary (I := Fin s.positions) fits)).trans cert

theorem stages :
    exhaustion (Fin First.schedule.positions) First.schedule.queries 64 ≤ 1 / 2^93 ∧
    exhaustion (Fin Second.schedule.positions) Second.schedule.queries 64 ≤ 1 / 2^285 ∧
    exhaustion (Fin Third.schedule.positions) Third.schedule.queries 64 ≤ 1 / 2^701 := by
  refine ⟨at_stage _ 55 _ rfl (by decide) ?_,at_stage _ 37 _ rfl (by decide) ?_,
    at_stage _ 10 _ rfl (by decide) ?_⟩
  all_goals rw [Nat.choose_eq_factorial_div_factorial (by decide)]; decide +kernel
end Ironwood.Verifier.Positions

namespace Ironwood.Boundary.Counters
open Security Ironwood.Verifier.Positions Ironwood.Outer
theorem stages_bound {v : Verify} {u : Setup} (limits : VerifierLimits v u)
    {a : Game (Public × Proof)} {q : ℕ} (cap : a.within q) :
    let g := Raw.run v u a
    let n : ℝ := ↑(q + verifierCalls)
    risk g (runsOut First.schedule (by decide)) ≤ n * (1 / 2^93) ∧
    risk g (runsOut Second.schedule (by decide)) ≤ n * (1 / 2^285) ∧
    risk g (runsOut Third.schedule (by decide)) ≤ n * (1 / 2^701) := by
  have atStage (s : Schedule) (fits : s.logN ≤ 64) {d : ℝ}
      (le : exhaustion (Fin s.positions) s.queries 64 ≤ d) :
      risk (Raw.run v u a) (runsOut s fits) ≤ ((q + verifierCalls : ℕ) : ℝ) * d :=
    (exhaustion_bound limits cap fits s.queries).trans
      (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
  exact ⟨atStage _ _ stages.1, atStage _ _ stages.2.1, atStage _ _ stages.2.2⟩

end Ironwood.Boundary.Counters
