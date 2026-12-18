import Review.Rank.PositionColumn

/-! A rank check is exactly the ability to prescribe the old readings
while keeping the new openings fixed. Eliminate the last occupied pivot
first. Below the first pivot the new openings determine each lane. -/
noncomputable section
namespace Review.Fields.Tests
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete
open Query.Fold Polynomial Drift.Coding
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 350000
open Submodule
variable {i : Fin 13} (c : Sites (stage i)) (order : Ordered c.code)
  {u : ℕ} (old : Grid i →ₗ[F] (Fin u → F))

private theorem unique_peak : Function.Injective (peak (i := i)) := by
  intro a b eq
  obtain ⟨h,k⟩ := Prod.mk.inj ((addressOf i).injective eq)
  exact Prod.ext (Subtype.ext k) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

private def entry (x : Grid i) (a : Pivot i) := x a.1.val (level a)

include order in
private theorem quiet (x : Grid i) (lo : Low x) (z : openings c x = 0)
    (silent : ∀ a, entry x a = 0) : x = 0 := by
  funext l
  have pos := (dimensions i).1
  have high (j : Fin (Height i)) (large : (stage i).queries ≤ j.val) : x l j = 0 := by
    by_cases h : (recovery i).lanes ≤ l.val ∨ (recovery i).low ≤ j.val
    · exact lo _ _ h
    push Not at h
    let a : Pivot i := (⟨l,h.1⟩,⟨j.val - (stage i).queries,by unfold spare; omega⟩)
    have eq : level a = j := Fin.ext (Nat.add_sub_of_le large)
    rw [← eq]
    exact silent a
  have deg : (c.code.basis (padded (x l))).val.natDegree ≤ (stage i).queries - 1 := by
    apply order
    intro j ge
    unfold padded
    split
    · exact high _ (by dsimp; omega)
    rfl
  have pad : padded (s := stage i) (0 : Fin (Height i) → F) = 0 := by funext j; simp [padded]
  change x l = 0
  apply (interpolate c order pos (dimensions i).2.2.1).injective
  apply Prod.ext
  · change openings c x l = _
    simp [z,readings,pad]
    rfl
  funext k
  simp [readings,pad,coeff_eq_zero_of_natDegree_lt
    (show (c.code.basis (padded (x l))).val.natDegree < (stage i).queries + k.val by omega)]

private theorem minor (h : ⊤ ≤ span F (Set.range (fun a => old (column c order a)))) :
    FullRank c old order := by
  let v := fun a => old (column c order a)
  obtain ⟨κ,select,inj,same,li⟩ := exists_linearIndependent' F v
  let : Fintype κ := Fintype.ofInjective select inj
  have size : Fintype.card κ = u := by
    simpa using (Module.finrank_eq_card_basis (Module.Basis.mk li (by rw [same]; exact h))).symm
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨select ∘ e,?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_col_iff_isUnit]
  exact li.comp e e.injective

private theorem generates (n : ℕ) (x : Grid i) (lo : Low x) (z : openings c x = 0)
    (bound : ∀ a, n ≤ (peak a).val → entry x a = 0) :
    old x ∈ span F (Set.range (fun a => old (column c order a))) := by
  induction n generalizing x with
  | zero =>
    rw [quiet c order x lo z (fun a => bound a (Nat.zero_le _)),map_zero]
    exact zero_mem _
  | succ n ih =>
    by_cases hit : ∃ a : Pivot i, (peak a).val = n
    · obtain ⟨a,ha⟩ := hit
      let d := column c order a
      obtain ⟨low,zero⟩ := column_ok c order a
      let r := -entry x a / entry d a
      have step : old (x + r • d) ∈ span F (Set.range (fun b => old (column c order b))) := by
        apply ih
        · intro l j h
          simp [lo l j h,d,low l j h]
        · funext l q
          change readingAt c l q (x + r • d) = 0
          rw [map_add,map_smul,show readingAt c l q x = 0 from congrFun (congrFun z l) q,
            show readingAt c l q d = 0 from congrFun (congrFun zero l) q,smul_zero,add_zero]
        intro b hb
        change entry x b + r * entry d b = 0
        by_cases e : (peak b).val = n
        · have eq : b = a := unique_peak (Fin.ext (e.trans ha.symm))
          rw [eq,show r * entry d a = -entry x a from div_mul_cancel₀ _ (column_peak c order a),
            add_neg_cancel]
        have lt : (peak a).val < (peak b).val := by omega
        rw [bound b (by omega),show entry d b = 0 from column_before c order a _ _ lt,
          mul_zero,add_zero]
      rw [map_add,map_smul] at step
      exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ r
        (subset_span (Set.mem_range_self a)))).mp step
    apply ih x lo z
    intro a ha
    exact bound a (lt_of_le_of_ne ha (Ne.symm (fun eq => hit ⟨a,eq⟩)))

theorem rank_iff : FullRank c old order ↔ PositionTest c old := by
  refine ⟨FullRank.test c order old,fun test => minor c order old ?_⟩
  intro y _
  obtain ⟨x,lo,z,rfl⟩ := test y
  exact generates c order old (recovery i).prefixSize x lo z
    (fun a h => False.elim (not_le.mpr (peak a).isLt h))

end Review.Fields.Tests
