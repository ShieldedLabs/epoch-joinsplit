import Privacy.Minor

/-!
# From local equations to a global solution

We solve one fold at a time, starting at the end. Each free direction
must leave later answers unchanged. Lean combines these individual
changes to realize any prescribed output.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Matrix
open scoped Classical

variable {k : ℕ} {r d : Fin k → ℕ} {Y : Type} {observe : Masks → Y}
  {A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) F}

/-- Each step has direct coordinates (interpolation) and residual forms
on the free space. These equations hold before assuming any rank.
No inverse for the change of coordinates 'read' is required. -/
structure Steps (size : ℕ) (observe : Masks → Y) (A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) F)
    (move : ∀ i, Fin (d i) → Masks) where
  direct : Fin k → ℕ
  count : ∑ i, (direct i + r i) = size
  read : Y → ∀ i, (Fin (direct i) → F) × (Fin (r i) → F)
  effect : ∀ i, Masks →ₗ[F] (Fin (direct i) → F) × (Fin (r i) → F)
  agrees : ∀ m i, read (observe m) i = effect i m
  interpolate : ∀ i, (Fin (direct i) → F) → Masks
  opens : ∀ i a, (effect i (interpolate i a)).1 = a
  fixed : ∀ i j, i < j → ∀ a, effect j (interpolate i a) = 0
  column : ∀ i l, effect i (move i l) = (0,fun j => A i j l)
  silent : ∀ i j, i < j → ∀ l, effect j (move i l) = 0

variable {move : ∀ i, Fin (d i) → Masks} {n : ℕ}

private theorem Steps.diagonal (s : Steps n observe A move) (i) (v : Fin (d i) → F) :
    s.effect i (∑ l, v l • move i l) = (0, A i *ᵥ v) := by
  rw [map_sum]
  apply Prod.ext
  · simp [Prod.fst_sum,s.column]
  · funext j
    simp [Prod.snd_sum,s.column,Finset.sum_apply,mulVec,dotProduct,mul_comm]

private theorem onto {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (good : ¬∀ cols, (M.submatrix id cols).det = 0) : Function.Surjective M.mulVec := by
  push Not at good
  obtain ⟨cols,h⟩ := good
  intro y
  obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)) y
  refine ⟨∑ j, Pi.single (cols j) (v j), ?_⟩
  rw [mulVec_sum]
  funext i
  simp [Finset.sum_apply,mulVec_single,mulVec,dotProduct,mul_comm]

theorem Steps.solve [Fintype Y] (s : Steps n observe A move)
    (size : Fintype.card Y = Fintype.card F ^ n)
    (good : ∀ i, ¬∀ cols, ((A i).submatrix id cols).det = 0) :
    Function.Surjective observe := by
  have reach : Function.Surjective (s.read ∘ observe) := by
    intro y
    have suffix (l : ℕ) (h : l ≤ k) :
        ∃ m, ∀ j : Fin k, k ≤ j.val + l → s.effect j m = y j := by
      induction l with
      | zero => exact ⟨0,fun j _ => by omega⟩
      | succ l ih =>
        obtain ⟨m,done⟩ := ih (by omega)
        let i : Fin k := ⟨k-1-l,by omega⟩
        let gap := y i - s.effect i m
        obtain ⟨v,hv⟩ := onto (A i) (good i) (gap.2 - (s.effect i (s.interpolate i gap.1)).2)
        refine ⟨m + (s.interpolate i gap.1 + ∑ l, v l • move i l), ?_⟩
        intro j hj
        rw [map_add]
        by_cases e : i = j
        · subst j
          rw [map_add,s.diagonal,hv]
          suffices h : s.effect i (s.interpolate i gap.1) +
              (0, gap.2 - (s.effect i (s.interpolate i gap.1)).2) = gap by
            rw [h]; exact add_sub_cancel _ _
          exact Prod.ext (by simp [s.opens]) (by simp)
        have pos : i.val = k-1-l := rfl
        have lt : i < j := by omega
        simp only [map_add,map_sum,map_smul,s.fixed i j lt,s.silent i j lt,smul_zero,
          Finset.sum_const_zero,add_zero]
        exact done j (by omega)
    obtain ⟨m,hm⟩ := suffix k le_rfl
    exact ⟨m,funext fun i => (s.agrees m i).trans (hm i (by omega))⟩
  have bij : Function.Bijective s.read := by
    apply (Fintype.bijective_iff_surjective_and_card _).2
    refine ⟨Function.Surjective.of_comp reach, ?_⟩
    rw [size,Fintype.card_pi]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_add,Finset.prod_pow_eq_pow_sum,s.count]
  intro y
  obtain ⟨m,h⟩ := reach (s.read y)
  exact ⟨m,bij.1 h⟩

end Ironwood.Privacy.RS.Query
