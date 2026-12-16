module
public import Ironwood.Inner.Tower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Two
/-! The low seven Boolean weights form a binary basis up to a common unit.
Adapted from Ironwood Protocols/Field and Protocols/Inner/R1csToBit. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Finset Polynomial DriftLab DriftLab.R1CS
open scoped Classical
set_option maxHeartbeats 4000000
/-- LSB-first bijection `(Fin k → Bool) ≃ Fin (2 ^ k)` (`bit 0` = weight `2^0 = 1`, matching
`Model.lean` `pack64` / `ChipGroup.laneForm` and Rust's contiguous memory & `eq_table` layout). -/
def lsbEquiv : (k : ℕ) → ((Fin k → Bool) ≃ Fin (2 ^ k))
  | 0 =>
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => Fin.elim0
        left_inv := fun v => funext fun i => Fin.elim0 i
        right_inv := fun ⟨n, hn⟩ => Fin.ext (by omega) }
  | k + 1 =>
      let ih := lsbEquiv k
      have hdiv_lt : ∀ n : Fin (2 ^ (k + 1)), n.val / 2 < 2 ^ k := fun n => by
        have := n.isLt
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      { toFun := fun v =>
          ⟨(if v 0 then 1 else 0) + 2 * (ih (fun j => v j.succ)).val, by
            have := (ih (fun j => v j.succ)).isLt
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            cases v 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩
        invFun := fun n i =>
          if h0 : i.val = 0 then decide (n.val % 2 = 1)
          else ih.symm ⟨n.val / 2, hdiv_lt n⟩ ⟨i.val - 1, by omega⟩
        left_inv := fun v => by
          funext i
          cases i using Fin.cases with
          | zero =>
              simp only [Fin.val_zero, ↓reduceDIte]
              by_cases hv : v 0 = true
              · have hm : ((if v 0 = true then 1 else 0) + 2 * (ih (fun j => v j.succ)).val) % 2 = 1 := by
                  rw [ite_eq_left hv]; omega
                rw [decide_eq_true hm, hv]
              · have hm : ¬ (((if v 0 = true then 1 else 0) + 2 * (ih (fun j => v j.succ)).val) % 2 = 1) := by
                  rw [ite_eq_right hv]; omega
                rw [decide_eq_false hm, Bool.eq_false_of_ne_true hv]
          | succ j =>
              have hne : j.succ.val ≠ 0 := Fin.succ_ne_zero j |> Fin.val_ne_of_ne
              simp only [hne, ↓reduceDIte]
              have hdiv : ((if v 0 then 1 else 0) + 2 * (ih (fun j => v j.succ)).val) / 2 =
                  (ih (fun j => v j.succ)).val := by
                cases v 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              have hfin : (⟨((if v 0 then 1 else 0) + 2 * (ih (fun j => v j.succ)).val) / 2, by
                  have := (ih (fun j => v j.succ)).isLt; omega⟩ : Fin (2 ^ k)) =
                  ih (fun j => v j.succ) :=
                Fin.ext hdiv
              have hj : (⟨j.succ.val - 1, by omega⟩ : Fin k) = j := by ext; simp
              rw [hfin, hj, ih.symm_apply_apply]
        right_inv := fun n => by
          apply Fin.ext
          have htail : (fun j : Fin k =>
              if h0 : j.succ.val = 0 then decide (n.val % 2 = 1)
              else ih.symm ⟨n.val / 2, hdiv_lt n⟩ ⟨j.succ.val - 1, by omega⟩) =
              ih.symm ⟨n.val / 2, hdiv_lt n⟩ := by
            funext j
            have hne : j.succ.val ≠ 0 := Fin.succ_ne_zero j |> Fin.val_ne_of_ne
            rw [dite_eq_right hne]
            exact congrArg _ (Fin.ext (by simp))
          change (if (if h0 : (0 : Fin (k + 1)).val = 0 then decide (n.val % 2 = 1)
                else ih.symm ⟨n.val / 2, hdiv_lt n⟩ ⟨(0 : Fin (k + 1)).val - 1, _⟩) = true
              then 1 else 0) +
            2 * (ih (fun j : Fin k =>
              if h0 : j.succ.val = 0 then decide (n.val % 2 = 1)
              else ih.symm ⟨n.val / 2, hdiv_lt n⟩ ⟨j.succ.val - 1, by omega⟩)).val = n.val
          rw [htail, ih.apply_symm_apply]
          have h0_eq : (if h0 : (0 : Fin (k + 1)).val = 0 then decide (n.val % 2 = 1)
              else ih.symm ⟨n.val / 2, hdiv_lt n⟩ ⟨(0 : Fin (k + 1)).val - 1, by omega⟩) =
              decide (n.val % 2 = 1) := dite_eq_left rfl
          rw [h0_eq]
          dsimp only
          by_cases hm : n.val % 2 = 1
          · simp [hm]; omega
          · simp [hm]; omega }

theorem lsbEquiv_val :
    ∀ (k : ℕ) (v : Fin k → Bool),
      (lsbEquiv k v).val = ∑ i : Fin k, if v i then 2 ^ i.val else 0
  | 0, _ => by simp [lsbEquiv]
  | k + 1, v => by
      change (if v 0 then 1 else 0) + 2 * (lsbEquiv k (fun j => v j.succ)).val = _
      rw [Fin.sum_univ_succ, lsbEquiv_val k (fun j => v j.succ), Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      cases v j.succ <;> simp [Fin.val_succ, pow_succ']

/-- LSB-first bijection `Fin (2 ^ m) ≃ (Fin m → Bool)` (`bit i` = `Nat.testBit r i`). -/
def finTwoPowEquivBoolVecLsb (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  (lsbEquiv m).symm

/-- Explicit `Monbijou` tower friendly generators
`g = [alpha_8, alpha_8^2, alpha_8^4, X, X^2, X^4, Y]` (`src/field/gf8.rs` line 218). -/
def monbijouFriendlyGen (i : Fin 7) : GF128 :=
  match i.val with
  | 0 => gf8Hom monbijouX8
  | 1 => gf8Hom (monbijouX8 ^ 2)
  | 2 => gf8Hom (monbijouX8 ^ 4)
  | 3 => gf64Hom monbijouX64
  | 4 => gf64Hom (monbijouX64 ^ 2)
  | 5 => gf64Hom (monbijouX64 ^ 4)
  | _ => monbijouY128

/-- Friendly boolean `EQ` coordinates `y_friendly[i] = g_i / (1 + g_i)` matching
`Gf8Tower::y_friendly` in `src/field/gf8.rs` -/
def monbijouFriendlyPt (i : Fin 7) : GF128 :=
  monbijouFriendlyGen i / (1 + monbijouFriendlyGen i)

private theorem root_pow_ne_one_of_lt {R : Type*} [Field R]
    {p : R[X]} (_hm : p.Monic ∧ 0 < p.natDegree) {k : ℕ} (hk0 : 0 < k) (hk : k < p.natDegree) :
    (AdjoinRoot.root p) ^ k ≠ 1 := by
  intro h1
  have hmk : AdjoinRoot.mk p (X ^ k - 1) = 0 := by
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X, h1, sub_self]
  have hdvd : p ∣ X ^ k - 1 := AdjoinRoot.mk_eq_zero.mp hmk
  have hne : (X ^ k - 1 : R[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff k) h0
    simp only [coeff_sub, coeff_X_pow, ↓reduceIte, coeff_one, coeff_zero] at hc
    rw [ite_eq_right (by omega : ¬ (k = 0)), sub_zero] at hc
    exact one_ne_zero hc
  have hdeg_le : (X ^ k - 1 : R[X]).natDegree ≤ k := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]
    omega
  have hp_le := (Polynomial.natDegree_le_of_dvd hdvd hne).trans hdeg_le
  exact absurd hp_le (not_le.mpr hk)

private theorem monbijouFriendlyGen_ne_one (i : Fin 7) : monbijouFriendlyGen i ≠ 1 := by
  have hm8 : monbijouPoly8.Monic ∧ 0 < monbijouPoly8.natDegree :=
    ⟨monbijouPoly8_monic_and_deg.1, by rw [monbijouPoly8_monic_and_deg.2]; decide⟩
  have hm64 : monbijouPoly64.Monic ∧ 0 < monbijouPoly64.natDegree :=
    ⟨monbijouPoly64_monic_and_deg.1, by rw [monbijouPoly64_monic_and_deg.2]; decide⟩
  have hm2 : monbijouQuadPoly.Monic ∧ 0 < monbijouQuadPoly.natDegree :=
    ⟨monbijouQuadPoly_monic_and_deg.1, by rw [monbijouQuadPoly_monic_and_deg.2]; decide⟩
  fin_cases i
  · intro h
    have hr : (AdjoinRoot.root monbijouPoly8) ^ 1 = 1 := by
      rw [pow_one]; exact gf8Hom.injective (by dsimp [monbijouFriendlyGen] at h; rwa [map_one])
    exact root_pow_ne_one_of_lt hm8 (k := 1) (by decide) (by rw [monbijouPoly8_monic_and_deg.2]; decide) hr
  · intro h
    have hr : (AdjoinRoot.root monbijouPoly8) ^ 2 = 1 :=
      gf8Hom.injective (by dsimp [monbijouFriendlyGen] at h; rwa [map_one])
    exact root_pow_ne_one_of_lt hm8 (k := 2) (by decide) (by rw [monbijouPoly8_monic_and_deg.2]; decide) hr
  · intro h
    have hr : (AdjoinRoot.root monbijouPoly8) ^ 4 = 1 :=
      gf8Hom.injective (by dsimp [monbijouFriendlyGen] at h; rwa [map_one])
    exact root_pow_ne_one_of_lt hm8 (k := 4) (by decide) (by rw [monbijouPoly8_monic_and_deg.2]; decide) hr
  · intro h
    have hr : (AdjoinRoot.root monbijouPoly64) ^ 1 = 1 := by
      rw [pow_one]; exact gf64Hom.injective (by dsimp [monbijouFriendlyGen] at h; rwa [map_one])
    exact root_pow_ne_one_of_lt hm64 (k := 1) (by decide) (by rw [monbijouPoly64_monic_and_deg.2]; decide) hr
  · intro h
    have hr : (AdjoinRoot.root monbijouPoly64) ^ 2 = 1 :=
      gf64Hom.injective (by dsimp [monbijouFriendlyGen] at h; rwa [map_one])
    exact root_pow_ne_one_of_lt hm64 (k := 2) (by decide) (by rw [monbijouPoly64_monic_and_deg.2]; decide) hr
  · intro h
    have hr : (AdjoinRoot.root monbijouPoly64) ^ 4 = 1 :=
      gf64Hom.injective (by dsimp [monbijouFriendlyGen] at h; rwa [map_one])
    exact root_pow_ne_one_of_lt hm64 (k := 4) (by decide) (by rw [monbijouPoly64_monic_and_deg.2]; decide) hr
  · intro h
    have hr : (AdjoinRoot.root monbijouQuadPoly) ^ 1 = 1 := by
      rw [pow_one]; exact h
    exact root_pow_ne_one_of_lt hm2 (k := 1) (by decide) (by rw [monbijouQuadPoly_monic_and_deg.2]; decide) hr

private theorem generator_unit : ∀ i : Fin 7, 1 + monbijouFriendlyGen i ≠ 0 := by
  intro i h0
  have heq : monbijouFriendlyGen i = 1 := by
    have h1 := CharTwo.add_eq_zero.mp h0
    exact h1.symm
  exact monbijouFriendlyGen_ne_one i heq

def normalizer : GF128 := ∏ i : Fin 7, (1 + monbijouFriendlyGen i)⁻¹

private theorem normalizer_ne_zero : normalizer ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (generator_unit i)

private theorem basis_product : ∀ m : Fin 7 → Bool,
    Binary.basis monbijouFriendlyPt m = normalizer * ∏ i : Fin 7, (if m i then monbijouFriendlyGen i else 1) := by
  intro m
  unfold Binary.basis normalizer
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hne := generator_unit i
  cases m i
  · simp only [Bool.false_eq_true, ↓reduceIte, monbijouFriendlyPt]
    field_simp [hne]
    ring
  · simp only [↓reduceIte, monbijouFriendlyPt]
    field_simp [hne]

def split7 : (Fin 8 × Fin 8 × Fin 2) ≃ (Fin 7 → Bool) :=
    { toFun := fun ⟨a, b, t⟩ i =>
        if h3 : i.val < 3 then (lsbEquiv 3).symm a ⟨i.val, h3⟩
        else if h6 : i.val < 6 then (lsbEquiv 3).symm b ⟨i.val - 3, by omega⟩
        else decide (t.val = 1)
      invFun := fun m =>
        (lsbEquiv 3 (fun j => m ⟨j.val, by omega⟩),
         lsbEquiv 3 (fun j => m ⟨j.val + 3, by omega⟩),
         if m ⟨6, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩)
      left_inv := fun ⟨a, b, t⟩ => by
        dsimp only
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · have h1 : (fun j : Fin 3 =>
              if h3 : j.val < 3 then (lsbEquiv 3).symm a ⟨j.val, h3⟩
              else if h6 : j.val < 6 then (lsbEquiv 3).symm b ⟨j.val - 3, by omega⟩
              else decide (t.val = 1)) = (lsbEquiv 3).symm a := by
            funext j; rw [dite_eq_left j.isLt]
          rw [h1, Equiv.apply_symm_apply]
        · have h2 : (fun j : Fin 3 =>
              if h3 : j.val + 3 < 3 then (lsbEquiv 3).symm a ⟨j.val + 3, h3⟩
              else if h6 : j.val + 3 < 6 then (lsbEquiv 3).symm b ⟨j.val + 3 - 3, by omega⟩
              else decide (t.val = 1)) = (lsbEquiv 3).symm b := by
            funext j
            have hn3 : ¬ (j.val + 3 < 3) := by omega
            have h6 : j.val + 3 < 6 := by omega
            rw [dite_eq_right hn3, dite_eq_left h6]
            exact congrArg _ (Fin.ext (by dsimp; omega))
          rw [h2, Equiv.apply_symm_apply]
        · change (if (if h3 : 6 < 3 then (lsbEquiv 3).symm a ⟨6, h3⟩
              else if h6 : 6 < 6 then (lsbEquiv 3).symm b ⟨6 - 3, by omega⟩
              else decide (t.val = 1)) then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩) = t
          simp only [show ¬ (6 < 3) by decide, show ¬ (6 < 6) by decide, ↓reduceDIte]
          fin_cases t <;> rfl
      right_inv := fun m => by
        funext i
        fin_cases i
        · change (lsbEquiv 3).symm (lsbEquiv 3 _) ⟨0, _⟩ = _; rw [Equiv.symm_apply_apply]
        · change (lsbEquiv 3).symm (lsbEquiv 3 _) ⟨1, _⟩ = _; rw [Equiv.symm_apply_apply]
        · change (lsbEquiv 3).symm (lsbEquiv 3 _) ⟨2, _⟩ = _; rw [Equiv.symm_apply_apply]
        · change (lsbEquiv 3).symm (lsbEquiv 3 _) ⟨0, _⟩ = _; rw [Equiv.symm_apply_apply]
        · change (lsbEquiv 3).symm (lsbEquiv 3 _) ⟨1, _⟩ = _; rw [Equiv.symm_apply_apply]
        · change (lsbEquiv 3).symm (lsbEquiv 3 _) ⟨2, _⟩ = _; rw [Equiv.symm_apply_apply]
        · dsimp only
          have hn3 : ¬ (6 < 3) := by decide
          have hn6 : ¬ (6 < 6) := by decide
          rw [dite_eq_right hn3, dite_eq_right hn6]
          cases m ⟨6, by decide⟩ <;> rfl }

private theorem tower_product : ∀ (a b : Fin 8) (t : Fin 2),
    (∏ i : Fin 7, if split7 (a, b, t) i then monbijouFriendlyGen i else 1) =
      gf64Hom (gf8ToGf64 (monbijouX8 ^ a.val) * monbijouX64 ^ b.val) * monbijouY128 ^ t.val := by
  intro a b t
  rw [Fin.prod_univ_seven]
  let va := (lsbEquiv 3).symm a
  let vb := (lsbEquiv 3).symm b
  have ha_val : (if va 0 then 1 else 0) + (if va 1 then 2 else 0) + (if va 2 then 4 else 0) = a.val := by
    have hv := lsbEquiv_val 3 va
    rw [Equiv.apply_symm_apply] at hv
    rw [Fin.sum_univ_three] at hv
    simpa [add_assoc] using hv.symm
  have hb_val : (if vb 0 then 1 else 0) + (if vb 1 then 2 else 0) + (if vb 2 then 4 else 0) = b.val := by
    have hv := lsbEquiv_val 3 vb
    rw [Equiv.apply_symm_apply] at hv
    rw [Fin.sum_univ_three] at hv
    simpa [add_assoc] using hv.symm
  have h0 : (if split7 (a, b, t) 0 then monbijouFriendlyGen 0 else 1) =
      gf8Hom (monbijouX8 ^ (if va 0 then 1 else 0)) := by
    change (if va 0 then gf8Hom monbijouX8 else 1) = _; cases va 0 <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, pow_one, map_one]
  have h1 : (if split7 (a, b, t) 1 then monbijouFriendlyGen 1 else 1) =
      gf8Hom (monbijouX8 ^ (if va 1 then 2 else 0)) := by
    change (if va 1 then gf8Hom (monbijouX8 ^ 2) else 1) = _; cases va 1 <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, map_one]
  have h2 : (if split7 (a, b, t) 2 then monbijouFriendlyGen 2 else 1) =
      gf8Hom (monbijouX8 ^ (if va 2 then 4 else 0)) := by
    change (if va 2 then gf8Hom (monbijouX8 ^ 4) else 1) = _; cases va 2 <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, map_one]
  have h3 : (if split7 (a, b, t) 3 then monbijouFriendlyGen 3 else 1) =
      gf64Hom (monbijouX64 ^ (if vb 0 then 1 else 0)) := by
    change (if vb 0 then gf64Hom monbijouX64 else 1) = _; cases vb 0 <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, pow_one, map_one]
  have h4 : (if split7 (a, b, t) 4 then monbijouFriendlyGen 4 else 1) =
      gf64Hom (monbijouX64 ^ (if vb 1 then 2 else 0)) := by
    change (if vb 1 then gf64Hom (monbijouX64 ^ 2) else 1) = _; cases vb 1 <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, map_one]
  have h5 : (if split7 (a, b, t) 5 then monbijouFriendlyGen 5 else 1) =
      gf64Hom (monbijouX64 ^ (if vb 2 then 4 else 0)) := by
    change (if vb 2 then gf64Hom (monbijouX64 ^ 4) else 1) = _; cases vb 2 <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, map_one]
  have h6 : (if split7 (a, b, t) 6 then monbijouFriendlyGen 6 else 1) =
      monbijouY128 ^ t.val := by
    change (if (if h3 : 6 < 3 then (lsbEquiv 3).symm a ⟨6, h3⟩
      else if h6 : 6 < 6 then (lsbEquiv 3).symm b ⟨6 - 3, by omega⟩
      else decide (t.val = 1)) then monbijouY128 else 1) = _
    simp only [show ¬ (6 < 3) by decide, show ¬ (6 < 6) by decide, ↓reduceDIte]
    fin_cases t <;> simp only [pow_zero, pow_one] <;> rfl
  rw [h0, h1, h2, h3, h4, h5, h6]
  have h8_mul : gf8Hom (monbijouX8 ^ (if va 0 then 1 else 0)) *
      gf8Hom (monbijouX8 ^ (if va 1 then 2 else 0)) *
      gf8Hom (monbijouX8 ^ (if va 2 then 4 else 0)) =
      gf64Hom (gf8ToGf64 (monbijouX8 ^ a.val)) := by
    rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, ha_val]; rfl
  have h64_mul : gf64Hom (monbijouX64 ^ (if vb 0 then 1 else 0)) *
      gf64Hom (monbijouX64 ^ (if vb 1 then 2 else 0)) *
      gf64Hom (monbijouX64 ^ (if vb 2 then 4 else 0)) =
      gf64Hom (monbijouX64 ^ b.val) := by
    rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, hb_val]
  set x0 := gf8Hom (monbijouX8 ^ (if va 0 then 1 else 0))
  set x1 := gf8Hom (monbijouX8 ^ (if va 1 then 2 else 0))
  set x2 := gf8Hom (monbijouX8 ^ (if va 2 then 4 else 0))
  set y0 := gf64Hom (monbijouX64 ^ (if vb 0 then 1 else 0))
  set y1 := gf64Hom (monbijouX64 ^ (if vb 1 then 2 else 0))
  set y2 := gf64Hom (monbijouX64 ^ (if vb 2 then 4 else 0))
  have hassoc : x0 * x1 * x2 * y0 * y1 * y2 * monbijouY128 ^ t.val =
      (x0 * x1 * x2) * (y0 * y1 * y2) * monbijouY128 ^ t.val := by
    simp only [mul_assoc]
  rw [hassoc, h8_mul, h64_mul, ← map_mul]

/-- The eight-byte groups, eight powers of X and two Y halves of a
128-packet block share one normalization factor. -/
theorem block_weight (a b : Fin 8) (t : Fin 2) :
    Binary.basis monbijouFriendlyPt (split7 (a,b,t)) =
      normalizer * (gf64Hom (gf8ToGf64 (monbijouX8 ^ a.val) * monbijouX64 ^ b.val) *
        monbijouY128 ^ t.val) := by
  rw [basis_product,tower_product]

theorem normalization : normalizer = ∏ i, (1 + monbijouFriendlyPt i) := by
  unfold normalizer
  refine prod_congr rfl fun i _ => ?_
  rw [← CharTwo.sub_eq_add 1 (monbijouFriendlyPt i),monbijouFriendlyPt]
  have h := generator_unit i
  field_simp [h]
  ring

theorem monbijouFriendlyPt_linIndep :
    ∀ f : (Fin 7 → Bool) → Bool,
      (∑ b : Fin 7 → Bool, Binary.basis monbijouFriendlyPt b * bit (f b)) = 0 →
      ∀ b, f b = false := by
  -- 1. Prove `{1, X, …, X^7}` is `GF8`-linearly independent in `GF64` by dimension counting (`8 * 8 = 64`)!
  let alg8_64 : Algebra GF8 GF64 := gf8ToGf64.toRingHom.toAlgebra
  have tower_2_8_64 : @IsScalarTower (ZMod 2) GF8 GF64 _ alg8_64.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq (ZMod 2) GF8 GF64 _ _ _ _ alg8_64 _ fun c =>
      (gf8ToGf64.commutes c).symm
  have hfin8 : Module.finrank (ZMod 2) GF8 = 8 := by
    rw [Module.finrank_eq_card_basis gf8PowerBasis.basis, Fintype.card_fin,
      gf8PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly8_monic_and_deg.2]
  have hfin64 : Module.finrank (ZMod 2) GF64 = 64 := by
    rw [Module.finrank_eq_card_basis gf64PowerBasis.basis, Fintype.card_fin,
      gf64PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly64_monic_and_deg.2]
  have hfin_rel : Module.finrank GF8 GF64 = 8 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) GF8 GF64
    rw [hfin8, hfin64] at hmul
    omega
  -- If `∑_{b < 8} c_b • X^b = 0` over `GF8`, let `P = ∑_{b < 8} C(c_b) * T^b ∈ GF8[T]` (`deg ≤ 7`).
  -- If `P ≠ 0`, `minpoly GF8 monbijouX64` would divide `P`, forcing `deg ≤ 7`, contradicting `finrank = 8`!
  have hx64_linIndep : LinearIndependent GF8 (fun b : Fin 8 => monbijouX64 ^ b.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨b₀, hb₀⟩
    let P : GF8[X] := ∑ b : Fin 8, C (c b) * X ^ b.val
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcb : (Polynomial.lcoeff GF8 b₀.val) P = 0 := by rw [h0, map_zero]
      rw [map_sum] at hcb
      simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] at hcb
      rw [sum_eq_single b₀ (fun b _ hb => ite_eq_right (Fin.val_ne_of_ne hb.symm))
        (fun h => absurd (mem_univ b₀) h), ite_eq_left rfl] at hcb
      exact hb₀ hcb
    have hP_deg : P.natDegree ≤ 7 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun b _ => ?_
      refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    have hP_aeval : Polynomial.aeval monbijouX64 P = 0 := by
      simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X]
      simpa [Algebra.smul_def] using hc
    have hint : IsIntegral GF8 monbijouX64 := Algebra.IsIntegral.isIntegral monbijouX64
    have hdvd : minpoly GF8 monbijouX64 ∣ P := minpoly.dvd GF8 monbijouX64 hP_aeval
    have hmin_le : (minpoly GF8 monbijouX64).natDegree ≤ 7 :=
      (Polynomial.natDegree_le_of_dvd hdvd hP_ne).trans hP_deg
    -- Every element of `GF64` is a `(ZMod 2)`-polynomial (hence `GF8`-polynomial) in `monbijouX64`,
    -- so `Algebra.adjoin GF8 {monbijouX64} = ⊤` and `(adjoin.powerBasis hint).dim = finrank = 8`!
    have hadj_poly : ∀ q : (ZMod 2)[X],
        Polynomial.aeval monbijouX64 q ∈ Algebra.adjoin GF8 ({monbijouX64} : Set GF64) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
      | monomial n a =>
          simp only [aeval_monomial, IsScalarTower.algebraMap_apply (ZMod 2) GF8 GF64]
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
            (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n)
    have hadj_top : Algebra.adjoin GF8 ({monbijouX64} : Set GF64) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
      rw [← AdjoinRoot.aeval_eq q]
      exact hadj_poly q
    let pb_rel : PowerBasis GF8 GF64 :=
      (Algebra.adjoin.powerBasis' hint).map
        ((Subalgebra.equivOfEq _ _ hadj_top).trans Subalgebra.topEquiv)
    have hpb_dim : pb_rel.dim = (minpoly GF8 monbijouX64).natDegree := by
      simp [pb_rel]
    have hpb_finrank : pb_rel.dim = Module.finrank GF8 GF64 := pb_rel.finrank.symm
    omega
  -- 2. Deduce `ZMod 2`-linear independence of the 128 tower products `∏_{i < 7} g_i^{m_i}`!
  intro f hsum m₀
  simp_rw [basis_product, mul_assoc, ← Finset.mul_sum] at hsum
  have hprod_sum : ∑ m : Fin 7 → Bool,
      (∏ i : Fin 7, if m i then monbijouFriendlyGen i else 1) * bit (f m) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left normalizer_ne_zero
  -- Peel `t : Fin 2` (`{1, Y}` over `GF64`), `b : Fin 8` (`{1, X, …, X^7}` over `GF8`), and `a : Fin 8` (`{1, x, …, x^7}` over `ZMod 2`)!
  obtain ⟨⟨a₀, b₀, t₀⟩, rfl⟩ := split7.surjective m₀
  rw [← split7.sum_comp] at hprod_sum
  simp_rw [Fintype.sum_prod_type] at hprod_sum
  let c64 : Fin 2 → GF64 := fun t =>
    ∑ a : Fin 8, ∑ b : Fin 8,
      bit (f (split7 (a, b, t))) * (gf8ToGf64 (monbijouX8 ^ a.val) * monbijouX64 ^ b.val)
  have hsum_t : c64 0 • (1 : GF128) + c64 1 • monbijouY128 = 0 := by
    have hrew : ∑ a : Fin 8, ∑ b : Fin 8, ∑ t : Fin 2,
        (∏ i : Fin 7, if split7 (a, b, t) i then monbijouFriendlyGen i else 1) *
          bit (f (split7 (a, b, t))) =
        c64 0 • (1 : GF128) + c64 1 • monbijouY128 := by
      simp_rw [tower_product, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
      rw [Algebra.smul_def, Algebra.smul_def,
          ← IsScalarTower.toAlgHom_apply (ZMod 2) GF64 GF128 (c64 0),
          ← IsScalarTower.toAlgHom_apply (ZMod 2) GF64 GF128 (c64 1)]
      have hg64 : IsScalarTower.toAlgHom (ZMod 2) GF64 GF128 = gf64Hom := rfl
      rw [hg64]
      dsimp only [c64]
      rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      have hbf0 : gf64Hom (bit (f (split7 (a, b, 0)))) = bit (f (split7 (a, b, 0))) := by
        cases f (split7 (a, b, 0)) <;> simp only [bit, ↓reduceIte, Bool.false_eq_true, map_zero, map_one]
      have hbf1 : gf64Hom (bit (f (split7 (a, b, 1)))) = bit (f (split7 (a, b, 1))) := by
        cases f (split7 (a, b, 1)) <;> simp only [bit, ↓reduceIte, Bool.false_eq_true, map_zero, map_one]
      rw [_root_.map_mul gf64Hom (bit (f (split7 (a, b, 0)))) _,
          _root_.map_mul gf64Hom (bit (f (split7 (a, b, 1)))) _, hbf0, hbf1,
          mul_one,
          mul_comm (bit (f (split7 (a, b, 0)))) _,
          mul_assoc (bit (f (split7 (a, b, 1)))) _ monbijouY128,
          mul_comm (bit (f (split7 (a, b, 1)))) (_ * monbijouY128)]
    rwa [← hrew]
  have hdim2 : gf128QuadPowerBasis.dim = 2 := by
    rw [gf128QuadPowerBasis, AdjoinRoot.powerBasis_dim, monbijouQuadPoly_monic_and_deg.2]
  let bQuad : Module.Basis (Fin 2) GF64 GF128 :=
    gf128QuadPowerBasis.basis.reindex (finCongr hdim2)
  have hbQ0 : bQuad 0 = 1 := by
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero]
  have hbQ1 : bQuad 1 = monbijouY128 := by
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_one, pow_one]
    exact AdjoinRoot.powerBasis_gen _
  have hquad_lin : ∑ t : Fin 2, c64 t • bQuad t = 0 := by
    rw [Fin.sum_univ_two, hbQ0, hbQ1]; exact hsum_t
  have hc64_zero : c64 t₀ = 0 :=
    (Fintype.linearIndependent_iff.mp bQuad.linearIndependent) c64 hquad_lin t₀
  -- Now peel `b : Fin 8` over `GF8`:
  let c8 : Fin 8 → GF8 := fun b =>
    ∑ a : Fin 8, bit (f (split7 (a, b, t₀))) * monbijouX8 ^ a.val
  have hc8_sum : ∑ b : Fin 8, c8 b • monbijouX64 ^ b.val = 0 := by
    rw [← hc64_zero]
    dsimp only [c64, c8]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    change gf8ToGf64 (∑ a : Fin 8, bit (f (split7 (a, b, t₀))) * monbijouX8 ^ a.val) *
        monbijouX64 ^ b.val = _
    rw [map_sum, Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    have hbf : gf8ToGf64 (bit (f (split7 (a, b, t₀)))) = bit (f (split7 (a, b, t₀))) := by
      cases f (split7 (a, b, t₀)) <;> simp only [bit, ↓reduceIte, Bool.false_eq_true, map_zero, map_one]
    rw [map_mul, hbf, mul_assoc]
  have hc8_zero : c8 b₀ = 0 :=
    (Fintype.linearIndependent_iff.mp hx64_linIndep) c8 hc8_sum b₀
  -- Finally peel `a : Fin 8` over `ZMod 2`:
  have hdim8 : gf8PowerBasis.dim = 8 := by
    rw [gf8PowerBasis, AdjoinRoot.powerBasis_dim, monbijouPoly8_monic_and_deg.2]
  let b8 : Module.Basis (Fin 8) (ZMod 2) GF8 :=
    gf8PowerBasis.basis.reindex (finCongr hdim8)
  let c2 : Fin 8 → ZMod 2 := fun a => if f (split7 (a, b₀, t₀)) then 1 else 0
  have hc2_sum : ∑ a : Fin 8, c2 a • b8 a = 0 := by
    rw [← hc8_zero]
    dsimp only [c8, c2, b8]
    refine sum_congr rfl fun a _ => ?_
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    have hgen : gf8PowerBasis.gen = monbijouX8 := AdjoinRoot.powerBasis_gen _
    rw [hgen, Algebra.smul_def]
    change algebraMap (ZMod 2) GF8 (if f (split7 (a, b₀, t₀)) then 1 else 0) * monbijouX8 ^ a.val = _
    cases f (split7 (a, b₀, t₀)) <;> simp only [bit, ↓reduceIte, Bool.false_eq_true, map_zero, map_one]
  have hc2_zero : c2 a₀ = 0 :=
    (Fintype.linearIndependent_iff.mp b8.linearIndependent) c2 hc2_sum a₀
  dsimp only [c2] at hc2_zero
  cases hfv : f (split7 (a₀, b₀, t₀))
  · rfl
  · rw [hfv] at hc2_zero; exact absurd hc2_zero (by decide)

end Ironwood.Inner
