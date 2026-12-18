import Privacy.Ideal.Oracle

namespace IdealLeaf
open Drift.Probability Drift.Data Finset
open scoped BigOperators Classical

namespace Log

variable {O : Oracles}
theorem lookup_eq_none_iff_not_mem_keys (ℓ : Log O) (i : O.Idx) (x : O.In i) :
    lookup ℓ i x = none ↔ (⟨i, x⟩ : Oracles.Key O) ∉ keysOf ℓ := by
  induction ℓ with
  | nil => simp [lookup, keysOf]
  | cons e rest ih =>
      rcases e with ⟨j, x', y⟩
      have hkeys : ((⟨i, x⟩ : Oracles.Key O) ∉ keysOf (Entry.mk j x' y :: rest)) ↔
          (⟨i, x⟩ : Oracles.Key O) ≠ ⟨j, x'⟩ ∧ (⟨i, x⟩ : Oracles.Key O) ∉ keysOf rest := by
        simp [keysOf, entryKey]
      rw [hkeys]
      simp only [lookup]
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        by_cases hx : x' = x
        · subst hx; simp
        · have hx' : x ≠ x' := Ne.symm hx
          simp only [hx, ↓reduceIte, hx', not_false_eq_true, true_and]
          exact ih
      · have hj' : i ≠ j := Ne.symm hj
        simp only [hj, ↓reduceDIte, ne_eq, Sigma.mk.inj_iff, hj', false_and,
          not_false_eq_true, true_and]
        exact ih

theorem lookup_snoc_ne {ℓ : Log O} {i j : O.Idx} {x : O.In i} {k : O.In j} {y : O.Out i}
    (hne : (⟨i, x⟩ : Oracles.Key O) ≠ ⟨j, k⟩) :
    lookup (snoc ℓ i x y) j k = lookup ℓ j k := by
  induction ℓ with
  | nil =>
      simp only [snoc, List.nil_append, lookup]
      by_cases hij : i = j
      · subst hij
        have hx : x ≠ k := fun h => hne (by subst h; rfl)
        simp [hx]
      · simp [hij]
  | cons e _ ih =>
      rcases e with ⟨j', x', y'⟩
      simp only [snoc, List.cons_append, lookup]
      split_ifs
      · rfl
      · exact ih
      · exact ih

theorem lookup_snoc_of_none {ℓ : Log O} {i : O.Idx} {x : O.In i} (y : O.Out i)
    (h : lookup ℓ i x = none) : lookup (snoc ℓ i x y) i x = some y := by
  induction ℓ with
  | nil => simp [snoc, lookup]
  | cons e _ ih =>
      rcases e with ⟨j, x', y'⟩
      simp only [snoc, List.cons_append, lookup] at h ⊢
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte] at h ⊢
        by_cases hx : x' = x
        · simp [hx] at h
        · simp only [hx, ↓reduceIte] at h ⊢
          exact ih h
      · simp only [hj, ↓reduceDIte] at h ⊢
        exact ih h
end Log

noncomputable section

namespace evalMean

variable {O : Oracles} {α β : Type}
theorem const (p : PAlgo O α) (ℓ : Log O) (c : ℝ) :
    evalMean p ℓ (fun _ _ => c) = c := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_const]
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_const]

theorem mono (p : PAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, f ℓ' a ≤ g ℓ' a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure a => exact h ℓ a
  | sample d _ ih => exact d.mean_mono fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_mono fun y _ => ih y _

theorem nonneg (p : PAlgo O α) (ℓ : Log O) {f : Log O → α → ℝ}
    (h : ∀ ℓ' a, 0 ≤ f ℓ' a) :
    0 ≤ evalMean p ℓ f := by
  rw [← const p ℓ 0]
  exact mono p ℓ h
end evalMean
theorem evalProb_nonneg {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : 0 ≤ evalProb p ℓ P :=
  evalMean.nonneg p ℓ fun _ _ => by split_ifs <;> norm_num

theorem evalProb_le_one {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : evalProb p ℓ P ≤ 1 := by
  unfold evalProb
  calc
    evalMean p ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)
        ≤ evalMean p ℓ (fun _ _ => 1) := evalMean.mono p ℓ fun _ _ => by split_ifs <;> norm_num
    _ = 1 := evalMean.const p ℓ 1

namespace EveryLeaf
theorem evalMean_mono {O : Oracles} {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {P : Log O → α → Prop} {f g : Log O → α → ℝ}
    (hp : EveryLeaf p ℓ P) (hfg : ∀ ℓ' a, P ℓ' a → f ℓ' a ≤ g ℓ' a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure a => exact hfg ℓ a hp
  | sample d _ ih => exact d.mean_mono fun b hb => ih b (hp b hb)
  | query i x _ ih =>
      simp only [EveryLeaf] at hp
      simp only [evalMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => simp only [hlook] at hp; exact ih y hp
      | none => simp only [hlook] at hp; exact (O.dist i x).mean_mono fun y hy => ih y (hp y hy)

end EveryLeaf

theorem totalWork_append {O : Oracles} (work : O.Idx → ℝ) (ℓ₁ ℓ₂ : Log O) :
    totalWork work (ℓ₁ ++ ℓ₂) = totalWork work ℓ₁ + totalWork work ℓ₂ := by
  unfold totalWork
  rw [List.map_append, List.sum_append]

end
end IdealLeaf
