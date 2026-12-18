import Review.Challenges.TestBound
import Review.Challenges.TestLoss

/-! Sampling coordinates of a linear code. After k readings, some
nonzero combination of the first k+1 columns still vanishes there.
Outside its roots we can correct the next reading independently.
Repeated positions always fail, so requiring distinct positions can
only improve the probability of success. -/
noncomputable section
namespace Review.Fields.Tests
open Drift Ironwood Outer Finset
open Privacy.RS Privacy.RS.Concrete
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 350000
attribute [local irreducible] Finset.expect
namespace Sampling

variable {X K : Type} [Field K] {n k : ℕ}

private theorem success {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    (𝔼 x, miss (P x)) = 1 - (Fintype.card {x // P x} : ℝ) / Fintype.card A := by
  have eq (x : A) : miss (P x) = 1 - (if P x then 1 else 0) := by
    by_cases ok : P x <;> simp [miss,ok]
  simp only [eq,expect_sub_distrib,Fintype.expect_const]
  simp only [expect_eq_sum_div_card,
    sum_boole,card_univ,Fintype.card_subtype]

private theorem distinct [Fintype X] [Nonempty X] [Nonempty (Fin n ↪ X)] (P : (Fin n → X) → Prop)
    (inj : ∀ t, P t → Function.Injective t) :
    (𝔼 t : Fin n ↪ X, miss (P t)) ≤ 𝔼 t, miss (P t) := by
  rw [success,success]
  have eq : {t : Fin n ↪ X // P t} ≃ {t // P t} :=
    { toFun := fun t => ⟨t.1,t.2⟩
      invFun := fun t => ⟨⟨t.1,inj _ t.2⟩,t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr eq]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Fintype.card_le_of_injective _ (Function.Embedding.coe_injective
    (α := Fin n) (β := X))

variable (f : (Fin n → K) →ₗ[K] (X → K))

def Spans (t : Fin k → X) : Prop := ∀ y : Fin k → K, ∃ v, ∀ i, f v (t i) = y i

private theorem injective (t : Fin k → X) (ok : Spans f t) : Function.Injective t := by
  intro i j eq
  by_contra ne
  obtain ⟨v,h⟩ := ok (Pi.single i 1)
  have same := (h i).symm.trans ((congrArg (f v) eq).trans (h j))
  simp [Ne.symm ne] at same

private theorem extend (t : Fin k → X) (ok : Spans f t) (v : Fin n → K)
    (silent : ∀ i, f v (t i) = 0) (x : X) (hit : f v x ≠ 0) :
    Spans f (Fin.cons (α := fun _ => X) x t) := by
  intro y
  obtain ⟨w,old⟩ := ok (fun i => y i.succ)
  refine ⟨w + ((y 0 - f w x) / f v x) • v,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [div_mul_cancel₀ _ hit]
  | succ j => simp [old,silent]

private def pad (_h : k ≤ n) : (Fin k → K) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun j => if lt : j.val < k then LinearMap.proj ⟨_,lt⟩ else 0

private theorem freedom (lt : k < n) (t : Fin k → X) :
    ∃ v : Fin n → K, v ≠ 0 ∧ (∀ j, k < j.val → v j = 0) ∧ ∀ i, f v (t i) = 0 := by
  let g : (Fin (k+1) → K) →ₗ[K] (Fin k → K) :=
    LinearMap.pi fun i => (LinearMap.proj (t i)).comp (f.comp (pad lt))
  have ker : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w,zero,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  refine ⟨pad lt w,?_,?_,fun i => congrFun (LinearMap.mem_ker.mp zero) i⟩
  · intro h
    apply nz
    funext i
    simpa [pad,Nat.le_of_lt_succ i.isLt] using congrFun h (Fin.castLE lt i)
  intro j big
  simp [pad,not_le.mpr big]

variable [Fintype X] [Nonempty X] (d : ℕ → ℕ)
  (roots : ∀ k < n, ∀ v : Fin n → K, v ≠ 0 → (∀ j, k < j.val → v j = 0) →
    #{x | f v x = 0} ≤ d k)

include roots in
private theorem step (lt : k < n) (t : Fin k → X) :
    (𝔼 x, miss (Spans f (Fin.cons (α := fun _ => X) x t))) ≤
      miss (Spans f t) + (d k : ℝ) / Fintype.card X := by
  by_cases ok : Spans f t
  · obtain ⟨v,nz,small,zero⟩ := freedom f lt t
    simp only [miss,ok,not_true,ite_false,zero_add]
    refine le_trans (b := 𝔼 x, if f v x = 0 then (1:ℝ) else 0) ?_ ?_
    · apply expect_le_expect
      intro x _
      by_cases hit : f v x = 0
      · rw [ite_eq_left hit]; split <;> simp
      simp [hit,extend f t ok v zero x hit]
    rw [expect_eq_sum_div_card,sum_boole,card_univ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast roots k lt v nz small) (by positivity)
  apply expect_le univ_nonempty
  intro x _
  simp only [miss,ok,not_false_eq_true,ite_true]
  split <;> first | positivity | exact le_add_of_nonneg_right (by positivity)

include roots in
private theorem independent (le : k ≤ n) :
    (𝔼 t : Fin k → X, miss (Spans f t)) ≤
      ((∑ i ∈ range k, d i : ℕ) : ℝ) / Fintype.card X := by
  induction k with
  | zero =>
    have empty (t : Fin 0 → X) : Spans f t := fun _ => ⟨0,fun i => i.elim0⟩
    simp [miss,empty]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => X)
    rw [← Fintype.expect_equiv e (fun z => miss (Spans f (e z)))
      (fun t => miss (Spans f t)) (fun _ => rfl)]
    rw [← univ_product_univ,expect_product,expect_comm,sum_range_succ,Nat.cast_add,add_div]
    refine le_trans (expect_le_expect fun t _ => step f d roots le t) ?_
    rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add_left (ih (Nat.le_of_succ_le le)) _

include roots in
theorem bound [Nonempty (Fin n ↪ X)] :
    (𝔼 t : Fin n ↪ X, miss (Spans f t)) ≤
      ((∑ i ∈ range n, d i : ℕ) : ℝ) / Fintype.card X :=
  (distinct (Spans f) (injective f)).trans (independent f d roots le_rfl)

end Sampling
end Review.Fields.Tests
