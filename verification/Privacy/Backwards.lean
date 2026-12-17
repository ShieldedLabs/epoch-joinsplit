import Privacy.Minor

/-!
# From local equations to a global solution

A fold reads a triangular selection of the public coins. Its equations
are triangular in the other direction. Fixing the exit lets us adjust
this fold without changing any of the answers already obtained.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Drift.Core Offline Matrix
open scoped Classical

variable {n k : ℕ}

/-- Once the other coins and earlier pivots agree, one output recovers
one more coin. The order and the chosen coins can differ between folds. -/
structure Pivots (f : Crossing.Input n → Crossing.Input k) where
  source : Fin k ↪ Fin n
  recover : ∀ x y j, (∀ t ∉ Set.range source, x t = y t) →
    (∀ i < j, x (source i) = y (source i)) → f x j = f y j → x (source j) = y (source j)

theorem Pivots.uniform {f : Crossing.Input n → Crossing.Input k} (p : Pivots f)
    (P : Crossing.Input k → Prop) :
    (Draw.uniform (Crossing.Input n)).prob (fun x => P (f x)) =
    (Draw.uniform (Crossing.Input k)).prob P := by
  let swap : Crossing.Input n × Crossing.Input k → Crossing.Input n × Crossing.Input k :=
    fun z => (Function.extend p.source z.2 z.1, f z.1)
  have inj : Function.Injective swap := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨left,right⟩ := Prod.mk.inj h
    have other (t) (ht : t ∉ Set.range p.source) : x t = y t := by
      simpa only [Function.extend_apply' _ _ _ ht] using congrFun left t
    have same (i : Fin k) : x (p.source i) = y (p.source i) := by
      induction i using WellFoundedLT.induction with
      | ind i ih => exact p.recover x y i other ih (congrFun right i)
    apply Prod.ext
    · funext t
      by_cases ht : t ∈ Set.range p.source
      · obtain ⟨i,rfl⟩ := ht
        exact same i
      exact other t ht
    · funext i
      simpa only [p.source.injective.extend_apply] using congrFun left (p.source i)
  let e := Equiv.ofBijective swap ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,rfl⟩)
  let d := Draw.uniform (Crossing.Input n × Crossing.Input k)
  calc
    _ = d.prob (fun z => P (f z.1)) :=
      (Draw.mean_uniform_fst (fun x => if P (f x) then 1 else 0)).symm
    _ = d.prob (fun z => P z.2) :=
      (Tape.permutation e (fun z => if P z.2 then 1 else 0)).symm
    _ = _ := Draw.prob_uniform_snd P

variable {r d : Fin k → ℕ} {Y : Type} {observe : Masks → Y}
  {A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) F}

/-- Each step has direct coordinates (interpolation) and residual forms
on the free space. These equations hold before assuming any rank.
No inverse for the change of coordinates 'read' is required. -/
structure Steps (size : ℕ) (observe : Masks → Y) (A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) F) where
  direct : Fin k → ℕ
  count : ∑ i, (direct i + r i) = size
  read : Y → ∀ i, (Fin (direct i) → F) × (Fin (r i) → F)
  effect : ∀ i, Masks →ₗ[F] (Fin (direct i) → F) × (Fin (r i) → F)
  agrees : ∀ m i, read (observe m) i = effect i m
  adjust : ∀ i, (Fin (direct i) → F) → (Fin (d i) → F) → Masks
  diagonal : ∀ i a v, effect i (adjust i a v) = (a, (effect i (adjust i a 0)).2 + A i *ᵥ v)
  later : ∀ i j, i < j → ∀ a v, effect j (adjust i a v) = 0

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

theorem Steps.solve {n : ℕ} [Fintype Y] (s : Steps n observe A)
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
        obtain ⟨v,hv⟩ := onto (A i) (good i) (gap.2 - (s.effect i (s.adjust i gap.1 0)).2)
        refine ⟨m + s.adjust i gap.1 v, ?_⟩
        intro j hj
        rw [map_add]
        by_cases e : i = j
        · subst j
          rw [s.diagonal,hv,add_sub_cancel,Prod.mk.eta]
          exact add_sub_cancel _ _
        have pos : i.val = k-1-l := rfl
        rw [s.later i j (by omega),add_zero]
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
