module
public import Ironwood.Outer.ReedSolomon

/-! The normalized product basis for ordinary additive RS. Only distinctness
of the domain points is needed for the triangular basis argument. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.RS.Additive
open Drift.Binary Polynomial Finset
open scoped Classical

variable {s : Schedule} {F : Type} [Field F]
    (x : s.Position ↪ F) (fits : s.shape.m ≤ s.logN)

include fits in
theorem space (i : Fin s.shape.m) : 2^i.val < s.positions :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) (i.isLt.trans_le fits)

def vanish (i : Fin s.shape.m) : F[X] :=
  ∏ j : Fin (2^i.val), (X - C (x ⟨j.val,j.isLt.trans (space fits i)⟩))

def scale (i : Fin s.shape.m) : F :=
  eval (x ⟨2^i.val,space fits i⟩) (vanish x fits i)

theorem scale_ne (i : Fin s.shape.m) : scale x fits i ≠ 0 := by
  rw [scale,vanish,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun h => j.isLt.ne (congrArg Fin.val (x.injective h)).symm)

def factor (i : Fin s.shape.m) := C (scale x fits i)⁻¹ * vanish x fits i

theorem factor_degree (i : Fin s.shape.m) : (factor x fits i).natDegree = 2^i.val := by
  rw [factor,natDegree_C_mul (inv_ne_zero (scale_ne x fits i)),vanish,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem selected_ne (b : Bits s.shape.m) (i : Fin s.shape.m) :
    (if b i then factor x fits i else 1) ≠ 0 := by
  split
  · intro h
    have d := factor_degree x fits i
    rw [h,natDegree_zero] at d
    exact (Nat.two_pow_pos _).ne d
  · exact one_ne_zero

def element (b : Bits s.shape.m) : F[X] :=
  ∏ i, if b i then factor x fits i else 1

theorem degree (b : Bits s.shape.m) :
    (element x fits b).natDegree = (Drift.Coding.index _ b).val := by
  rw [element,natDegree_prod]
  · change _ = (finFunctionFinEquiv fun i => finTwoEquiv.symm (b i)).val
    rw [finFunctionFinEquiv_apply]
    apply sum_congr rfl
    intro i _
    cases b i <;> simp [factor_degree] <;> rfl
  · exact fun i _ => selected_ne x fits b i

def expand : s.Column F →ₗ[F] F[X] where
  toFun a := ∑ b, a b • element x fits b
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [smul_sum,mul_smul]

theorem mem (a : s.Column F) : expand x fits a ∈ degreeLT F (2^s.shape.m) := by
  rw [mem_degreeLT,degree_lt_iff_coeff_zero]
  intro n hn
  simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply]
  apply sum_eq_zero
  intro b _
  rw [coeff_eq_zero_of_natDegree_lt ((degree x fits b).trans_lt
    ((Drift.Coding.index _ b).isLt.trans_le hn)),smul_zero]

theorem injective : Function.Injective (expand x fits) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let t := univ.filter fun j => a j ≠ 0
  obtain ⟨b,hb,top⟩ := exists_max_image t (Drift.Coding.index _) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have eq := congrArg (fun p : F[X] => p.coeff (Drift.Coding.index _ b)) ha
  simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,coeff_zero] at eq
  rw [sum_eq_single_of_mem b (mem_univ _)] at eq
  · rw [← degree x fits b, Polynomial.coeff_natDegree,smul_eq_mul] at eq
    have nz : element x fits b ≠ 0 := by
      exact prod_ne_zero_iff.mpr fun i _ => selected_ne x fits b i
    exact mul_ne_zero (mem_filter.mp hb).2 (leadingCoeff_ne_zero.mpr nz) eq
  · intro j _ diff
    by_cases h : a j = 0
    · simp [h]
    have lt := lt_of_le_of_ne (top j (mem_filter.mpr ⟨mem_univ _,h⟩))
      ((Drift.Coding.index _).injective.ne diff)
    rw [coeff_eq_zero_of_natDegree_lt ((degree x fits j).trans_lt lt),smul_zero]

theorem bijective [Finite F] :
    Function.Bijective ((expand x fits).codRestrict _ (mem x fits)) := by
  let e := (Code.coefficients (s := s) x).basis
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofEquiv _ e.toEquiv
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => injective x fits (congrArg Subtype.val h),Fintype.card_congr e.toEquiv⟩

def code [Finite F] : Code s F where
  points := x
  basis := LinearEquiv.ofBijective ((expand x fits).codRestrict _ (mem x fits)) (bijective x fits)

end Ironwood.Outer.RS.Additive
