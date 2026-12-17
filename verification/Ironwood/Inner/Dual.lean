module
public import Ironwood.Inner.Word
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-! The trace dual of the Monbijou tower. The two relative duals
multiply, and the coefficients of the quotient by T-X are obtained
by descending synthetic division. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner.Dual
open Polynomial
open scoped Classical

private def indices : Fin 128 ≃ Fin gf64PowerBasis.dim × Fin gf128QuadPowerBasis.dim :=
  (((finCongr dim64).prodCongr (finCongr dim2)).trans
    ((Equiv.prodComm _ _).trans finProdFinEquiv)).symm

private theorem tower (i : Fin 128) :
    traceDual i = gf64Hom (gf64PowerBasis.basis.traceDual (indices i).1) *
      gf128QuadPowerBasis.basis.traceDual (indices i).2 := by
  let d := fun i => gf64Hom (gf64PowerBasis.basis.traceDual (indices i).1) *
    gf128QuadPowerBasis.basis.traceDual (indices i).2
  suffices h : ⇑monbijouBasis.traceDual = d from congrFun h i
  apply Module.Basis.traceDual_eq_iff.mpr
  intro a b
  have val : monbijouBasis b = gf64Hom (gf64PowerBasis.basis (indices b).1) *
      gf128QuadPowerBasis.basis (indices b).2 := by
    rw [monbijouBasis,Module.Basis.reindex_apply,Module.Basis.smulTower_apply,Algebra.smul_def]
    rfl
  rw [val,Algebra.traceForm_apply,← Algebra.trace_trace (S := GF64)]
  unfold d
  rw [mul_mul_mul_comm,← map_mul]
  change Algebra.trace (ZMod 2) GF64 (Algebra.trace GF64 GF128
    ((algebraMap GF64 GF128 _) * _)) = _
  rw [← Algebra.smul_def,map_smul,Module.Basis.trace_traceDual_mul]
  simp only [← indices.injective.eq_iff,Prod.ext_iff]
  by_cases h : (indices b).2 = (indices a).2 <;>
    simp only [h,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero,map_zero,
      Module.Basis.trace_traceDual_mul,and_true,and_false]

private theorem base_min : minpoly (ZMod 2) monbijouX64 = monbijouPoly64 :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic monbijouPoly64_monic_and_deg.1

private theorem quad_min : minpoly GF64 monbijouY128 = monbijouQuadPoly :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic monbijouQuadPoly_monic_and_deg.1

private theorem base_deriv :
    aeval monbijouX64 (derivative (minpoly (ZMod 2) monbijouX64)) = monbijouX64^2 + 1 := by
  have slope : derivative monbijouPoly64 = X^2 + 1 := by
    unfold monbijouPoly64
    simp only [map_add,derivative_X_pow,derivative_X,derivative_one]
    rw [show ((64 : ℕ) : ZMod 2) = 0 by decide,show ((4 : ℕ) : ZMod 2) = 0 by decide,
      show ((3 : ℕ) : ZMod 2) = 1 by decide]
    simp
  rw [base_min,slope,map_add,map_pow,aeval_X,map_one]

private theorem quad_deriv :
    aeval monbijouY128 (derivative (minpoly GF64 monbijouY128)) = gf64Hom monbijouX64 := by
  have slope : derivative monbijouQuadPoly = C monbijouX64 := by
    unfold monbijouQuadPoly
    simp only [map_add,derivative_X_pow,derivative_C_mul,derivative_X,derivative_one]
    rw [CharP.cast_eq_zero GF64 2]
    simp only [map_zero,zero_mul,zero_add,mul_one,add_zero]
  rw [quad_min,slope,aeval_C]
  rfl

def x := gf64Hom monbijouX64
def y := monbijouY128
def scale := (x * (x^2 + 1))⁻¹

theorem unit : x * (x^2 + 1) ≠ 0 := by
  have a := (Algebra.IsSeparable.isSeparable (ZMod 2) monbijouX64).aeval_derivative_ne_zero
    (minpoly.aeval (ZMod 2) monbijouX64)
  have b := (Algebra.IsSeparable.isSeparable GF64 monbijouY128).aeval_derivative_ne_zero
    (minpoly.aeval GF64 monbijouY128)
  rw [base_deriv] at a
  rw [quad_deriv] at b
  unfold x
  rw [← map_pow,← map_one gf64Hom,← map_add]
  exact mul_ne_zero b ((_root_.map_ne_zero gf64Hom).mpr a)

def value (i : ℕ) := gf64Hom ((minpolyDiv (ZMod 2) monbijouX64).coeff i) * scale

theorem top : value 63 = scale := by
  have integral : IsIntegral (ZMod 2) monbijouX64 := gf64PowerBasis.isIntegral_gen
  have hd := natDegree_minpolyDiv_succ integral
  rw [base_min,monbijouPoly64_monic_and_deg.2] at hd
  have monic := minpolyDiv_monic integral
  have h := (coeff_natDegree (p := minpolyDiv (ZMod 2) monbijouX64)).trans monic
  rw [show (minpolyDiv (ZMod 2) monbijouX64).natDegree = 63 by omega] at h
  rw [value,h,map_one,one_mul]

theorem descend (i : ℕ) (lt : i+1 < 64) :
    value i = value (i+1) * x +
      if i+1 = 4 ∨ i+1 = 3 ∨ i+1 = 1 then scale else 0 := by
  have coeff : monbijouPoly64.coeff (i+1) =
      if i+1 = 4 ∨ i+1 = 3 ∨ i+1 = 1 then 1 else 0 := by
    unfold monbijouPoly64
    simp only [coeff_add,coeff_X_pow,coeff_X,coeff_one,ite_eq_right (ne_of_lt lt)]
    split_ifs <;> first | omega | simp
    all_goals contradiction
  rw [value,value,coeff_minpolyDiv,base_min,coeff,map_add gf64Hom,map_mul gf64Hom,x]
  split <;> simp only [map_one,map_zero] <;> ring

private theorem quadratic (i : Fin gf128QuadPowerBasis.dim) :
    gf128QuadPowerBasis.basis.traceDual i = (if i.val = 0 then y+x else 1) / x := by
  rw [Module.Basis.traceDual_powerBasis_eq]
  change (minpolyDiv GF64 monbijouY128).coeff i.val /
    aeval monbijouY128 (derivative (minpoly GF64 monbijouY128)) = _
  rw [quad_deriv]
  have integral : IsIntegral GF64 monbijouY128 := gf128QuadPowerBasis.isIntegral_gen
  have hd := natDegree_minpolyDiv_succ integral
  rw [quad_min,monbijouQuadPoly_monic_and_deg.2] at hd
  have h := (coeff_natDegree (p := minpolyDiv GF64 monbijouY128)).trans (minpolyDiv_monic integral)
  rw [show (minpolyDiv GF64 monbijouY128).natDegree = 1 by omega] at h
  have high : i.val < 2 := i.isLt.trans_eq dim2
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hz | hz
  · have c : monbijouQuadPoly.coeff 1 = monbijouX64 := by
      unfold monbijouQuadPoly
      rw [coeff_add,coeff_add,coeff_X_pow,coeff_one]
      simp
    rw [hz,coeff_minpolyDiv,quad_min,c,h,one_mul,ite_eq_left rfl,add_comm]
    rfl
  · rw [hz,h,ite_eq_right (by decide)]
    rfl

private theorem factor (i : Fin 128) :
    gf128TraceBasis.dual i = value (i.val % 64) * (if i.val / 64 = 0 then y+x else 1) := by
  change traceDual i = _
  rw [tower,quadratic,Module.Basis.traceDual_powerBasis_eq]
  change gf64Hom ((minpolyDiv (ZMod 2) monbijouX64).coeff (i.val%64) /
    aeval monbijouX64 (derivative (minpoly (ZMod 2) monbijouX64))) *
    ((if i.val / 64 = 0 then y+x else 1) / x) = _
  rw [base_deriv,map_div₀,map_add gf64Hom,map_pow,map_one,value,scale,x,div_eq_mul_inv,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem low (i : Fin 64) :
    gf128TraceBasis.dual (i.castAdd 64) = value i.val * (y+x) := by
  rw [factor]
  simp [Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]

theorem high (i : Fin 64) :
    gf128TraceBasis.dual (Fin.natAdd 64 i) = value i.val := by
  rw [factor,Fin.val_natAdd,show (64+i.val)%64 = i.val by omega,ite_eq_right (by omega),mul_one]

end Ironwood.Inner.Dual
