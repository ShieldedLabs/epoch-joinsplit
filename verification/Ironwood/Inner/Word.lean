module
public import Ironwood.Inner.Concrete
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open DriftLab Polynomial

/-- Rust F128::basis uses bit i in the low half, then bit i in the high half. -/
theorem basis_power (j : Fin 128) :
    gf128TraceBasis.basis j = gf64Hom (monbijouX64 ^ (j.val % 64)) *
      monbijouY128 ^ (j.val / 64) := by
  change monbijouBasis j = _
  rw [monbijouBasis, Module.Basis.reindex_apply, Module.Basis.smulTower_apply,
    PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

def pair (lo hi : GF64) := gf64Hom lo + gf64Hom hi * monbijouY128

theorem basis_low (j : Fin 64) :
    gf128TraceBasis.basis (j.castAdd 64) =
      pair (gf64FromU64 ((1 : UInt64) <<< UInt64.ofNat j.val)) 0 := by
  rw [basis_power,pair,gf64FromU64_shiftLeft_one]
  simp [Nat.mod_eq_of_lt j.isLt,Nat.div_eq_of_lt j.isLt]

theorem basis_high (j : Fin 64) :
    gf128TraceBasis.basis (Fin.natAdd 64 j) =
      pair 0 (gf64FromU64 ((1 : UInt64) <<< UInt64.ofNat j.val)) := by
  rw [basis_power,pair,gf64FromU64_shiftLeft_one,Fin.val_natAdd,
    show (64+j.val)%64 = j.val by omega,show (64+j.val)/64 = 1 by omega]
  simp

theorem quadratic_relation :
    monbijouY128 ^ 2 = 1 + gf64Hom monbijouX64 * monbijouY128 := by
  have h : AdjoinRoot.mk monbijouQuadPoly (X ^ 2 + C monbijouX64 * X + 1) = 0 := AdjoinRoot.mk_self
  rw [map_add,map_add,map_pow,map_mul,map_one,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at h
  change monbijouY128 ^ 2 + gf64Hom monbijouX64 * monbijouY128 + 1 = 0 at h
  rw [add_assoc] at h
  rw [add_comm 1]
  exact CharTwo.add_eq_zero.mp h

theorem pair_mul (a b c d : GF64) :
    pair a b * pair c d = pair (a*c + b*d) (a*d + b*c + monbijouX64*(b*d)) := by
  simp only [pair,map_add,map_mul]
  calc
    _ = gf64Hom a * gf64Hom c + (gf64Hom a * gf64Hom d + gf64Hom b * gf64Hom c) *
        monbijouY128 + gf64Hom b * gf64Hom d * monbijouY128^2 := by ring
    _ = _ := by rw [quadratic_relation]; ring

theorem inverse_frobenius (r : ℕ) (x : GF128) :
    (Frobenius.phi r).symm x = x ^ (2 ^ ((128 - r % 128) % 128)) := by
  apply (Frobenius.phi r).injective
  rw [RingEquiv.apply_symm_apply,iterateFrobeniusEquiv_def,← frobIter_apply,← frobIter_apply]
  exact (frobIter_frobInv (by decide) card_gf128 r x).symm

end Ironwood.Inner
