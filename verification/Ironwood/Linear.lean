module
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring

/-! Algebra at the interface between the inner and outer proofs.
All claims concern a single fixed candidate. No transcript or decoder assumptions here. -/
public section
namespace Ironwood.Linear
variable {F : Type*} [Field F] [CharP F 2]

theorem sevenSquares (h b p : Fin 7 → F) (roots : ∀ i, h i ^ 2 = b i) :
    (∑ i, h i * p i) ^ 2 = ∑ i, b i * p i ^ 2 := by
  rw [CharTwo.sum_sq]
  simp only [mul_pow, roots]

@[expose] def residual (L t S A B l r s C u X Y a d : F) : F :=
  L + Y*B + u^2*C + a*(S+u*r) + d*(l*A+u^2*s) + t + X^2 + a*X + d*Y

/-- Account for arbitrary helper and response errors, even for adaptive X and Y. -/
theorem deviations (L t S A B l r s C u X Y a d : F) :
    residual L t S A B l r s C u X Y a d =
    (L+t+l*A*B+S^2) + u^2*(C+r^2+s*B) + (X+S+u*r)^2 +
      B*(Y+l*A+u^2*s) + a*(X+S+u*r) + d*(Y+l*A+u^2*s) := by
  symm
  rw [CharTwo.add_sq, CharTwo.add_sq]
  let z := l*A*B + S^2 + u^2*(r^2+s*B)
  calc
    _ = residual L t S A B l r s C u X Y a d + (z + z) := by
      unfold residual z
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

theorem honest (L t S A B l r s u a d : F) :
    residual L t S A B l r s (r^2+s*B) u (S+u*r) (l*A+u^2*s) a d =
      L+t+l*A*B+S^2 := by
  rw [deviations, add_assoc (r^2+s*B), add_assoc (S+u*r), add_assoc (l*A+u^2*s)]
  simp only [CharTwo.add_self_eq_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

theorem oneBadChallenge {E D u v : F} (bad : E ≠ 0)
    (hu : E + u^2*D = 0) (hv : E + v^2*D = 0) : u = v := by
  have nz : D ≠ 0 := fun h => bad (by simpa [h] using hu)
  have hsq := mul_right_cancel₀ nz (add_left_cancel (hu.trans hv.symm))
  have h : (u+v)^2 = 0 := by rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact add_right_cancel ((eq_zero_of_pow_eq_zero h).trans (CharTwo.add_self_eq_zero v).symm)

omit [CharP F 2] in
/-- Fix the other batch coin and put every constant term into k. -/
theorem oneBadWeight {k e a b : F} (ne : e ≠ 0)
    (ha : k + a*e = 0) (hb : k + b*e = 0) : a = b :=
  mul_right_cancel₀ ne (add_left_cancel (ha.trans hb.symm))

/-- Inverting the responses in isolation does not condition on prior pins. -/
theorem uniqueMask (k x : F) {u : F} (nz : u ≠ 0) :
    ∃! r : F, k + u*r = x := by
  refine ⟨(x+k)/u, ?_, fun y hy => ?_⟩
  · change k + u * ((x+k)/u) = x
    rw [mul_div_cancel₀ _ nz, add_comm x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · apply mul_left_cancel₀ nz
    rw [mul_div_cancel₀ _ nz, ← hy, add_comm k, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [CharP F 2] in
/-- The pure mask minor at the zero specialization of earlier folds.
    b0 and b2 are the distinct evaluations of the affine child basis function. -/
theorem specializedMinor {u0 u2 b0 b2 g0 g2 : F} (hu : u2 ≠ u0) (hb : b2 ≠ b0)
    (h0 : g0 ≠ 0) (h2 : g2 ≠ 0) :
    (g0+g2)*((u0-1)*g0*b0+(u2-1)*g2*b2) -
      (g0*b0+g2*b2)*((u0-1)*g0+(u2-1)*g2) ≠ 0 := by
  convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu) (mul_ne_zero h0 h2))
    (sub_ne_zero.mpr hb) using 1
  ring

omit [CharP F 2] in
/-- The twelve changes to the committed-word weights implement the batched
    residual. L includes all original linear coefficients, even on A, B and P. -/
theorem sparseUpdates (L t A B l r s C u X Y a d : F) (h P : Fin 7 → F) :
    L + (d*l)*A + Y*B + (∑ i, (a*h i)*P i) +
      (a*u)*r + (d*u^2)*s + u^2*C + (t+X^2+a*X+d*Y) =
    residual L t (∑ i, h i * P i) A B l r s C u X Y a d := by
  simp_rw [mul_assoc a (h _) _]
  rw [← Finset.mul_sum]
  unfold residual
  ring

/-- Given the two equations checked at the end, the verifier recovers
    both omitted coordinates whenever its actual determinant is nonzero. -/
theorem terminal (c0 c1 z x0 x1 : F) (nz : c1+c0*z ≠ 0) :
    let p := x0+z*x1
    let q := c0*x0+c1*x1
    let y1 := (c1+c0*z)⁻¹ * (q + c0*p)
    (p + z*y1, y1) = (x0,x1) := by
  dsimp only
  have eq : (c0*x0+c1*x1) + c0*(x0+z*x1) = (c1+c0*z)*x1 := by
    calc
      _ = (c1+c0*z)*x1 + (c0*x0+c0*x0) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [eq, inv_mul_cancel_left₀ nz, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The missing linear coefficient of a quadratic with sum T over 0,1. -/
theorem decompress (c0 c1 c2 : F) :
    c0 + (c0+c1+c2) + c2 = c1 := by
  rw [add_assoc c0 c1, ← add_assoc c0 c0, CharTwo.add_self_eq_zero, zero_add,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Ironwood.Linear
