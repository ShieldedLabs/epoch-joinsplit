import Proofs.Curve.Order
import Circuit.JoinSplit.Group
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Eval

/-! The GLV coordinate transform used by both variable-base schedules,
with its actual eigenvalue established on the Pallas group. -/
namespace RecoveryJoinSplit.PallasGroup.Endomorphism
open Ironwood.R1CS.Circuit.JoinSplit (zeta lambda)
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
local instance : Fact scalarModulus.Prime := ⟨scalarPrime⟩

private def z : F := (zeta : Nat)
private theorem cube : z^3 = 1 := by decide
private theorem nz : z ≠ 0 := by decide

private def scaleX (x : F) : F := z*x

def transform : Point → Point
  | .identity => .identity
  | .affine x y => .affine (scaleX x) y

private def slope (x y u v : F) : F :=
  if x = u then 3*x*x*powInv (2*y) else (v-y)*powInv (u-x)

private theorem slopeTransform (x y u v : F) :
    slope (z*x) y (z*u) v = z^2*slope x y u v := by
  have same : z*x = z*u ↔ x = u := mul_right_inj' nz
  have inv : z⁻¹ = z^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',cube]
  by_cases hx : x = u
  · simp only [slope,hx,ite_true]; ring
  · simp only [slope,same,hx,ite_false,← mul_sub,powInv_eq,mul_inv_rev,inv]
    ring

private def result (x y u s : F) : Point :=
  let rx := s*s-x-u
  .affine rx (s*(x-rx)-y)

private theorem resultTransform (x y u s : F) :
    transform (result x y u s) = result (z*x) y (z*u) (z^2*s) := by
  have rx : z*(s*s-x-u) = z^2*s*(z^2*s)-z*x-z*u := by
    linear_combination -(z*s^2)*(cube)
  change Point.affine (z*(s*s-x-u)) (s*(x-(s*s-x-u))-y : F) =
    Point.affine _ (z^2*s*(z*x-(z^2*s*(z^2*s)-z*x-z*u))-y : F)
  rw [← rx]
  apply congrArg (fun b : F => Point.affine (z*(s*s-x-u)) b)
  linear_combination -(s*(x-(s*s-x-u)))*cube

/-- The coordinate map commutes with the independent complete affine formula. -/
theorem transform_add (a b : Point) : transform (a.add b) = (transform a).add (transform b) := by
  cases a with
  | identity => rfl
  | affine x y =>
    cases b with
    | identity => rfl
    | affine u v =>
      change transform (if decide (x = u) && decide ((y : F)+v = 0) then .identity else
        result x y u (slope x y u v)) =
        (if decide (scaleX x = scaleX u) && decide ((y : F)+v = 0) then .identity else
        result (scaleX x) y (scaleX u) (slope (scaleX x) y (scaleX u) v))
      rw [show decide (scaleX x = scaleX u) = decide (x = u) from decide_eq_decide.mpr (mul_right_inj' nz)]
      split
      · rfl
      · exact (resultTransform x y u (slope x y u v)).trans
          (congrArg (result (scaleX x) y (scaleX u)) (slopeTransform x y u v).symm)

set_option maxRecDepth 8192 in
private def eigenTable : Array OrderTrace.Entry := eval% OrderTrace.generate lambda

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem eigenChecked :
    (∀ j : Fin 255, OrderTrace.step eigenTable lambda j.val = some (OrderTrace.acc eigenTable (j.val+1))) ∧
    OrderTrace.acc eigenTable 0 = .identity ∧
    OrderTrace.acc eigenTable 255 = transform (forget OrderTrace.generator) := by decide

private theorem eigenBase : transform (forget OrderTrace.generator) = forget (lambda • OrderTrace.generator) :=
  eigenChecked.2.2.symm.trans (OrderTrace.multiple eigenTable lambda eigenChecked.1
    (by decide) eigenChecked.2.1)

/-- Every valid point, including the identity, is sent to its multiple by the
same scalar lambda that appears in the split constraints. -/
theorem eigenvalue (g : G) : transform (forget g) = forget (lambda • g) := by
  obtain ⟨n,rfl⟩ := mem_multiples_of_prime_card (g' := g) card_eq_scalar OrderTrace.generator_ne_zero
  change transform (forget (n • OrderTrace.generator)) = forget (lambda • (n • OrderTrace.generator))
  induction n with
  | zero => simp only [zero_nsmul,smul_zero]; rfl
  | succ n ih =>
    rw [succ_nsmul,forget_add,transform_add,ih,eigenBase,nsmul_add,forget_add]

end RecoveryJoinSplit.PallasGroup.Endomorphism
