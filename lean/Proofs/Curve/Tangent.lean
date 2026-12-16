import Spec.Recovery.Primitives
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Primality

/-! The field equations for the identity table entry in the tuned Recovery
double-and-add frame, specialized to the independently specified Pallas group law. -/
namespace RecoveryJoinSplit.Tangent

set_option maxHeartbeats 4000000 in
theorem basePrime : Nat.Prime baseModulus := by
  unfold baseModulus
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 463, 539204044132271846773, 8999194758858563409123804352480028797519453] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 2531, 115603, 1197907, 22160661629, 325086459374267] },
    .lucas { root := 2, primeFactors := [2, 509, 413527, 772231] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 25741] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 41] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 41655379] },
    .lucas { root := 2, primeFactors := [2, 3, 6942563] },
    .lucas { root := 2, primeFactors := [2, 11, 17, 19, 977] },
    .lucas { root := 3, primeFactors := [2, 3, 53, 3767] },
    .lucas { root := 5, primeFactors := [2, 7, 269] },
    .lucas { root := 2, primeFactors := [2, 3, 19267] },
    .lucas { root := 3, primeFactors := [2, 3, 13, 19] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 23] },
    .lucas { root := 5, primeFactors := [2, 3, 89, 14923, 417677162933] },
    .lucas { root := 2, primeFactors := [2, 59, 1973, 897019] },
    .lucas { root := 2, primeFactors := [2, 3, 149503] },
    .lucas { root := 3, primeFactors := [2, 3, 24917] },
    .lucas { root := 2, primeFactors := [2, 6229] },
    .lucas { root := 2, primeFactors := [2, 3, 173] },
    .lucas { root := 2, primeFactors := [2, 17, 29] },
    .lucas { root := 2, primeFactors := [2, 3, 829] }])

local instance : Fact baseModulus.Prime := ⟨basePrime⟩
private abbrev F := ZMod baseModulus

/-- The 255-bit affine field encoding used by the statement and the prime field
used for cancellation have the same representatives and arithmetic. -/
private def fieldInv (d : F) : F := (Nat.powMod d.val (baseModulus-2) baseModulus : Nat)

private theorem fieldInv_mul (d : F) (hd : d ≠ 0) : fieldInv d * d = 1 := by
  rw [fieldInv,Nat.powMod_def,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val,← pow_succ]
  rw [show baseModulus-2+1 = baseModulus-1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hd

/-- Output selected by the field operations with a zero table entry. A zero
y-coordinate selects the identity in the last multiplexer. -/
def result (x y slope : Base) : Point :=
  if y = 0 then .identity else
    let ox := slope*slope-x-x
    .affine ox (slope*(x-ox)-y)

/-- The checked second slope is unique whenever the accumulator is finite
with nonzero y. Its value uses the spec's exponentiation-based inverse. -/
theorem uniqueSlope (x y : Base) (hy : y ≠ 0) :
    ∃! s : Base, s*(y+y) = x*x+(x*x+x*x) := by
  let u : F := x
  let v : F := y
  have hv : v ≠ 0 := hy
  have two : (2 : F) ≠ 0 := by decide
  have hd : 2*v ≠ 0 := mul_ne_zero two hv
  have cancel := fieldInv_mul (2*v) hd
  let s : F := 3*u*u*fieldInv (2*v)
  have good : s*(v+v) = u*u+(u*u+u*u) := by
    change 3*u*u*fieldInv (2*v)*(v+v) = _
    rw [← two_mul,mul_assoc,cancel,mul_one]
    ring
  refine ⟨s,good,?_⟩
  intro t checked
  let other : F := t
  change other*(v+v) = u*u+(u*u+u*u) at checked
  change other = s
  exact mul_right_cancel₀ (show v+v ≠ 0 by rwa [← two_mul]) (checked.trans good.symm)

/-- At a finite accumulator the slope equation forces the identity-table-entry
branch to return precisely (A + O) + A in the independent statement's law. -/
theorem identityEntry_affine (x y s : Base)
    (checked : y ≠ 0 → s*(y+y) = x*x+(x*x+x*x)) :
    result x y s = ((Point.affine x y).add .identity).add (.affine x y) := by
  let u : F := x
  let v : F := y
  by_cases hy : y = 0
  · subst y
    simp [result,Point.add]
    rfl
  have two : (2 : F) ≠ 0 := by decide
  have hd : 2*v ≠ 0 := mul_ne_zero two hy
  have cancel := fieldInv_mul (2*v) hd
  let ss : F := s
  let slope : F := 3*u*u*fieldInv (2*v)
  have hs : ss = slope := by
    dsimp only [slope]
    apply mul_right_cancel₀ hd
    rw [mul_assoc,cancel,mul_one,two_mul]
    calc
      _ = u*u+(u*u+u*u) := checked hy
      _ = _ := by ring
  have hn : y+y ≠ 0 := by
    change v+v ≠ (0 : F)
    rwa [← two_mul]
  change result x y s = if x = x && y + y = (0 : Base) then .identity else _
  simp only [result,hy,decide_true,hn,decide_false,Bool.true_and,Bool.false_eq_true,ite_false,ite_true]
  let coords (a : F) : Point :=
    let ox := a*a-u-u
    .affine ox (a*(u-ox)-v)
  change coords ss = coords slope
  exact congrArg coords hs

/-- All accumulator points, including the identity represented by (0,0).
The branch computes the independently specified double under its one gated
field equation, with no hypothesis on the slope when the gate is disabled. -/
theorem identityEntry (A : Point) (s : Base)
    (checked : match A with
      | .identity => True
      | .affine x y => y ≠ 0 → s*(y+y) = x*x+(x*x+x*x)) :
    (match A with
      | .identity => result 0 0 s
      | .affine x y => result x y s) = (A.add .identity).add A := by
  cases A with
  | identity => rfl
  | affine x y => exact identityEntry_affine x y s checked

end RecoveryJoinSplit.Tangent
