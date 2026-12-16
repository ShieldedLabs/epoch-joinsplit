import Proofs.Curve.Endomorphism

/-! Semantics of the two- and four-way point checks with the concrete GLV
coefficients. The four-way check determines the hinted point uniquely. -/
namespace RecoveryJoinSplit.PallasGroup.ScalarSplit
open Ironwood.R1CS.Circuit.JoinSplit (lambda)
open Endomorphism
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
attribute [local irreducible] lambda

theorem smul_congr {a b : Int} (same : a ≡ b [ZMOD (scalarModulus : Int)]) (p : G) :
    a • p = b • p := by
  by_cases hp : p = 0
  · simp only [hp,zsmul_zero]
  apply zsmul_eq_zsmul_iff_modEq.mpr
  rwa [order_of_nonzero p hp]

def image (p : G) : G := lift (transform (forget p)) (Eq.mpr (congrArg Point.onCurve (eigenvalue p)) (forget_onCurve (lambda • p)))

private theorem forget_injective : Function.Injective forget := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) eqn <;> cases eqn <;> rfl

theorem image_eq (p : G) : image p = (lambda : Int) • p := by
  have eqn : forget (image p) = forget (lambda • p) := (forget_lift ..).trans (eigenvalue p)
  exact (forget_injective eqn).trans (natCast_zsmul p lambda).symm

def coefficient (a b : Int) := a + b * lambda

def combine (a b : Int) (p : G) := a • p + b • image p

theorem combine_eq (a b : Int) (p : G) : combine a b p = coefficient a b • p := by
  rw [combine,image_eq,← mul_smul,← add_zsmul,coefficient]

/-- The two-way scalar relation suffices for the signed point sum. -/
theorem twoWay (a b k : Int) (p : G)
    (scalar : coefficient a b ≡ k [ZMOD (scalarModulus : Int)]) : combine a b p = k • p := by
  rw [combine_eq]
  exact smul_congr scalar p

/-- Small nonzero coefficient pairs yield finite entries on every finite
input point. This includes the signed digits of the two-way multiplier. -/
theorem finiteEntry (a b : Int) {p : G} (hp : p ≠ 0)
    (ha : -2^65 ≤ a ∧ a ≤ 2^65) (hb : -2^65 ≤ b ∧ b ≤ 2^65)
    (pair : ¬(a = 0 ∧ b = 0)) : combine a b p ≠ 0 := by
  intro zero
  have eqn : coefficient a b • p = (0 : Int) • p := (combine_eq ..).symm.trans (zero.trans (zero_zsmul _).symm)
  have h := zsmul_eq_zsmul_iff_modEq.mp eqn
  rw [order_of_nonzero p hp] at h
  exact Ironwood.R1CS.Circuit.JoinSplit.Split.ne_zero a b ha hb pair
    ((show coefficient a b % (scalarModulus : Int) = 0 % (scalarModulus : Int) from h).trans (Int.zero_emod _))

/-- The two operands of a Babai table chord are distinct, including when
the second operand is a negated endomorphism image. -/
theorem distinctOperands (a b : Int) {p : G} (hp : p ≠ 0)
    (ha : -2^65 ≤ a ∧ a ≤ 2^65) (hb : -2^65 ≤ b ∧ b ≤ 2^65)
    (pair : ¬(a = 0 ∧ b = 0)) : a • p ≠ b • image p := by
  intro same
  apply finiteEntry a (-b) hp ha (by omega) (by omega)
  simp [combine, same]

/-- The four-way equality accepts precisely the true product, including
zero scalars. Denominator nonvanishing follows from the split frame's
signed bounds and its exclusion of the all-zero denominator. -/
theorem fourWay (a b c d k : Int) (p q : G)
    (hc : -2^65 ≤ c ∧ c ≤ 2^65) (hd : -2^65 ≤ d ∧ d ≤ 2^65)
    (nonzero : ¬(c = 0 ∧ d = 0))
    (scalar : coefficient a b ≡ k * coefficient c d [ZMOD (scalarModulus : Int)]) :
    combine a b p = combine c d q ↔ q = k • p := by
  have congruence := smul_congr scalar p
  rw [mul_comm k, mul_smul] at congruence
  rw [combine_eq,combine_eq,congruence]
  refine ⟨fun eqn => ?_,fun h => h ▸ rfl⟩
  by_contra bad
  let dif := q - k • p
  have hdif : dif ≠ 0 := sub_ne_zero.mpr bad
  have kills : coefficient c d • dif = (0 : Int) • dif := by
    simp [dif,zsmul_sub,eqn]
  have modZero := zsmul_eq_zsmul_iff_modEq.mp kills
  rw [order_of_nonzero dif hdif] at modZero
  exact Ironwood.R1CS.Circuit.JoinSplit.Split.ne_zero c d hc hd nonzero
    ((show coefficient c d % (scalarModulus : Int) = 0 % (scalarModulus : Int) from modZero).trans (Int.zero_emod _))

end RecoveryJoinSplit.PallasGroup.ScalarSplit
