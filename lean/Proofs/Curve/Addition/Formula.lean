import Proofs.Curve.Group

namespace RecoveryJoinSplit.PointAddition

local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
abbrev F := ZMod baseModulus

/-- Public affine frame ABI. A finite Pallas point has nonzero y. -/
def coordinates : Point → F × F
  | .identity => (0,0)
  | .affine x y => (x,y)

def vertical (a b : F × F) : Prop := a.1 = b.1 ∧ ¬(a.2 = b.2 ∧ a.2 ≠ 0)
instance (a b : F × F) : Decidable (vertical a b) := inferInstanceAs (Decidable (_ ∧ ¬ _))

def numerator (a b : F × F) : F :=
  if a.1 = b.1 then a.1*a.1 + (a.1*a.1 + a.1*a.1) else b.2-a.2

def denominator (a b : F × F) : F :=
  if a.1 = b.1 then a.2+a.2 else b.1-a.1

def slopeCheck (a b : F × F) (slope : F) : Prop :=
  a ≠ (0,0) → b ≠ (0,0) → ¬ vertical a b → slope*denominator a b = numerator a b

def formula (a b : F × F) (slope : F) : F × F :=
  let rx := slope*slope-a.1-b.1
  (rx,slope*(a.1-rx)-a.2)

/-- Output of the three selectors in the compiled validated-addition program. -/
def result (a b : F × F) (slope : F) : F × F :=
  if a = (0,0) then b else if b = (0,0) then a else if vertical a b then (0,0) else formula a b slope

private theorem finite (x y u v slope : F)
    (hp : (Point.affine x y).onCurve) (hq : (Point.affine u v).onCurve)
    (checked : slopeCheck (x,y) (u,v) slope) :
    result (x,y) (u,v) slope = coordinates ((Point.affine x y).add (.affine u v)) := by
  have yh := PallasGroup.affine_y_ne_zero hp
  have pn : (x,y) ≠ (0,0) := by intro h; exact yh (congrArg Prod.snd h)
  have vh : v ≠ 0 := PallasGroup.affine_y_ne_zero hq
  have qn : ((u,v) : F × F) ≠ (0,0) := by intro h; exact vh (congrArg Prod.snd h)
  let a : F × F := (x,y)
  let b : F × F := (u,v)
  change a ≠ (0,0) at pn
  change b ≠ (0,0) at qn
  change result a b slope = _
  have target : coordinates ((Point.affine x y).add (.affine u v)) =
      if x = u ∧ y+v = 0 then (0,0)
      else formula a b (if x = u then 3*x*x*PallasGroup.powInv (2*y)
          else (v-y)*PallasGroup.powInv (u-x)) := by
    change (coordinates (if (decide (x=u) && decide (y+v=0)) then .identity
      else _) = _)
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split <;> rfl
  rw [target]
  have vertical_eq : vertical a b ↔ x = u ∧ y+v = 0 := by
    change (x = u ∧ ¬(y = v ∧ y ≠ 0)) ↔ _
    by_cases hx : x = u
    · have squares : y^2 = v^2 := by
        change y*y = x*x*x+5 at hp
        change v*v = u*u*u+5 at hq
        simpa [pow_two,hx] using hp.trans (by simpa only [hx] using hq.symm)
      have roots := sq_eq_sq_iff_eq_or_eq_neg.mp squares
      have two : (2:F) ≠ 0 := by decide
      constructor
      · rintro ⟨_,h⟩
        exact ⟨hx,add_eq_zero_iff_eq_neg.mpr (roots.resolve_left (fun eq => h ⟨eq,yh⟩))⟩
      · rintro ⟨_,inverse⟩
        refine ⟨hx,fun ⟨eq,_⟩ => ?_⟩
        have twice : (2:F)*v = 0 := by simpa [two_mul,eq] using inverse
        exact (mul_ne_zero two vh) twice
    · simp [hx]
  by_cases vert : vertical a b
  · simp only [result,ite_eq_right pn,ite_eq_right qn,ite_eq_left vert,ite_eq_left (vertical_eq.mp vert)]
  · have equation := checked pn qn vert
    have dn : denominator a b ≠ 0 := by
      by_cases same : x = u
      · change (if x=u then y+y else u-x) ≠ 0
        rw [ite_eq_left same,← two_mul]
        exact mul_ne_zero (by decide) yh
      · simpa [denominator,a,b,same] using sub_ne_zero.mpr (Ne.symm same)
    have hs : slope = numerator a b * PallasGroup.powInv (denominator a b) := by
      rw [PallasGroup.powInv_eq,← div_eq_mul_inv,eq_div_iff dn]
      exact equation
    simp only [result,ite_eq_right pn,ite_eq_right qn,ite_eq_right vert,ite_eq_right (mt vertical_eq.mpr vert)]
    apply congrArg (formula a b)
    rw [hs]
    by_cases same : x = u
    · simp only [numerator,denominator,a,b,same,ite_true,two_mul]
      congr 1; ring
    · simp [numerator,denominator,a,b,same]

/-- For any satisfying slope, the gated field equation and selectors recover
complete Pallas addition. Disabled branches impose no condition on the slope. -/
theorem correct (p q : Point) (hp : p.onCurve) (hq : q.onCurve) (slope : F)
    (checked : slopeCheck (coordinates p) (coordinates q) slope) :
    result (coordinates p) (coordinates q) slope = coordinates (p.add q) := by
  cases p with
  | identity => cases q <;> simp [result,coordinates,Point.add]
  | affine x y =>
    have yh : (y : F) ≠ 0 := PallasGroup.affine_y_ne_zero hp
    have pn : ((x,y) : F × F) ≠ (0,0) := by intro h; exact yh (congrArg Prod.snd h)
    cases q with
    | identity => simp [result,coordinates,pn,Point.add]
    | affine u v => exact finite x y u v slope hp hq checked

end RecoveryJoinSplit.PointAddition
