import Proofs.Curve.Tangent
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Identify the statement's complete affine addition with the group law on
the nonsingular Pallas curve, including the identity and vertical lines. -/
namespace RecoveryJoinSplit.PallasGroup
noncomputable section
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
abbrev F := ZMod baseModulus
def curve : WeierstrassCurve.Affine F := ⟨0,0,0,0,5⟩
abbrev G := curve.Point

private theorem delta : curve.Δ ≠ 0 := by decide

theorem nonsingular (x y : F) : curve.Nonsingular x y ↔ (Point.affine x y).onCurve := by
  rw [← curve.equation_iff_nonsingular_of_Δ_ne_zero delta,curve.equation_iff]
  change _ ↔ y*y = x*x*x + 5
  simp [curve,pow_succ]

def forget : G → Point
  | .zero => .identity
  | .some x y _ => .affine x y

def lift : (a : Point) → a.onCurve → G
  | .identity, _ => .zero
  | .affine x y, h => .some x y ((nonsingular x y).mpr h)

@[simp] theorem forget_lift (a : Point) (h : a.onCurve) : forget (lift a h) = a := by
  cases a <;> rfl

theorem forget_onCurve (p : G) : (forget p).onCurve := by
  cases p with
  | zero => trivial
  | some x y h => exact (nonsingular x y).mp h

def powInv (d : F) : F := (Nat.powMod d.val (baseModulus-2) baseModulus : Nat)
theorem powInv_eq (d : F) : powInv d = d⁻¹ := by
  rw [powInv,Nat.powMod_def,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
  by_cases hd : d = 0
  · simp [hd,show baseModulus-2 ≠ 0 by decide]
  apply mul_right_cancel₀ hd
  rw [← pow_succ,show baseModulus-2+1 = baseModulus-1 by decide,
    ZMod.pow_card_sub_one_eq_one hd,inv_mul_cancel₀ hd]

private def rawSlope (x y u v : F) : F :=
  if x = u then 3*x*x*powInv (2*y) else (v-y)*powInv (u-x)

private theorem slope_eq (x y u v : F) (h : ¬(x = u ∧ y = -v)) :
    rawSlope x y u v = curve.slope x u y v := by
  by_cases hx : x = u
  · have hy : y ≠ curve.negY u v := by simpa [curve, WeierstrassCurve.Affine.negY] using (fun hy => h ⟨hx,hy⟩ : y ≠ -v)
    rw [curve.slope_of_Y_ne hx hy]
    simp [rawSlope,hx,powInv_eq,curve,WeierstrassCurve.Affine.negY,div_eq_mul_inv,
      pow_two,two_mul,mul_assoc]
  · rw [curve.slope_of_X_ne hx]
    simp only [rawSlope,hx,ite_false,powInv_eq,← div_eq_mul_inv]
    rw [← neg_sub y v,← neg_sub x u,neg_div_neg_eq]

/-- The full affine formula agrees with Pallas group addition. -/
theorem forget_add (a b : G) : forget (a+b) = (forget a).add (forget b) := by
  cases a with
  | zero => rfl
  | some x y ha =>
    cases b with
    | zero => rfl
    | some u v hb =>
      change forget (.some x y ha + .some u v hb) =
        (if (decide (x = u) && decide (y+v = 0)) then .identity else
          let s := rawSlope x y u v
          let xx := s*s-x-u
          .affine xx (s*(x-xx)-y))
      by_cases h : x = u ∧ y = -v
      · have hy : y = curve.negY u v := by simpa [curve,WeierstrassCurve.Affine.negY] using h.2
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq h.1 hy]
        simp [h.1,h.2,forget]
      · have hv : ¬(x = u ∧ y = curve.negY u v) := by
          simpa [curve,WeierstrassCurve.Affine.negY] using h
        rw [WeierstrassCurve.Affine.Point.add_some hv]
        simp only [Bool.and_eq_true,decide_eq_true_eq,add_eq_zero_iff_eq_neg,h,ite_false,
          forget,slope_eq x y u v h]
        generalize curve.slope x u y v = s
        change Point.affine (curve.addX x u s) (curve.addY x u y s) =
          Point.affine (s*s-x-u : F) (s*(x-(s*s-x-u))-y : F)
        apply congrArg₂ (fun (a b : F) => Point.affine a b)
        all_goals simp [curve,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negY,pow_two]
        ring

theorem add_onCurve (a b : Point) (ha : a.onCurve) (hb : b.onCurve) : (a.add b).onCurve := by
  simpa only [forget_add,forget_lift] using forget_onCurve (lift a ha + lift b hb)

theorem add_comm (a b : Point) (ha : a.onCurve) (hb : b.onCurve) : a.add b = b.add a := by
  simpa only [forget_add,forget_lift] using congrArg forget (_root_.add_comm (lift a ha) (lift b hb))

theorem add_assoc (a b c : Point) (ha : a.onCurve) (hb : b.onCurve) (hc : c.onCurve) :
    (a.add b).add c = a.add (b.add c) := by
  simpa only [forget_add,forget_lift] using
    congrArg forget (_root_.add_assoc (lift a ha) (lift b hb) (lift c hc))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Every affine solution to the Pallas equation has nonzero y. In particular
the circuit can distinguish the encoded identity by testing y alone. -/
theorem affine_y_ne_zero {x y : F} (onCurve : (Point.affine x y).onCurve) : y ≠ 0 := by
  intro hy
  change y*y = x*x*x + 5 at onCurve
  rw [hy,zero_mul] at onCurve
  have hx : x ≠ 0 := by
    intro h
    rw [h,zero_mul,zero_mul,zero_add] at onCurve
    exact (by decide : (0 : F) ≠ 5) onCurve
  have cube : x^3 = (-5 : F) := by linear_combination -onCurve
  let e := (baseModulus-1)/3
  have expEq : 3*e = baseModulus-1 := by decide
  have h := congrArg (fun z : F => z^e) cube
  change (x^3)^e = (-5 : F)^e at h
  rw [← pow_mul,expEq,ZMod.pow_card_sub_one_eq_one hx] at h
  have residue : (Nat.powMod (-5 : F).val e baseModulus : F) = (-5 : F)^e := by
    rw [Nat.powMod_def,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
  exact (by decide : (Nat.powMod (-5 : F).val e baseModulus : F) ≠ 1) (residue.trans h.symm)

private def scaleStep (k : Nat) (v : Point × Point) (i : Nat) : Point × Point :=
  (if k.testBit i then v.1.add v.2 else v.1, v.2.add v.2)

private theorem scalePrefix (g : G) (k n : Nat) :
    (List.range n).foldl (scaleStep k) (.identity,forget g) =
      (forget ((k % 2^n) • g), forget ((2^n : Nat) • g)) := by
  induction n with
  | zero => simp [Nat.mod_one,forget]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,scaleStep,← forget_add]
    have digit : k / 2^n % 2 = 1 ↔ k.testBit n = true := by
      rw [Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_div_two_pow,Nat.zero_add]
    have twice : ((2^n : Nat) • g) + (2^n : Nat) • g = (2^(n+1) : Nat) • g := by
      rw [← add_smul,pow_succ,Nat.mul_two]
    rw [twice]
    congr 1
    rw [pow_succ,Nat.mod_mul]
    by_cases h : k.testBit n = true
    · simp [h,digit.mpr h,add_smul]
    · have zero : k / 2^n % 2 = 0 := by
        have := Nat.mod_lt (k / 2^n) (by decide : 0 < 2)
        have := mt digit.mp h
        omega
      simp [h,zero]

/-- The spending-key specification's 255-bit loop is ordinary scalar multiplication
in the Pallas group, for every canonical scalar and every curve point. -/
theorem scale_eq (g : G) (k : Scalar) : (forget g).scale k = forget (k.val • g) := by
  have bound := Nat.lt_trans k.isLt (by decide : scalarModulus < 2^255)
  change ((List.range 255).foldl (scaleStep k.val) (.identity,forget g)).1 = _
  simpa only [Nat.mod_eq_of_lt bound] using
    congrArg Prod.fst (scalePrefix g k.val 255)

end
end RecoveryJoinSplit.PallasGroup
