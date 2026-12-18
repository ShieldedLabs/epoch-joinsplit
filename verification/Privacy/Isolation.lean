import Privacy.Minor

/-!
# Two independent readings of one OOD form

The compensating coefficients can depend arbitrarily on the positions.
Only the leading indices matter. In odds coordinates, the curve with
coordinates T^(2^i) gives each Boolean monomial its own degree. Setting
bit i to zero preserves one leading term and removes the other.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Crossing
open Polynomial DriftLab.Binary Ironwood.Coding Ironwood.Inner
open scoped Classical

variable {b : ℕ}

def reading (w : Bits b → F) (x : Input b) : F := ∑ u, w u * basis x u

/-- All the changes required to preserve previous readings are below p. -/
def Leading (w : Bits b → F) (p : Bits b) : Prop :=
  w p = 1 ∧ ∀ u, w u ≠ 0 → index b u ≤ index b p

private def poly (w : Bits b → F) : F[X] :=
  ∑ u, C (w u) * X ^ (index b u).val

private theorem bound {w : Bits b → F} {m : ℕ}
    (h : ∀ u, w u ≠ 0 → (index b u).val ≤ m) : (poly w).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro u _
  by_cases e : w u = 0
  · simp [e]
  · simpa [natDegree_C_mul e] using h u e

private theorem top {w : Bits b → F} {p : Bits b} (h : Leading w p) :
    poly w ≠ 0 ∧ (poly w).natDegree = (index b p).val := by
  have nz : (poly w).coeff (index b p).val ≠ 0 := by
    rw [poly,finsetSum_coeff,Finset.sum_eq_single p]
    · simp [h.1]
    · intro u _ ne
      exact (coeff_C_mul_X_pow ..).trans (ite_eq_right fun e => ne ((index b).injective (Fin.ext e.symm)))
    · simp
  exact ⟨fun e => nz (by rw [e,coeff_zero]),natDegree_eq_of_le_of_coeff_ne_zero (bound h.2) nz⟩

private def clear (w : Bits b → F) (i : Fin b) (u : Bits b) : F :=
  if u i then 0 else w u

private theorem separates {f g : Bits b → F} {p q : Bits b} (hf : Leading f p)
    (hg : Leading g q) (i : Fin b) (hp : p i = false) (hq : q i = true) :
    poly (clear f i) * poly g ≠ poly (clear g i) * poly f := by
  have lo : Leading (clear f i) p := by
    refine ⟨by simp [clear,hp,hf.1],fun u h => hf.2 u fun z => h (by simp [clear,z])⟩
  obtain ⟨nf,df⟩ := top lo
  obtain ⟨ng,dg⟩ := top hg
  intro e
  have n : poly (clear g i) ≠ 0 := left_ne_zero_of_mul (e ▸ mul_ne_zero nf ng)
  have lt : (poly (clear g i)).natDegree < (index b q).val := by
    by_contra! bad
    have eq := le_antisymm (bound (w := clear g i) (m := (index b q).val)
      (fun u h => hg.2 u fun z => h (by simp [clear,z]))) bad
    apply (leadingCoeff_ne_zero.mpr n)
    rw [leadingCoeff,eq,poly,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro u _
    rw [coeff_C_mul_X_pow]
    split
    · next h =>
      have := (index b).injective (Fin.ext h)
      subst u
      simp [clear,hq]
    · rfl
  have le := natDegree_mul_le (p := poly (clear g i)) (q := poly f)
  rw [← e,natDegree_mul nf ng,df,dg,(top hf).2] at le
  omega

private def curve (t : F) : Input b := fun j => t^(2^j.val) / (1 + t^(2^j.val))

private theorem onCurve (w : Bits b → F) (t : F) (ht : 1 + t ≠ 0) :
    (poly w).eval t = reading w (curve t) * ∏ j : Fin b, (1 + t^(2^j.val)) := by
  rw [poly,eval_finsetSum,reading,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_assoc]
  congr 1
  change t ^ (finFunctionFinEquiv fun j => finTwoEquiv.symm (u j)).val = _
  rw [finFunctionFinEquiv_apply,← Finset.prod_pow_eq_pow_sum,basis,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have nz : 1 + t^(2^j.val) ≠ 0 := by
    simpa only [add_pow_expChar_pow _ _ 2,one_pow] using pow_ne_zero (2^j.val) ht
  unfold curve
  cases u j
  · change t^(0 * 2^j.val) = (1 - _ / _) * _
    rw [zero_mul,pow_zero,sub_mul,div_mul_cancel₀ _ nz,one_mul,add_sub_cancel_right]
  · change t^(1 * 2^j.val) = _ / _ * _
    rw [one_mul,div_mul_cancel₀ _ nz]

private theorem atZero (w : Bits b → F) (i : Fin b) (x : Input b) :
    reading (clear w i) x = reading w (Function.update x i 0) * (1 - x i) := by
  rw [reading,reading,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have tail : (∏ j ∈ Finset.univ.erase i, if u j then Function.update x i 0 j
      else 1 - Function.update x i 0 j) =
      ∏ j ∈ Finset.univ.erase i, if u j then x j else 1 - x j :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold basis
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if u j then Function.update x i 0 j
        else 1 - Function.update x i 0 j) (Finset.mem_univ i),tail]
  cases h : u i <;> simp [clear,h]; ring

theorem Leading.independent {f g : Bits b → F} {p q : Bits b} (small : b ≤ 10)
    (hf : Leading f p) (hg : Leading g q) (i : Fin b) (hp : p i = false) (hq : q i = true) :
    ∃ x, reading f (Function.update x i 0) * reading g x ≠
      reading g (Function.update x i 0) * reading f x := by
  let D := poly (clear f i) * poly g - poly (clear g i) * poly f
  have nz := mul_ne_zero (sub_ne_zero.mpr (separates hf hg i hp hq))
    (show (1 + X : F[X]) ≠ 0 by intro h; simpa using congrArg (Polynomial.eval (0 : F)) h)
  have deg (v : Bits b → F) : (poly v).natDegree ≤ 1024 :=
    bound fun u _ => (index b u).isLt.le.trans (Nat.pow_le_pow_right (by decide) small)
  have size : (D * (1+X)).natDegree < Cardinal.mk F := by
    rw [Cardinal.mk_fintype,card_gf128]
    have lim : D.natDegree ≤ 2048 := (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (deg _) (deg _)))
      (natDegree_mul_le.trans (Nat.add_le_add (deg _) (deg _))))
    have l : (1 + X : F[X]).natDegree ≤ 1 := (natDegree_add_le ..).trans (by simp)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (natDegree_mul_le.trans (Nat.add_le_add lim l)))
      (Nat.cast_lt.mpr (by decide))
  by_contra! h
  apply nz
  apply eq_zero_of_forall_eval_zero_of_natDegree_lt_card _ _ size
  intro t
  rw [eval_mul,eval_add,eval_one,eval_X]
  by_cases ht : 1 + t = 0
  · rw [ht,mul_zero]
  apply mul_eq_zero_of_left
  rw [eval_sub,eval_mul,eval_mul,onCurve _ t ht,onCurve _ t ht,onCurve _ t ht,onCurve _ t ht,
    atZero,atZero]
  linear_combination (1 - curve t i) * (∏ j : Fin b, (1 + t^(2^j.val)))^2 * h (curve t)

end Ironwood.Privacy.RS.Crossing
