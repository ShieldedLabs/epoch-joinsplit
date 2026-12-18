import Privacy.PositionRank

/-! The polynomial of a pivot is monic of degree q+k, where q is
the new sample size. Changing to the degree-ordered code basis preserves
its last nonzero coordinate. This orders the actual correction columns
used by the public rank check. -/
noncomputable section
namespace Review.Fields.Tests
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete
open Query.Fold Polynomial Ironwood.Coding
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

variable {i : Fin 13} (c : Sites (stage i)) (order : Ordered c.code) (a : Pivot i)

private theorem top :
    high c a a.2 = 1 ∧ ∀ k : Fin (spare i), a.2.val < k.val → high c a k = 0 := by
  let f := fun j => c.code.points (c.sample j)
  let G := ∏ j, (X - C (f j))
  have m : G.Monic := monic_prod_X_sub_C f _
  have deg : (G * X ^ a.2.val).natDegree = (stage i).queries + a.2.val := by
    rw [natDegree_mul_X_pow _ m.ne_zero]
    simp only [G,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  constructor
  · have h := (m.mul (monic_X_pow a.2.val)).coeff_natDegree
    rw [deg] at h
    exact h
  intro k later
  exact coeff_eq_zero_of_natDegree_lt (deg.trans_lt (Nat.add_lt_add_left later _))

def level (a : Pivot i) : Fin (Height i) :=
  ⟨(stage i).queries + a.2.val,lt_of_lt_of_le (Nat.add_lt_add_left a.2.isLt _) (fits i)⟩

def peak (a : Pivot i) := addressOf i (level a,a.1.val)

include order in
private theorem truncate :
    let v := (interpolation c order).symm (0,high c a)
    ∀ j, (stage i).queries + a.2.val < j.val → v j = 0 := by
  intro v
  let k := a.2.val + 1
  have le : k ≤ spare i := a.2.isLt
  have fit := (fits i).trans (dimensions i).2.2.1
  have sub := Nat.add_le_add_left le (stage i).queries
  obtain ⟨w,hw⟩ := (interpolate c order (dimensions i).1 (sub.trans fit)).surjective
    (0,fun j => high c a (Fin.castLE le j))
  let full : Fin ((stage i).queries + spare i) → F :=
    fun j => if h : j.val < (stage i).queries + k then w ⟨_,h⟩ else 0
  have pad : padded (s := stage i) full = padded w := by
    funext j
    simp only [padded,full]
    split_ifs <;> first | rfl | omega
  have bound : (c.code.basis (padded w)).val.natDegree ≤ (stage i).queries + a.2.val := by
    apply order
    intro j large
    exact dite_eq_right (by unfold k; omega)
  have eq : full = v := by
    apply (interpolation c order).injective
    rw [show interpolation c order v = _ from (interpolation c order).apply_symm_apply _]
    apply Prod.ext
    · change (fun j => c.code.encode (padded full) (c.sample j)) = _
      rw [pad]
      exact congrArg Prod.fst hw
    funext j
    change (c.code.basis (padded full)).val.coeff ((stage i).queries + j.val) = high c a j
    rw [pad]
    by_cases small : j.val < k
    · exact congrFun (congrArg Prod.snd hw) ⟨_,small⟩
    rw [(top c a).2 j (by unfold k at small; omega)]
    exact coeff_eq_zero_of_natDegree_lt (by unfold k at small; omega)
  rw [← eq]
  intro j large
  exact dite_eq_right (by unfold k; omega)

theorem column_peak :
    column c order a a.1.val (level a) ≠ 0 := by
  let v := (interpolation c order).symm (0,high c a)
  have lt := Nat.add_lt_add_left a.2.isLt (stage i).queries
  have coeff : (c.code.basis (padded v)).val.coeff (level a).val = 1 := by
    have h := (interpolation c order).apply_symm_apply (0,high c a)
    exact (congrFun (congrArg Prod.snd h) a.2).trans (top c a).1
  intro zero
  have atTop : v ⟨_,lt⟩ = 0 := by
    simpa only [column,ite_true,level,dite_eq_left lt] using zero
  have deg : (c.code.basis (padded v)).val.natDegree ≤ (level a).val - 1 := by
    apply order
    intro j ge
    unfold padded
    split
    · rename_i h
      by_cases eq : (index _ j).val = (level a).val
      · exact (congrArg v (Fin.ext eq)).trans atTop
      exact truncate c order a ⟨_,h⟩ (show (level a).val < (index _ j).val by omega)
    rfl
  have pos : 0 < (level a).val := Nat.add_pos_left (dimensions i).1 _
  exact one_ne_zero (coeff.symm.trans (coeff_eq_zero_of_natDegree_lt (by omega)))

theorem column_before (j : Fin (Height i)) (l : Lanes i)
    (later : (peak a).val < (addressOf i (j,l)).val) :
    column c order a l j = 0 := by
  by_cases eq : l = a.1.val
  · subst l
    change a.1.val.val + (recovery i).width * (level a).val <
      a.1.val.val + (recovery i).width * j.val at later
    have lt : (level a).val < j.val := by
      by_contra! ge
      exact (not_lt.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ ge) _)) later
    simp only [column,ite_true]
    split
    · exact truncate c order a _ lt
    rfl
  simp [column,eq]

end Review.Fields.Tests
