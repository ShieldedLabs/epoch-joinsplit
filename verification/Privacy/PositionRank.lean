import Privacy.Positions

/-! The two public matrices have sizes 56 × 60 and 38 × 39.
Each column changes one unreserved lane by G(X) X^k, where G vanishes
at the new openings. The entries are old readings of these changes. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Offline Concrete Polynomial Matrix
open scoped Classical

variable {i : Fin 13} (c : Sites (stage i)) (order : Ordered c.code)
  (old : Grid i →ₗ[F] (Fin (inherited i) → F))

abbrev spare (i : Fin 13) := (recovery i).low - (stage i).queries
abbrev Pivot (i : Fin 13) := {l : Lanes i // l.val < (recovery i).lanes} × Fin (spare i)

private theorem fits (i : Fin 13) : (stage i).queries + spare i ≤ Height i := by
  rw [Nat.add_sub_of_le (dimensions i).2.1]
  fin_cases i <;> decide +kernel

def interpolation (order : Ordered c.code) :=
  Equiv.ofBijective _ (interpolate c order (dimensions i).1 ((fits i).trans (dimensions i).2.2.1))

def high (a : Pivot i) (k : Fin (spare i)) :=
  let G := ∏ j, (X - C (c.code.points (c.sample j)))
  (G * X ^ a.2.val).coeff ((stage i).queries + k.val)

/-- Interpolate G(X) X^k from zero openings and its high coefficients.
Put the result into one free lane, padding the other entries with zero. -/
def column (order : Ordered c.code) (a : Pivot i) : Grid i :=
  let v := (interpolation c order).symm (0,high c a)
  fun l j => if l = a.1.val then
    if h : j.val < (stage i).queries + spare i then v ⟨_,h⟩ else 0 else 0

theorem column_ok (order : Ordered c.code) (a : Pivot i) :
    Low (column c order a) ∧ openings c (column c order a) = 0 := by
  let v := (interpolation c order).symm (0,high c a)
  let x := column c order a
  have size : (stage i).queries + spare i = (recovery i).low := Nat.add_sub_of_le (dimensions i).2.1
  change Low x ∧ openings c x = 0
  constructor
  · intro l j h
    by_cases eq : l = a.1.val
    · subst l
      have ge := h.resolve_left (not_le.mpr a.1.property)
      simp [x,column,not_lt.mpr (size.le.trans ge)]
    · simp [x,column,eq]
  · funext l q
    by_cases eq : l = a.1.val
    · subst l
      have pad : padded (s := stage i) (x a.1.val) = padded v := by
        funext j
        simp only [padded,x,column,ite_true]
        have := fits i
        split_ifs <;> first | rfl | omega
      change c.code.encode (padded (x a.1.val)) (c.sample q) = 0
      rw [pad]
      exact congrFun (congrArg Prod.fst ((interpolation c order).apply_symm_apply (0,high c a))) q
    · have pad : padded (s := stage i) (x l) = 0 := by funext j; simp [padded,x,column,eq]
      simp [openings,readings,pad]

def positionMatrix (order : Ordered c.code) : Matrix (Fin (inherited i)) (Pivot i) F :=
  Matrix.of fun q a => old (column c order a) q

def FullRank (order : Ordered c.code) : Prop :=
  ∃ cols, ((positionMatrix c old order).submatrix id cols).det ≠ 0

/-- A nonsingular minor supplies the correction for any old readings. -/
theorem FullRank.test (ok : FullRank c old order) : PositionTest c old := by
  obtain ⟨cols,h⟩ := ok
  intro y
  obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)) y
  let d := fun j => column c order (cols j)
  have ok (j) := column_ok c order (cols j)
  refine ⟨∑ j, v j • d j, ?_, ?_, ?_⟩
  · intro l k hk
    simp only [Finset.sum_apply,Pi.smul_apply,show ∀ j, (d j) l k = 0 from
      fun j => (ok j).1 l k hk,smul_zero,Finset.sum_const_zero]
  · funext l q
    let f : Grid i →ₗ[F] F := {
      toFun := fun x => openings c x l q
      map_add' := fun x y => congrFun (congrFun (openings_add c x y) l) q
      map_smul' := by
        intro r x
        have e : padded (s := stage i) (r • x l) = r • padded (x l) := by
          funext j
          simp only [padded,Pi.smul_apply]
          split <;> simp
        simp [openings,readings,e] }
    have z (j) : f (d j) = 0 := congrFun (congrFun (ok j).2 l) q
    change f _ = 0
    simp [map_sum,z]
  · funext q
    simp [map_sum,Finset.sum_apply,mulVec,dotProduct,positionMatrix,d,mul_comm]

end Ironwood.Privacy.RS.Query.Fold
