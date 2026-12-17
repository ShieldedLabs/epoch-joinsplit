import Privacy.Crossing

/-!
# One functional changes along each coordinate

A local system has at most 38 equations. Each random scalar varies one
equation affinely. Adjoin its slope as the first equation. This is the
same rank test as using the two endpoints, up to a change of basis.
The enlarged determinant ignores the chosen scalar by a row operation.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Crossing
open Offline Matrix
open scoped Classical

variable {n r d : ℕ}
abbrev Family (n r d : ℕ) := Input n → Matrix (Fin r) (Fin d) F

def minor (A : Family n r d) (cols : Fin r → Fin d) (x : Input n) :=
  ((A x).submatrix id cols).det

def deficient (A : Family n r d) (x : Input n) := ∀ cols, minor A cols x = 0

def extended (A : Family n r d) (v : Input n → Fin d → F) : Family n (r+1) d :=
  fun x => Matrix.of (Fin.cons (α := fun _ => Fin d → F) (v x) (fun j => A x j))

/-- Specialize the other forms at Boolean points or coordinate vectors.
Only the two entries on the remaining columns of each distinguished
form matter. The first form is the slope. -/
def Isolated (M : Matrix (Fin (r+1)) (Fin (r+1)) F) (j : Fin (r+1)) : Prop :=
  (∀ k, k ≠ 0 → k ≠ j → ∀ l, M k l = if k = l then 1 else 0) ∧
  M 0 0 * M j j ≠ M 0 j * M j 0

theorem Isolated.nonzero {M : Matrix (Fin (r+1)) (Fin (r+1)) F} {j}
    (h : Isolated M j) (hj : j ≠ 0) : M.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro a b same
  let v := a - b
  have zero : M *ᵥ v = 0 := by rw [show v = a - b from rfl,mulVec_sub,same,sub_self]
  have rest (k) (hk : k ≠ 0) (ne : k ≠ j) : v k = 0 := by
    simpa [mulVec,dotProduct,h.1 k hk ne] using congrFun zero k
  have split : v = Pi.single 0 (v 0) + Pi.single j (v j) := by
    funext k
    by_cases hk : k = 0
    · simp [hk,hj.symm]
    by_cases ne : k = j
    · simp [ne,hj]
    simp [rest k hk ne,hk,ne]
  have eq (k) : M k 0 * v 0 + M k j * v j = 0 := by
    rw [split,mulVec_add,mulVec_single,mulVec_single] at zero
    simpa [mul_comm] using congrFun zero k
  have nz := sub_ne_zero.mpr h.2
  have x : v 0 = 0 := by
    apply (mul_eq_zero.mp (show (M 0 0 * M j j - M 0 j * M j 0) * v 0 = 0 by
      linear_combination M j j * eq 0 - M 0 j * eq j)).resolve_left nz
  have y : v j = 0 := by
    apply (mul_eq_zero.mp (show (M 0 0 * M j j - M 0 j * M j 0) * v j = 0 by
      linear_combination M 0 0 * eq j - M j 0 * eq 0)).resolve_left nz
  apply sub_eq_zero.mp
  change v = 0
  rw [split,x,y]
  simp

/-- These are entrywise identities and nonzero specializations. No
probability inequality or distributional independence is assumed here. -/
structure Pencils (A : Family n r d) where
  rows : r ≤ 38
  degree : ∀ j k, Degree 10 (fun x => A x j k)
  varies : Fin n → Fin r
  slope : Fin n → Input n → Fin d → F
  fixed : ∀ i x a, slope i (x + shift i a) = slope i x
  affine : ∀ i x a, A (x + shift i a) = (A x).updateRow (varies i)
    (A x (varies i) + a • slope i x)
  derivative : ∀ i j, Degree 10 (fun x => slope i x j)
  nonempty : 0 < n
  isolate : ∀ i, ∃ cols x, Isolated ((extended A (slope i) x).submatrix id cols) (varies i).succ

private theorem minorDegree {A : Family n r d} (rows : r ≤ 39)
    (h : ∀ j k, Degree 10 fun x => A x j k) (cols : Fin r → Fin d) :
    Degree 512 (minor A cols) := by
  obtain ⟨p,b,e⟩ := Degree.det (fun x => (A x).submatrix id cols)
    (fun _ => 10) (fun j k => h j (cols k))
  refine ⟨p,b.trans ?_,e⟩
  simp
  omega

namespace Pencils
variable {A : Family n r d} (p : Pencils A)
include p

theorem doubled (i : Fin n) : ∃ cols x, minor (extended A (p.slope i)) cols x ≠ 0 := by
  obtain ⟨cols,x,h⟩ := p.isolate i
  exact ⟨cols,x,h.nonzero (Fin.succ_ne_zero _)⟩

private theorem singular (i : Fin n) (x : Input n) (h : deficient A x)
    (cols : Fin (r+1) → Fin d) : minor (extended A (p.slope i)) cols x = 0 := by
  rw [minor,det_succ_row_zero]
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero.mpr
  right
  have sub :
      ((extended A (p.slope i) x).submatrix id cols).submatrix Fin.succ j.succAbove =
        (A x).submatrix id (cols ∘ j.succAbove) := by
    ext a b
    simp [extended]
  exact (congrArg Matrix.det sub).trans (h _)

theorem ordinary : ∃ cols x, minor A cols x ≠ 0 := by
  obtain ⟨cols,x,h⟩ := p.doubled ⟨0,p.nonempty⟩
  by_contra! all
  exact h (p.singular _ x (fun c => all c x) cols)

private theorem uniqueRoot (i : Fin n) (x : Input n) (a b : F)
    (ha : edge (deficient A) i (x + shift i a))
    (hb : edge (deficient A) i (x + shift i b)) : a = b := by
  obtain ⟨za,t,good⟩ := ha
  unfold deficient at good
  push Not at good
  obtain ⟨cols,h⟩ := good
  let M := (A x).submatrix id cols
  let v := fun j => p.slope i x (cols j)
  let D := (M.updateRow (p.varies i) v).det
  have line (u : F) : minor A cols (x + shift i u) = M.det + u * D := by
    have eq : (A (x + shift i u)).submatrix id cols =
        M.updateRow (p.varies i) (M (p.varies i) + u • v) := by
      rw [p.affine]
      ext j k
      by_cases e : j = p.varies i <;> simp [M,v,e]
    rw [minor,eq,det_updateRow_add,det_updateRow_smul,updateRow_eq_self]
  have ea := za cols
  have eb := hb.1 cols
  rw [line] at ea eb
  have eq : x + shift i a + shift i t = x + shift i (a+t) := by
    rw [add_assoc]
    congr 1
    funext j
    by_cases e : j = i <;> simp [shift,e]
  rw [eq,line] at h
  have nz : D ≠ 0 := fun zero => h (by simpa [zero] using ea)
  exact mul_right_cancel₀ nz (add_left_cancel (ea.trans eb.symm))

private theorem invariant (i : Fin n) (cols : Fin (r+1) → Fin d) (x : Input n) (a : F) :
    minor (extended A (p.slope i)) cols (x + shift i a) =
    minor (extended A (p.slope i)) cols x := by
  let M := (extended A (p.slope i) x).submatrix id cols
  let j := (p.varies i).succ
  have e : (extended A (p.slope i) (x + shift i a)).submatrix id cols =
      M.updateRow j (M j + a • M 0) := by
    ext u k
    cases u using Fin.cases with
    | zero => rw [updateRow_ne (Fin.succ_ne_zero _).symm]; simp [M,extended,p.fixed]
    | succ u =>
      by_cases same : u = p.varies i <;> simp [M,j,extended,p.affine,same]
  rw [minor,e,det_updateRow_add_smul_self M (Fin.succ_ne_zero _)]
  rfl

def certificate : Certificate (deficient A) where
  ordinary := ⟨_,minorDegree (by have := p.rows; omega) p.degree p.ordinary.choose,
    p.ordinary.choose_spec⟩
  detects x h := h _
  doubled i := ⟨_,minorDegree (A := extended A (p.slope i)) (by have := p.rows; omega)
    (by
      intro j k
      cases j using Fin.cases with
      | zero => simpa [extended] using p.derivative i k
      | succ a => simpa [extended] using p.degree a k) (p.doubled i).choose,
    (p.doubled i).choose_spec⟩
  singular i x h := p.singular i x h.1 _
  ignores i := p.invariant i _
  unique := p.uniqueRoot

end Pencils
end Ironwood.Privacy.RS.Crossing
