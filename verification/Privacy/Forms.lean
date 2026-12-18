import Privacy.Isolation

/-! The two kinds of functional left after solving the direct constraints.
Each gets its own input coordinates. -/
noncomputable section
namespace Ironwood.Privacy.RS
open Offline DriftLab.Binary
open scoped Classical

variable {n b d : ℕ}

theorem Offline.Degree.sub {f g : (Fin n → F) → F} (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun x => f x - g x) := by
  obtain ⟨p,hp,a⟩ := hf
  obtain ⟨q,hq,c⟩ := hg
  exact ⟨p-q,(MvPolynomial.totalDegree_sub ..).trans (max_le hp hq),by simp [a,c]⟩

theorem Offline.Degree.weaken {f : (Fin n → F) → F} (hf : Degree d f) (h : d ≤ b) :
    Degree b f := by
  obtain ⟨p,hp,a⟩ := hf
  exact ⟨p,hp.trans h,a⟩

namespace Crossing

/-- One independently sampled functional on d free directions. A Boolean
specialization can select any direction. Moving just one scalar can give
two independent functionals. -/
structure Form (d : ℕ) where
  width : ℕ
  read : Input width → Fin d → F
  degree : ∀ {k} (p : Input k → Input width), (∀ i, Degree 1 (fun x => p x i)) →
    ∀ j, Degree 10 (fun x => read (p x) j)
  affine : ∀ x i a j, read (Function.update x i a) j =
    (1-a) * read (Function.update x i 0) j + a * read (Function.update x i 1) j
  select : ∀ j, ∃ x, ∀ k, read x k = if j = k then 1 else 0
  separate : ∀ i, ∃ x u v, read (Function.update x i 0) u * read x v ≠
    read (Function.update x i 0) v * read x u

/-- The two sumcheck functionals are free vectors after the pivot change. -/
def linear (h : 2 ≤ d) : Form d where
  width := d
  read x := x
  degree _ deg j := (deg j).weaken (by decide)
  affine x i a j := by
    by_cases e : j = i <;> simp [e]; ring
  select j := ⟨fun k => if j = k then 1 else 0, fun _ => rfl⟩
  separate i := by
    let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr h
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨fun _ => 1,j,i,by simp [hj]⟩

private theorem basis_affine (x : Input b) (i : Fin b) (a : F) (u : Bits b) :
    basis (Function.update x i a) u =
    (1-a) * basis (Function.update x i 0) u + a * basis (Function.update x i 1) u := by
  let t := ∏ j ∈ Finset.univ.erase i, if u j then x j else 1-x j
  have peel (z : F) : basis (Function.update x i z) u = (if u i then z else 1-z) * t := by
    unfold basis
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [peel,peel,peel]
  cases u i <;> simp

private theorem reads_bit (w : Bits b → F) (j : Bits b) :
    reading w (fun i => if j i then 1 else 0) = w j := by
  rw [reading,Finset.sum_eq_single j]
  · have all (i : Fin b) : (if j i then (if j i then 1 else 0 : F)
        else 1 - (if j i then 1 else 0)) = 1 := by cases j i <;> simp
    simp [basis,all]
  · intro u _ ne
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hu : u i <;> cases hj : j i <;> simp_all
  · simp

/-- Each column has a unique leading pivot, and no compensator touches
a different pivot. Lower coefficients are otherwise unrestricted. -/
structure Directions (p : Fin d → Bits b) where
  coeff : Fin d → Bits b → F
  high : ∀ j, Leading (coeff j) (p j)
  clean : ∀ j k, coeff k (p j) = if j = k then 1 else 0

def ood {p : Fin d → Bits b} (w : Directions p) (small : b ≤ 10)
    (both : ∀ i, ∃ u v, p u i = false ∧ p v i = true) : Form d where
  width := b
  read x j := reading (w.coeff j) x
  degree := by
    intro k z deg j
    apply Degree.sum
    intro u
    have prod := Degree.prod Finset.univ
      (fun x i => if u i then z x i else 1 - z x i) (fun _ => 1) (by
        intro i
        cases u i
        · exact (Degree.constant 1).sub (deg i)
        · exact deg i)
    exact ((Degree.constant (d := 0) (w.coeff j u)).mul prod).weaken (by simpa using small)
  affine := by
    intro x i a j
    simp only [reading,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [basis_affine]
    ring
  select j := ⟨fun i => if p j i then 1 else 0,fun k => (reads_bit _ _).trans (w.clean j k)⟩
  separate i := by
    obtain ⟨u,v,hu,hv⟩ := both i
    obtain ⟨x,h⟩ := Leading.independent small (w.high u) (w.high v) i hu hv
    exact ⟨x,u,v,h⟩

end Crossing
end Ironwood.Privacy.RS
