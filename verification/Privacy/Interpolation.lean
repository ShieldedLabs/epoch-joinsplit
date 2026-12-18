import Privacy.MaskSupport

/-! Each reserved lane has exactly enough slots for its openings and
the high monomial coefficients. Equal outputs force the difference to
have too many roots. Counting gives existence as well as uniqueness. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Concrete Drift.Coding Polynomial
open scoped Classical
structure Sites (s : Ironwood.Outer.Schedule) where
  code : Ironwood.Outer.RS.Code s F
  sample : Fin s.queries ↪ s.Position

variable {s : Ironwood.Outer.Schedule} (c : Sites s) {k : ℕ}

def padded (x : Fin k → F) : s.Column F :=
  fun j => if h : (index _ j).val < k then x ⟨_,h⟩ else 0

def readings (k : ℕ) (x : Fin (s.queries+k) → F) :=
  let a := padded (s := s) x
  (fun j => c.code.encode a (c.sample j),
   fun i : Fin k => (c.code.basis a).val.coeff (s.queries+i.val))

theorem interpolate (order : Ordered c.code) (pos : 0 < s.queries)
    (fits : s.queries + k ≤ 2^s.shape.m) : Function.Bijective (readings c k) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [pow_add]⟩
  intro x y h
  obtain ⟨opens,high⟩ := Prod.mk.inj h
  let a := padded (s := s) x
  let b := padded (s := s) y
  let p := (c.code.basis (a - b)).val
  have deg : p.natDegree ≤ s.queries+k-1 := by
    apply order
    intro j large
    have out : ¬ (index _ j).val < s.queries+k := by omega
    simp [a,b,padded,out]
  have low : p.natDegree < s.queries := by
    by_contra! ge
    have nz : p ≠ 0 := by
      intro zero
      rw [zero,natDegree_zero] at ge
      omega
    apply leadingCoeff_ne_zero.mpr nz
    let i : Fin k := ⟨p.natDegree-s.queries,by omega⟩
    rw [leadingCoeff,show p.natDegree = s.queries+i.val by dsimp [i]; omega]
    change ((c.code.basis (a-b)).val).coeff _ = 0
    rw [map_sub,Submodule.coe_sub,coeff_sub,sub_eq_zero]
    exact congrFun high i
  have zero : p = 0 := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (c.code.points.injective.comp c.sample.injective)
    · intro j
      rw [Polynomial.eval_zero]
      change c.code.encode (a-b) (c.sample j) = 0
      rw [map_sub,Pi.sub_apply,sub_eq_zero]
      exact congrFun opens j
    · simpa using low
  have eq : a = b := sub_eq_zero.mp (c.code.basis.injective
    (by rw [map_zero]; exact Subtype.ext zero))
  funext i
  let j := (index _).symm (Fin.castLE fits i)
  have hj : (index _ j).val = i.val := by simp [j]
  simpa [a,b,padded,hj,i.isLt] using congrFun eq j

theorem padded_add (x y : Fin k → F) :
    padded (s := s) (x+y) = padded (s := s) x + padded (s := s) y := by
  funext j
  simp only [padded,Pi.add_apply]
  split <;> simp

/-- A lane without reserved coefficients uses only its first t entries. -/
theorem low_openings (order : Ordered c.code) (pos : 0 < s.queries)
    (lo : s.queries ≤ k) (fits : k ≤ 2^s.shape.m) (y : Fin s.queries → F) :
    ∃ x : Fin k → F, (∀ j, c.code.encode (padded x) (c.sample j) = y j) ∧
      ∀ j : Fin k, s.queries ≤ j.val → x j = 0 := by
  obtain ⟨z,hz⟩ := (interpolate c (k := 0) order pos (lo.trans fits)).surjective (y,0)
  let x := fun i : Fin k => if h : i.val < s.queries then z ⟨_,h⟩ else 0
  have eq : padded (s := s) x = padded (s := s) z := by
    funext j
    simp only [padded,x,Nat.add_zero]
    split_ifs <;> first | rfl | omega
  refine ⟨x,fun j => ?_,fun j hj => by simp [x,not_lt.mpr hj]⟩
  rw [eq]
  exact congrFun (congrArg Prod.fst hz) j

end Ironwood.Privacy.RS.Offline
