import Privacy.Forms

/-! Assemble independently addressed forms. Choose two distinguishing
columns for the varied form, then assign every other form its own column. -/
noncomputable section
namespace Ironwood.Privacy.RS.Crossing
open Offline Matrix
open scoped Classical

variable {n r d : ℕ}

private theorem columns (room : r+1 ≤ d) (j : Fin r) {u v : Fin d} (ne : u ≠ v) :
    ∃ c : Fin (r+1) ↪ Fin d, c 0 = u ∧ c j.succ = v := by
  let a := (Fin.castLEEmb room).trans (Equiv.swap (Fin.castLE room 0) u).toEmbedding
  have h : a 0 = u := Equiv.swap_apply_left (Fin.castLE room 0) u
  have h' : u ≠ a j.succ := h ▸ a.injective.ne (Fin.succ_ne_zero j).symm
  refine ⟨a.trans (Equiv.swap (a j.succ) v).toEmbedding,?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap _ v (a 0) = u
  rw [h,Equiv.swap_apply_of_ne_of_ne h' ne]

namespace Form
variable (f : Fin r → Form d)

/-- Each scalar belongs to exactly one form. -/
abbrev Slot := Σ j, Fin (f j).width
variable (e : Slot f ≃ Fin n)

def point (x : Input n) (j : Fin r) : Input (f j).width := fun i => x (e ⟨j,i⟩)

def system : Family n r d := fun x => Matrix.of fun j => (f j).read (point f e x j)

def slope (s : Slot f) (x : Input n) : Fin d → F :=
  let a := point f e x s.1
  (f s.1).read (Function.update a s.2 1) - (f s.1).read (Function.update a s.2 0)

private theorem coordinates (j : Fin r) (i : Fin (f j).width) :
    Degree 1 (fun x => point f e x j i) :=
  ⟨MvPolynomial.X (e ⟨j,i⟩),by simp,by simp [point]⟩

private theorem derivative (s : Slot f) (k : Fin d) : Degree 10 (fun x => slope f e s x k) := by
  have low (a : F) : Degree 10 (fun x =>
      (f s.1).read (Function.update (point f e x s.1) s.2 a) k) := by
    apply (f s.1).degree
    intro i
    by_cases h : i = s.2
    · subst i; simp only [Function.update_self]; exact Degree.constant _
    · simp only [Function.update_of_ne h]; exact coordinates _ _ _ _
  exact (low 1).sub (low 0)

private theorem updated (s : Slot f) (x : Input n) (a : F) :
    point f e (x + shift (e s) a) s.1 =
      Function.update (point f e x s.1) s.2 (point f e x s.1 s.2 + a) := by
  rcases s with ⟨j,i⟩
  funext k
  by_cases h : k = i <;> simp [point,shift,h]

private theorem line (s : Slot f) (x : Input n) (a : F) :
    system f e (x + shift (e s) a) =
      (system f e x).updateRow s.1 (system f e x s.1 + a • slope f e s x) := by
  ext j k
  by_cases h : j = s.1
  · subst j
    rw [updateRow_self]
    let p := point f e x s.1
    have base := (f s.1).affine p s.2 (p s.2) k
    rw [Function.update_eq_self] at base
    simp only [system,of_apply,updated,slope,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rw [(f s.1).affine]
    change _ = (f s.1).read p k + _
    rw [base]
    unfold p
    ring
  · have same : point f e (x + shift (e s) a) j = point f e x j := by
      funext i
      have ne : (⟨j,i⟩ : Slot f) ≠ s := fun eq => h (congrArg Sigma.fst eq)
      simp [point,shift,ne]
    rw [updateRow_ne h]
    simp only [system,of_apply,same]

private theorem isolate (room : r+1 ≤ d) (s : Slot f) :
    ∃ cols x, Isolated ((extended (system f e) (slope f e s) x).submatrix id cols) s.1.succ := by
  obtain ⟨p,u,v,ind⟩ := (f s.1).separate s.2
  have ne : u ≠ v := by intro h; subst u; exact ind rfl
  obtain ⟨c,hu,hv⟩ := columns room s.1 ne
  choose y hy using fun j => (f j).select (c j.succ)
  let z : ∀ j, Input (f j).width := Function.update y s.1 p
  let x : Input n := fun i => z (e.symm i).1 (e.symm i).2
  have atPoint (j) : point f e x j = z j := by
    funext i
    change (fun s : Slot f => z s.1 s.2) (e.symm (e ⟨j,i⟩)) = _
    rw [e.symm_apply_apply]
  refine ⟨c,x,?_,?_⟩
  · intro k hk diff l
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    have other := fun h : j = s.1 => diff (congrArg Fin.succ h)
    change (f j).read (point f e x j) (c l) = _
    rw [atPoint,show z j = y j from Function.update_of_ne other _ _,hy]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · change slope f e s x (c 0) * system f e x s.1 (c s.1.succ) ≠
        slope f e s x (c s.1.succ) * system f e x s.1 (c 0)
    simp only [hu,hv,system,of_apply,slope,Pi.sub_apply,atPoint,z,Function.update_self]
    intro same
    apply ind
    have base (k) := (f s.1).affine p s.2 (p s.2) k
    simp only [Function.update_eq_self] at base
    rw [base u,base v] at same ⊢
    linear_combination -(p s.2) * same

def pencils (rows : r ≤ 38) (room : r+1 ≤ d) (pos : 0 < n) :
    Pencils (system f e) where
  rows := rows
  degree j k := (f j).degree _ (coordinates f e j) k
  varies i := (e.symm i).1
  slope i := slope f e (e.symm i)
  fixed i x a := by
    obtain ⟨s,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    simp only [slope,updated,Function.update_idem]
  affine i x a := by
    obtain ⟨s,rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    exact line f e s x a
  derivative i := derivative f e (e.symm i)
  nonempty := pos
  isolate i := isolate f e room (e.symm i)

end Form
end Ironwood.Privacy.RS.Crossing
