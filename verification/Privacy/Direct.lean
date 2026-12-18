import Privacy.Local

/-! The direct coordinates of a fold are its new openings, the inherited
readings at a stage boundary and the high coefficients of reserved lanes. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Block
open Fold Offline
open scoped Classical
variable {n : ℕ} {i : Fin 13} (b : Block n i)

abbrev Reserved (i : Fin 13) := { l : Lanes i // (recovery i).lanes ≤ l.val }
abbrev Index (_ : Block n i) :=
  (Lanes i × Fin (stage i).queries) ⊕ Fin (inherited i) ⊕ (Reserved i × Fin (extra i))

def read (v : Fin (recovery i).prefixSize → F) : b.Index → F :=
  let x := grid i v
  let c := b.positions.sites
  Sum.elim (fun a => openings c x a.1 a.2)
    (Sum.elim (b.positions.old x) (fun a => (readings c (extra i) (x a.1.val)).2 a.2))

theorem onto : Function.Surjective b.read := by
  intro y
  let tail := fun l : Lanes i => fun j : Fin (extra i) =>
    if h : (recovery i).lanes ≤ l.val then y (.inr (.inr (⟨l,h⟩,j))) else 0
  obtain ⟨x,ho,hi,ht⟩ := direct b.positions.sites b.positions.old (profile i).property
    b.positions.pass (fun l j => y (.inl (l,j))) tail (fun q => y (.inr (.inl q)))
  let v := fun a => x ((addressOf i).symm a).2 ((addressOf i).symm a).1
  have eq : grid i v = x := by funext l t; simp [grid,v]
  refine ⟨v,?_⟩
  funext a
  rcases a with ⟨l,j⟩ | q | ⟨l,j⟩
  · simp [read,eq,ho]
  · simp [read,eq,hi]
  · simp [read,eq,ht l.val l.property,tail,l.property]

theorem fixed (j) : b.read (direction i b.corrections j) = 0 := by
  obtain ⟨ho,hi,ht⟩ := b.preserves j
  funext a
  rcases a with ⟨l,t⟩ | q | ⟨l,t⟩
  · simp [read,ho]
  · simp [read,hi]
  · have zero : padded (s := stage i) (0 : Fin (Height i) → F) = 0 := by
      funext k
      simp [padded]
    simp [read,ht l.val l.property,readings,zero]

end Ironwood.Privacy.RS.Query.Block
