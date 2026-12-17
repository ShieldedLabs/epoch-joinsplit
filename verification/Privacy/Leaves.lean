import Drift.Core.LeafTree
import library.Binary

/-! The commitment interface uses one leaf oracle shared by all three
stages, with the stage and position in the key. Values are whole tuples.
Internal nodes use a public function. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Core Drift.Core.Merkle DriftLab.Binary Finset
open scoped Classical

abbrev Digest := Fin (2^256)
abbrev Leaf (F : Type) := ℕ × (Σ d, BitPath d) × (Σ b, Cube b F)
abbrev Parent := Digest → Digest → Digest
inductive Index where | leaf
abbrev Oracle (F : Type) : Oracles where
  Idx := Index
  In _ := Leaf F
  Out _ := Digest
  dist _ _ := Draw.uniform Digest

abbrev Opening (d : ℕ) := Digest × (BitPath d → Option (MerkleProof Digest d))

structure Tree (F Ω : Type) (tag d : ℕ) where
  opened : BitPath d → Prop
  real : Ω → BitPath d → Leaf F
  publicLeaf : BitPath d → Leaf F
  stage : ∀ r i, (real r i).1 = tag
  distinct : ∀ r, Function.Injective (real r)
  agrees : ∀ r i, opened i → real r i = publicLeaf i

variable {F Ω : Type} {d a b : ℕ}
namespace Tree
variable (t : Tree F Ω a d)

def secret (r : Ω) : Finset (Oracles.Key (Oracle F)) :=
  hiddenKeys t.opened fun i => ⟨.leaf,t.real r i⟩

theorem member {r : Ω} {k : Oracles.Key (Oracle F)} (h : k ∈ t.secret r) :
    ∃ i, ¬t.opened i ∧ t.real r i = k.2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,(mem_filter.mp hi).2,rfl⟩

theorem label {r : Ω} {k : Oracles.Key (Oracle F)} (h : k ∈ t.secret r) :
    k.2.1 = a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact t.stage r i

theorem disjoint {e : ℕ} (u : Tree F Ω b e) (ne : a ≠ b) (r : Ω) :
    Disjoint (t.secret r) (u.secret r) :=
  disjoint_left.mpr fun _ h g => ne ((t.label h).symm.trans (u.label g))

def Rare [Fintype F] (draw : Draw Ω) :=
  ∀ k : Oracles.Key (Oracle F), draw.prob (fun r => k ∈ t.secret r) ≤ 1 / Fintype.card F

variable (parent : Parent)

def commit (r : Ω) : PAlgo (Oracle F) (Opening d) := do
  let res ← tree (fun x y => pure (parent x y)) d (fun i => PAlgo.call (O := Oracle F) Index.leaf (t.real r i))
  pure (res.1, restrictOpenings t.opened res.2)

def simulate : PAlgo (Oracle F) (Opening d) :=
  simulateTree (fun x y => pure (parent x y)) (Draw.uniform Digest) t.opened
    (fun i => PAlgo.call (O := Oracle F) Index.leaf (t.publicLeaf i))

set_option maxRecDepth 4096 in
theorem hides (r : Ω) {B : Finset (Oracles.Key (Oracle F))}
    (scope : ∀ k, k.2.1 = a → (k ∈ B ↔ k ∈ t.secret r)) :
    HidesP B (t.secret r) (t.commit parent r) (t.simulate parent) := by
  refine hides_openings (B := B) (fun x y => pure (parent x y)) (fun x y => Hides.pure _)
    Index.leaf id (Draw.uniform Digest) (fun _ _ => rfl) t.opened (t.real r) t.publicLeaf
    (t.distinct r) (t.agrees r) ?_
  intro p
  rw [scope _ (t.stage r p)]
  constructor
  · intro h
    obtain ⟨q,hq,e⟩ := mem_image.mp h
    cases t.distinct r (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    exact (mem_filter.mp hq).2
  · exact fun hp => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ p,hp⟩)

end Tree
end Ironwood.Privacy.Trees
