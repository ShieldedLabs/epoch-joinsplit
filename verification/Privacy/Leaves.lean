import Drift.Core.MerkleHiding
import library.Binary

/-! The commitment interface uses one leaf oracle shared by all three
stages, with the stage and position in the key. Values are whole tuples.
Internal nodes share one binary oracle. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Core Drift.Core.Merkle DriftLab.Binary Finset
open scoped Classical

-- Match the generic oracle's choice of decidable equality in leafKeys.
attribute [-instance] Drift.Core.Merkle.instDecidableEqBinaryIdx in
section

abbrev Digest := Fin (2^256)
abbrev Leaf (F : Type) := ℕ × (Σ d, BitPath d) × (Σ b, Cube b F)
abbrev Oracle (F : Type) := binaryOracles Digest (Leaf F)
abbrev hash (F : Type) := binaryHash Digest (Leaf F)
abbrev spec (F : Type) := binaryTreeSpec Digest (Leaf F)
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

def keys (r : Ω) := leafKeys (spec F) (t.real r)
def secret (r : Ω) := unopenedLeafKeys (spec F) t.opened (t.real r)

def tagged : Oracles.Key (Oracle F) → Prop
  | ⟨.leaf,v⟩ => v.1 = a
  | ⟨.node,_⟩ => False

theorem label {r : Ω} {k : Oracles.Key (Oracle F)} (h : k ∈ t.keys r) :
    tagged (a := a) k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact t.stage r i

theorem secret_label {r : Ω} {k : Oracles.Key (Oracle F)} (h : k ∈ t.secret r) :
    tagged (a := a) k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact t.stage r i

theorem disjoint {e : ℕ} (u : Tree F Ω b e) (ne : a ≠ b) (r : Ω) :
    Disjoint (t.keys r) (u.keys r) := by
  refine disjoint_left.mpr fun k h g => ?_
  have left := t.label h
  have right := u.label g
  rcases k with ⟨(_|_),_⟩
  · exact ne (left.symm.trans right)
  · exact left

def Rare [Fintype F] (draw : Draw Ω) :=
  ∀ k : Oracles.Key (Oracle F), draw.prob (fun r => k ∈ t.secret r) ≤ 1 / Fintype.card F

end Tree

end
end Ironwood.Privacy.Trees
