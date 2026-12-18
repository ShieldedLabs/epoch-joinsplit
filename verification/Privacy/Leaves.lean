import Privacy.Ideal.Tree
import Drift.Binary.Prover

/-! The commitment interface uses one leaf oracle shared by all three
stages, with the stage and position in the key. Values are whole tuples.
Internal nodes use a public function. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Probability Drift.Data IdealLeaf IdealLeaf.Merkle Drift.Binary Finset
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
  ∀ k : Oracles.Key (Oracle F), draw.prob (fun r => k ∈ t.secret r) ≤ 1 / (Fintype.card F : ℝ)^3

variable (parent : Parent)

def commit (r : Ω) : PAlgo (Oracle F) (Opening d) := do
  let res ← tree (fun x y => pure (parent x y)) d (fun i => PAlgo.call (O := Oracle F) Index.leaf (t.real r i))
  pure (res.1, restrictOpenings t.opened res.2)

/-- Hash exactly the opened leaves. Sample all other digests and compute
the authentication paths with the public parent function. -/
def simulate : PAlgo (Oracle F) (Opening d) := do
  let res ← tree (fun x y => pure (parent x y)) d fun i =>
    if t.opened i then PAlgo.call Index.leaf (t.publicLeaf i) else PAlgo.draw (Draw.uniform Digest)
  pure (res.1, restrictOpenings t.opened res.2)

set_option maxRecDepth 4096 in
theorem hides (r : Ω) {B : Finset (Oracles.Key (Oracle F))}
    (scope : ∀ k, k.2.1 = a → (k ∈ B ↔ k ∈ t.secret r)) :
    HidesP B (t.secret r) (t.commit parent r) (t.simulate parent) := by
  let key := fun i => (⟨Index.leaf,t.real r i⟩ : Oracles.Key (Oracle F))
  have inj : Function.Injective key :=
    fun _ _ e => t.distinct r (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  have sub : t.secret r ⊆ B := fun k h => (scope k (t.label h)).mpr h
  unfold commit simulate
  refine HidesP.map (hides_tree (fun x y => pure (parent x y)) (fun _ _ => Hides.pure _)
    t.opened key inj sub _ _ ?_) (fun res => (res.1, restrictOpenings t.opened res.2))
  intro i
  by_cases h : t.opened i
  · have outside : key i ∉ B := by
      rw [scope _ (t.stage r i)]
      intro hit
      obtain ⟨j,hj,e⟩ := mem_image.mp hit
      exact (mem_filter.mp hj).2 (inj e ▸ h)
    simp only [h,ite_true,← t.agrees r i h]
    exact Hides.query outside
  · simp only [h,ite_false]
    have hit : key i ∈ B := sub (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,h⟩))
    exact Hides.secret hit id (Draw.uniform Digest) (fun _ => rfl)

end Tree
end Ironwood.Privacy.Trees
