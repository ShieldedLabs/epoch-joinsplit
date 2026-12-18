import Privacy.Ideal.Hidden

open Drift.Data Drift.Probability
namespace IdealLeaf.Merkle
open Finset
open scoped Classical
noncomputable section
variable {O : Oracles} {D : Type} {d : ℕ} {B : Finset (Oracles.Key O)}

def tree (parent : D → D → PAlgo O D) :
    (n : ℕ) → (BitPath n → PAlgo O D) → PAlgo O (D × (BitPath n → MerkleProof D n))
  | 0, leaf => do
      let h ← leaf .nil
      pure (h, fun | .nil => .nil)
  | n + 1, leaf => do
      let l ← tree parent n (fun p => leaf (.cons false p))
      let r ← tree parent n (fun p => leaf (.cons true p))
      let h ← parent l.1 r.1
      pure (h, fun
        | .cons false p => .cons r.1 (l.2 p)
        | .cons true p => .cons l.1 (r.2 p))

def restrictOpenings (S : BitPath d → Prop)
    (pf : BitPath d → MerkleProof D d) : BitPath d → Option (MerkleProof D d) :=
  fun p => if S p then some (pf p) else none

def hiddenKeys (S : BitPath d → Prop) (key : BitPath d → Oracles.Key O) :=
  (univ.filter (fun p => ¬ S p)).image key

private theorem splitKeys (S : BitPath (d+1) → Prop) (key : BitPath (d+1) → Oracles.Key O) :
    hiddenKeys S key = hiddenKeys (S ∘ BitPath.cons false) (key ∘ BitPath.cons false) ∪
      hiddenKeys (S ∘ BitPath.cons true) (key ∘ BitPath.cons true) := by
  ext k
  simp only [hiddenKeys, mem_union, mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨p,hp,rfl⟩
    cases p with
    | cons b p => cases b <;> [exact Or.inl ⟨p,hp,rfl⟩; exact Or.inr ⟨p,hp,rfl⟩]
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨.cons false p,hp,rfl⟩
    · exact ⟨.cons true p,hp,rfl⟩

/-- An untouched parent step and disjoint child keys suffice at each fork. -/
theorem hides_tree (parent : D → D → PAlgo O D)
    (safe : ∀ a b, HidesP B ∅ (parent a b) (parent a b))
    (S : BitPath d → Prop) (key : BitPath d → Oracles.Key O)
    (inj : Function.Injective key) (sub : hiddenKeys S key ⊆ B)
    (real sim : BitPath d → PAlgo O D)
    (hleaf : ∀ p, HidesP B (if S p then ∅ else {key p}) (real p) (sim p)) :
    HidesP B (hiddenKeys S key) (tree parent d real) (tree parent d sim) := by
  induction d with
  | zero =>
    have hk : hiddenKeys S key = if S .nil then ∅ else {key .nil} := by
      ext k
      simp only [hiddenKeys, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨p,hp,rfl⟩; cases p; simp [hp]
      · split <;> simp_all
        exact fun e => ⟨.nil, by assumption, rfl⟩
    rw [hk, tree, tree]
    exact HidesP.map (hleaf .nil) (fun h => (h, fun | .nil => MerkleProof.nil) : D → D × (BitPath 0 → MerkleProof D 0))
  | succ n ih =>
    rw [splitKeys] at sub ⊢
    rw [union_subset_iff] at sub
    have child (b : Bool) := ih (S ∘ BitPath.cons b) (key ∘ BitPath.cons b)
      (inj.comp (by intro x y e; cases e; rfl))
    have l := child false sub.1 (real ∘ BitPath.cons false) (sim ∘ BitPath.cons false)
      (fun p => hleaf (.cons false p))
    have r := child true sub.2 (real ∘ BitPath.cons true) (sim ∘ BitPath.cons true)
      (fun p => hleaf (.cons true p))
    simp only [tree]
    refine HidesP.bind l (fun a => ?_) sub.2 ?_
    · rw [← union_empty (hiddenKeys _ _)]
      refine HidesP.bind r (fun b => ?_) (empty_subset _) (disjoint_empty_right _)
      apply HidesP.map (safe a.1 b.1)
    · rw [disjoint_left]
      intro k h g
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      obtain ⟨q,_,e⟩ := mem_image.mp g
      cases inj e

end
end IdealLeaf.Merkle
