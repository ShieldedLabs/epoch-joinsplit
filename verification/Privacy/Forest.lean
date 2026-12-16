import Privacy.Leaves

/-! Apply Drift's multi-tree hiding theorem once, on the joint residual
draw. The leaf query itself identifies one stage and one position. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Core Drift.Core.Merkle Finset
open scoped Classical
attribute [-instance] Drift.Core.Merkle.instDecidableEqBinaryIdx in
section
variable {F Ω : Type}

structure Forest (F Ω : Type) where
  first : Tree F Ω 0 20
  second : Tree F Ω 1 18
  third : Tree F Ω 2 17

abbrev View := Opening 20 × Opening 18 × Opening 17
abbrev Observer (F : Type) := View → PAlgo (Oracle F) Bool

namespace Forest
variable (t : Forest F Ω)

def chain (r : Ω) : MerkleChain (hash F) Unit View :=
  .cons (spec F) 20 t.first.opened (t.first.real r) t.first.publicLeaf
    (fun _ a => pure a)
  (.cons (spec F) 18 t.second.opened (t.second.real r) t.second.publicLeaf
    (fun a b => pure (a,b))
  (.cons (spec F) 17 t.third.opened (t.third.real r) t.third.publicLeaf
    (fun ab c => pure (ab.1,ab.2,c)) .nil))

def simulate : SimAlgo (Oracle F) View := do
  let a ← SimAlgo.ofPAlgo (simCommitTree (spec F) (Draw.uniform Digest)
    20 t.first.opened t.first.publicLeaf)
  let b ← SimAlgo.ofPAlgo (simCommitTree (spec F) (Draw.uniform Digest)
    18 t.second.opened t.second.publicLeaf)
  let c ← SimAlgo.ofPAlgo (simCommitTree (spec F) (Draw.uniform Digest)
    17 t.third.opened t.third.publicLeaf)
  pure (a,b,c)

theorem valid (r : Ω) : (t.chain r).Valid (fun _ => False) BinaryIdx.node := by
  have sep : BinaryIdx.leaf ≠ BinaryIdx.node := by intro e; cases e
  have ab := t.first.disjoint t.second (by decide) r
  have ac := t.first.disjoint t.third (by decide) r
  have bc := t.second.disjoint t.third (by decide) r
  simp only [chain,MerkleChain.Valid,MerkleChain.allLeafKeys,union_empty]
  exact ⟨rfl,id,sep,disjoint_union_right.mpr ⟨ab,ac⟩,t.first.agrees r,t.first.distinct r,
    fun _ _ => trivial,rfl,id,sep,bc,t.second.agrees r,t.second.distinct r,
    fun _ _ => trivial,rfl,id,sep,disjoint_empty_right _,t.third.agrees r,t.third.distinct r,
    fun _ _ => trivial,trivial⟩

variable [Fintype F]

structure Safe (draw : Draw Ω) : Prop where
  first : t.first.Rare draw
  second : t.second.Rare draw
  third : t.third.Rare draw

def leafRate (F : Type) [Fintype F] : (Oracle F).Idx → ℝ
  | .leaf => 1 / Fintype.card F
  | BinaryIdx.node => 0

theorem guessing {draw : Draw Ω} (safe : t.Safe draw) (i : (Oracle F).Idx)
    (x : (Oracle F).In i) :
    draw.prob (fun r => (⟨i,x⟩ : Oracles.Key (Oracle F)) ∈ (t.chain r).allUnopenedKeys) ≤
      leafRate F i := by
  let k : Oracles.Key (Oracle F) := ⟨i,x⟩
  have cases' (r : Ω) : k ∈ (t.chain r).allUnopenedKeys →
      k ∈ t.first.secret r ∨ k ∈ t.second.secret r ∨ k ∈ t.third.secret r := by
    simp only [chain,MerkleChain.allUnopenedKeys,union_empty,mem_union,Tree.secret,imp_self]
  cases i with
  | node =>
    refine le_trans (draw.prob_mono (Q := fun _ => False) ?_) (by simp [leafRate])
    intro r _ h
    rcases cases' r h with a|b|c
    · exact t.first.secret_label a
    · exact t.second.secret_label b
    · exact t.third.secret_label c
  | leaf =>
    by_cases a : x.1 = 0
    · refine le_trans (draw.prob_mono ?_) (safe.first k)
      intro r _ h
      rcases cases' r h with h|h|h
      · exact h
      · exact False.elim (Nat.zero_ne_one (a.symm.trans (t.second.secret_label h)))
      · exact False.elim ((by decide : 0 ≠ 2) (a.symm.trans (t.third.secret_label h)))
    by_cases b : x.1 = 1
    · refine le_trans (draw.prob_mono ?_) (safe.second k)
      intro r _ h
      rcases cases' r h with h|h|h
      · exact False.elim (a (t.first.secret_label h))
      · exact h
      · exact False.elim ((by decide : 1 ≠ 2) (b.symm.trans (t.third.secret_label h)))
    refine le_trans (draw.prob_mono ?_) (safe.third k)
    intro r _ h
    rcases cases' r h with h|h|h
    · exact False.elim (a (t.first.secret_label h))
    · exact False.elim (b (t.second.secret_label h))
    · exact h

def nodes : ℕ := (2^20 - 1) + ((2^18 - 1) + ((2^17 - 1) + 0))

def rate (F : Type) [Fintype F] (i : (Oracle F).Idx) :=
  leafRate F i + if i = BinaryIdx.node then (nodes : ℝ) * (hash F).pMax else 0

def statistical (F : Type) :=
  let err d := treeCleanErr (hash F) 2 d
  let cost d (rest : ℕ) := (2 * err d + hop1Err (hash F) 2 d) +
    3 * ((2 ^ d - 1 : ℕ) : ℝ) * rest * (hash F).pMax
  (cost 20 ((2^18-1)+((2^17-1)+0)) + (cost 18 ((2^17-1)+0) + (cost 17 0 + 0))) +
    (err 20 + (err 18 + (err 17 + 0)))

def error (l : Log (Oracle F)) (D : Observer F) :=
  statistical F + totalWork (rate F) l +
    evalSimMean t.simulate l (fun pub fin => evalMean (D fin) pub fun post _ =>
      totalWork (rate F) post - totalWork (rate F) pub)

theorem hide {draw : Draw Ω} (safe : t.Safe draw)
    (l : Log (Oracle F)) (D : Observer F) :
    |draw.mean (fun r =>
      evalSimProb ((t.chain r).toReal () >>= fun fin => SimAlgo.ofPAlgo (D fin)) l
        (fun _ b => b = true)) -
      evalSimProb (t.simulate >>= fun fin => SimAlgo.ofPAlgo (D fin)) l (fun _ b => b = true)| ≤
      t.error l D :=
  MerkleChain.merkle_chain_hiding (H := hash F) (digestDraw := Draw.uniform Digest)
    ⟨fun _ _ _ _ => rfl⟩ (binaryHash_hMax Digest (Leaf F))
    (IsAuxIdx := fun _ => False) (nodeIdx := BinaryIdx.node) id draw t.chain t.simulate ()
    (εStat := statistical F) (N := nodes) (leafRate F)
    (fun r _ => t.valid r) (fun _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => rfl)
    (t.guessing safe) l D

end Forest
end
end Ironwood.Privacy.Trees
