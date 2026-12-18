import Review.RoundLoss

/-! A public release rule for the outer sender. Read the sample indices
from the three multiproofs. Refuse if the position matrices fail the
rank test. This makes no further oracle calls and never retries. -/
noncomputable section
namespace Review.Fields.Guard
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
open Query Commitment
attribute [local irreducible] Finset.expect

def Shows {s : Schedule} (a : Commitment.Opening F s) (xs : Sample s) :=
  ∀ j, a.tree.opening 0 (xs j).val = some j

def Allowed (p : Outcome) :=
  let t := p.2.stages
  ∃ xs : Positions, Query.Sender.Eligible xs ∧ Shows t.open₁.opening xs.1 ∧
    Shows t.open₂.opening xs.2.1 ∧ Shows t.open₃ xs.2.2

def release (out : Option Outcome) := out.filter fun p => decide (Allowed p)

private theorem location {n : ℕ} {J : Type} (t : Tree n) (pos : J → ℕ) (i k : ℕ) (j : J)
    (hit : (t.prune pos i).opening i k = some j) : pos j = k := by
  induction t generalizing i with
  | leaf =>
    rw [Tree.prune] at hit
    split at hit
    · rename_i found
      rw [Commitment.Proof.opening] at hit
      split at hit
      · rename_i eq
        cases Option.some.inj hit
        exact found.choose_spec.trans eq.symm
      contradiction
    contradiction
  | node _ _ _ left right =>
    rw [Tree.prune] at hit
    split at hit
    · rw [Commitment.Proof.opening] at hit
      split at hit
      · exact left _ hit
      exact right _ hit
    contradiction

private theorem shows_iff {s : Schedule} (t : Tree s.logN) (x y : Sample s) (sent) :
    Shows (s := s) ⟨sent,t.prune (fun j => (x j).val) 0⟩ y ↔ x = y := by
  constructor
  · intro h
    exact Function.Embedding.ext fun j => Fin.ext (location t (fun i => (x i).val) 0 _ j (h j))
  rintro rfl j
  exact Tree.opened (fun i => (x i).val) (fun _ _ eq => x.injective (Fin.ext eq))
    t 0 j (Nat.zero_le _) (by rw [zero_add]; exact (x j).isLt)

variable (o : Query.Sender) (c : Concrete.Claim) (z : Draws OOD.count)

theorem allowed_iff (a : Online.Stamp) (t : Tree S₁.logN) (b : Tree S₂.logN) (e : Tree S₃.logN)
    (d : Concrete.View) (out : Output) (u : Links out) (x : Statement) :
    Allowed (x,Fields.proof o c z a t b e d out u) ↔ o.FullRank := by
  simp only [Allowed,Fields.proof,Fields.opening,shows_iff]
  constructor
  · rintro ⟨⟨i,j,k⟩,ok,rfl,rfl,rfl⟩
    exact ok
  exact fun ok => ⟨o.samples,ok,rfl,rfl,rfl⟩

variable (after : Option Outcome → Algo Online.Oracle Bool)

theorem filtered (a : Online.Stamp) (t : Tree S₁.logN) (b : Tree S₂.logN) (e : Tree S₃.logN)
    (d : Concrete.View) (out : Output) (u : Links out) (x : Statement) (bad : ¬o.FullRank) :
    release (some (x,Fields.proof o c z a t b e d out u)) = none := by
  simp [release,allowed_iff,bad]

theorem refused (bad : ¬o.FullRank) (w : Composition.Word) (x : Security.Public) (id : Digest) :
    fieldGame o z w full x id [] (fun p => after (release (some p))) (fun _ _ => c) =
    fieldGame o z w full x id [] (fun _ => after none) (fun _ _ => c) := by
  unfold fieldGame watch publicWork
  dsimp only
  apply congrArg; funext r₁ a
  apply congrArg; funext r₂ b
  apply congrArg; funext r₃ e
  apply congrArg; funext u
  apply congrArg; funext aux i f v
  apply congrArg; funext aux' j g r
  apply congrArg; funext aux'' k
  have same (h : Online.Log) (p : Option Outcome) (eq : p = none) :
      (𝔼 u : (Post.coins (after p)).carrier,
        (Post.run (after p) u h).expect r₃ fun _ yes => if yes then 1 else 0) =
      (𝔼 u : (Post.coins (after none)).carrier,
        (Post.run (after none) u h).expect r₃ fun _ yes => if yes then 1 else 0) := by rw [eq]
  apply same
  exact filtered _ _ _ _ _ _ _ _ _ _ _ bad

end Review.Fields.Guard
