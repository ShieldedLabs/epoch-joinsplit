import Review.Simulation.Sampling
import Review.Rank.Session

/-! Recover a single finite distribution from the continuation-based
simulator. Every random choice here precedes the call to the observer. -/
noncomputable section
namespace Review.Prefix.Rank
open Drift Ironwood Boundary Outer Binary Folding OuterProof Fields Finset Privacy.RS
open Privacy.RS.Concrete Commitment
open FiatShamir.Blake3 (Digest Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 210000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

namespace Sampled
variable {d : Digest} {h : Online.Log}

private theorem links {s t : Schedule} [Nonempty (Query.Sample s)] (ids : List Link.Trial)
    (nonces : List (Nonce t.shape)) (x : State F s.shape 0)
    (pay : Follow → Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ)
    (ok : ∀ u i j v, Sampled d Reference.Proof h (fun a => pay a u i j v)) :
    Sampled d Reference.Proof h (fun a => linkWork ids nonces x (pay a)) := by
  unfold linkWork
  by_cases nz : Projection.coefficient x.path ≠ 0
  · simp only [ite_eq_left nz]
    apply mean; intro u
    apply search; intro i
    apply search; intro j
    apply jobs; exact ok u i j
  simp only [ite_eq_right nz]; exact zero

private theorem observe (d : Digest) (α : F) (p : Reference.Proof)
    (l : Online.Log) (kept : Preserves h l) :
    Sampled d Reference.Proof h (fun a => yes l (publish (only a) α d (some p))) := by
  unfold publish
  by_cases nz : α ≠ 0
  · simp only [ite_eq_left nz,only]
    cases release (some p) with
    | none => exact zero
    | some u => exact proof u l kept
  simp only [ite_eq_right nz]; exact zero

private theorem path (x : Security.Public) (d : Digest) (h : Online.Log)
    (I : Composition.Circuit) (L : Composition.Layout) (s : Path) (t : Batching.Tape)
    (parent : Privacy.Trees.Parent) :
    Sampled d Reference.Proof h (fun a => pathSim x d h I L s t (only a) parent) := by
  unfold pathSim simulated withSim
  iterate 5 apply mean; intro _
  apply oracle _ _ _ (List.prefix_refl _); intro r₁ a h₁
  apply oracle _ _ _ h₁; intro r₂ b h₂
  apply oracle _ _ _ h₂; intro r₃ c h₃
  unfold watchPath watch publicWork
  dsimp only
  apply jobs; intro u
  apply links; intro aux i f v
  apply links; intro aux' j g r
  unfold endWork
  split
  swap; · exact zero
  apply mean; intro aux''
  apply search; intro k
  exact observe _ _ _ _ (preserves _ h₃ _ _)

theorem publication {C : R1CS.ChipCircuit} (x : Security.Public) (p : Placement.Checked)
    (d : Digest) (dims : Dimensions C) (h : Online.Log) (parent : Privacy.Trees.Parent) :
    Sampled d Reference.Proof h (fun a => published x p d a dims h parent) := by
  unfold published
  apply samples
  intro s t
  exact path _ _ _ _ _ _ _ _

end Sampled
end Review.Prefix.Rank
