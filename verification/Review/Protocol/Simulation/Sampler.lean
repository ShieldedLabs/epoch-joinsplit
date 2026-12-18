import Review.Protocol.Simulation.Averaging
import Review.Simulation.Sampling

/-! Produce a finite sampler before receiving any continuation. A failed
search or release test yields no message, and the original log is retained. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open OuterProof (full average)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 270000
attribute [local irreducible] Finset.expect full Batching.nonces released SearchTape.draw

open Outer Drift.Folding Prefix.Rank Prefix.Rank.Sampled
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable {d : Digest} {h : Online.Log}

private theorem test (p : Prop) (f : Follow → ℝ) (ok : Sampled d Message h f) :
    Sampled d Message h (fun a => Transcript.gate true p (f a)) := by
  by_cases valid : p
  · simpa only [Transcript.gate,ite_true,valid] using ok
  · simp only [Transcript.gate,ite_true,valid,ite_false]; exact zero

private theorem linkDraw {s t : Schedule} [Nonempty (Query.Sample s)] (ids : List Link.Trial)
    (nonces : List (Nonce t.shape)) (x : State F s.shape 0)
    (pay : Follow → Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ)
    (ok : ∀ u i j v, Sampled d Message h (fun a => pay a u i j v)) :
    Sampled d Message h (fun a => Transcript.transition ids nonces x (pay a)) := by
  unfold Transcript.transition
  apply Sampled.mean; intro u
  apply Sampled.search; intro i
  apply Sampled.search; intro j
  apply Sampled.jobs; exact ok u i j

private theorem multiplier (p : Prop) (f : Follow → ℝ) (ok : Sampled d Message h f) :
    Sampled d Message h (fun a => Transcript.keep p (f a)) := test p f ok

private theorem observed (r : Commitment.History) (prior : Online.raw h <+: r)
    (l u : Online.Log) (msg : Outcome → Message) (y : Outcome) :
    Sampled d Message h (fun a =>
      Transcript.resume (fun out => a d (some (msg out))) (h ++ l ++ u) y r) :=
  Sampled.proof (msg y) _ (Sampled.preserves _ prior _ _)

attribute [local irreducible] Sampled Forest.simTree Transcript.watchAt Transcript.playback
  Transcript.gate Transcript.keep Transcript.resume

private theorem pathSampler (I : Circuit) (x : Security.Public) (d : Digest) (h : Online.Log)
    (L : Layout) (s : Prefix.Path) (t : Batching.Tape) (parent : Privacy.Trees.Parent) :
    Sampled d Message h (fun a => idealPath I x d h L s t a parent) := by
  unfold idealPath synthetic withSim
  iterate 5 apply Sampled.mean; intro _
  apply Sampled.oracle _ _ _ (List.prefix_refl _); intro r₁ a h₁
  apply Sampled.oracle _ _ _ h₁; intro r₂ b h₂
  apply Sampled.oracle _ _ _ h₂; intro r₃ e h₃
  unfold watchPath
  dsimp only
  apply multiplier
  unfold Transcript.watchAt Transcript.playback
  dsimp only
  apply Sampled.jobs; intro u
  apply test
  apply test
  apply linkDraw; intro aux i f v
  apply test
  apply test
  apply linkDraw; intro aux' j g r
  apply test
  unfold finishWork
  apply Sampled.mean; intro aux''
  apply Sampled.search; intro k
  exact observed _ h₃ _ _ _ _

variable (I : Circuit) (x : Security.Public) (d : Digest) (h : Online.Log)
    (parent : Privacy.Trees.Parent) (p : Placement.Checked)

theorem publication :
    Sampled d Message h (fun a => published I x d h a parent p) := by
  unfold published
  apply samples
  intro s t
  exact pathSampler I x d h p.layout s t parent

attribute [local semireducible] Sampled

def sampler : Sampler Message h := (publication I x d h parent p).choose

theorem sampled (after : Follow) :
    published I x d h after parent p = (sampler I x d h parent p).published d after :=
  (publication I x d h parent p).choose_spec after

end Review.Protocol.Recovery
