import Review.RankRefusal

/-! Run the public release procedure once. Its missing mass at each
identifier returns a refusal with a fresh oracle. The observer keeps
all state from its own queries, including on this branch. -/
noncomputable section
namespace Review.Prefix.Rank
open DriftLab Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw
attribute [local irreducible] Review.prove Attempt.prove InnerSender.send independent
variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
    {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)
variable (parent : Privacy.Trees.Parent)

open Outer Binary Folding Privacy.RS.Concrete in
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

private theorem atMostOne (d : Digest) : mass x p d dims parent ≤ 1 := by
  unfold mass published
  apply sample_le zero_le_one
  intro s t
  unfold pathSim simulated withSim
  iterate 5 apply expect_le univ_nonempty; intro _ _
  apply Guard.oracle_le; intro r₁ a
  apply Guard.oracle_le; intro r₂ b
  apply Guard.oracle_le; intro r₃ e
  unfold watchPath
  apply Guard.watch_le _ _ _ _ _ _ _ _ _ _ _ _ zero_le_one
  intro out _ l u
  apply Guard.oracle_le
  intro _ y
  split <;> simp

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)

include covers sat in
theorem probability (d : Digest) : mass x p d kernel.dimensions parent ∈ Set.Icc (0:ℝ) 1 := by
  have diff := abs_le.mp (matchMass x p d [] w kernel covers sat parent (by simp))
  have low := (rate x p d [] w kernel covers sat (by simp)).1
  refine ⟨?_,atMostOne _ _ _ _ _⟩
  linarith only [low,diff.2,Tests.positionLoss_le]

include covers sat in
theorem privacy (cap : ∀ d out, Reference.maxCalls (after d out) ≤ 2^63) :
    |observation x p (guarded after) kernel.dimensions w -
      simulate x p after kernel.dimensions parent| ≤ 3560 / 2^128 := by
  have yes := releasedPrivacy x p after w kernel covers sat parent (fun d a => cap d (some a))
  have no := erasedBound x p w kernel covers sat after parent (fun d => cap d none)
  have law := center x p after kernel.dimensions w
  unfold simulate
  rw [expect_add_distrib]
  unfold published
  unfold simulator at yes
  simp only [sub_mul,one_mul,expect_sub_distrib]
  rw [abs_le] at yes no ⊢
  constructor <;> linarith only [law,yes.1,yes.2,no.1,no.2]

include covers sat in
theorem adaptive {A : Type} (start : Algo Online.Oracle A) (observe : A → Follow)
    (budget : ∀ d out, Reference.maxCalls (start.bind fun a => observe a d out) ≤ 2^63) :
    |session x p kernel.dimensions w start observe -
      simulate x p (fun d out => start.bind fun a => observe a d out) kernel.dimensions parent| ≤
        3560 / 2^128 := by
  rw [delay]
  exact privacy x p _ w parent kernel covers sat budget

theorem guarantees {C : R1CS.ChipCircuit} (cert : Certified C) :
    Guarantees cert.dimensions cert.certificate.publicSize := by
  intro p x w covers sat
  exact ⟨acceptance x p w cert covers sat, fun parent =>
    ⟨probability x p w parent cert covers sat, adaptive x p w parent cert covers sat⟩⟩

end Review.Prefix.Rank
