import Review.RSM4.Simulation.Normalize

/-! Statistical zero knowledge for one Recovery attempt, including
refusal. The observer may choose all inputs after making prior queries.
The simulator samples the proof and the continued oracle table before
the final observer runs. It receives neither the witness nor the observer. -/
noncomputable section
namespace Review.RSM4.Recovery
open Drift Ironwood Boundary Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

variable {C : R1CS.ChipCircuit}

def ZeroKnowledge (dims : Dimensions C) (width : C.publicWords = 26) : Prop :=
  ∃ sim : Placement.Checked → Security.Public → (h : Online.Log) → Digest → Prefix.Rank.Sampler Message h,
    ∀ {A : Type} (start : Algo Online.Oracle A) (placement : A → Placement.Checked)
      (input : A → Security.Public) (witness : A → R1CS.Witness C.numWords)
      (observe : A → Digest → Option Message → Algo Online.Oracle Bool),
      (∀ a, Placement.covers (placement a).data C) →
      (∀ a, C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width (input a)) (witness a)) →
      ∀ q, Reference.maxCalls start + q ≤ 2^63 →
      (∀ a d out, Reference.maxCalls (observe a d out) ≤ q) →
      |realView dims start placement input witness observe -
        start.expect [] (fun h a => 𝔼 d, (sim (placement a) (input a) h d).run d (observe a))| ≤
          977 / 2^128

theorem zeroKnowledge (kernel : Certified C) :
    ZeroKnowledge kernel.dimensions kernel.certificate.publicSize := by
  -- Raw compression supplies the three trees. The indexed-leaf parent
  -- parameter of the field plan is unused in this experiment.
  let parent : Privacy.Trees.Parent := fun _ _ => 0
  refine ⟨fun p x h d => sampler (binary kernel.dimensions x) x d h parent p,?_⟩
  intro A start placement input witness observe covers valid q budget cap
  exact normalized start kernel placement input witness observe parent
    (fun a => (placement a).of_cover kernel (input a) (witness a) (covers a) (valid a))
    q budget cap

end Review.RSM4.Recovery
