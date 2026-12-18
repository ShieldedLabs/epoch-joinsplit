import Review.Observation
import Review.Protocol.Complete

/-! Statistical zero knowledge for one Recovery attempt, including
refusal. The observer may choose all inputs after making prior queries.
The simulator samples the proof and the continued oracle table before
the final observer runs. It receives neither the witness nor the observer. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Finset
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

variable {C : R1CS.ChipCircuit}

variable (dims : Dimensions C)
variable {A : Type} (start : Algo Online.Oracle A) (placement : A → Placement.Checked)
  (input : A → Security.Public) (witness : A → R1CS.Witness C.numWords)
  (observe : A → Digest → Option Message → Algo Online.Oracle Bool)

def realView :=
  start.expect [] fun h a => 𝔼 r, 𝔼 m, 𝔼 d,
    (sender dims (placement a) (input a) (witness a) r m d).run.expect h fun l out =>
      (observe a d out).expect l fun _ yes => if yes then 1 else 0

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

end Review.Protocol.Recovery
