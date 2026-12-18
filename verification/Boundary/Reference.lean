import Boundary.BackwardPass
import Boundary.Circuit
import Boundary.Ideal
import Boundary.VerifyInner
import Boundary.VerifyOuter
import Ironwood.Privacy.Algebra.Order

/-! Shared structured messages, bridge and replay lemmas. The checked
Recovery verifier and extraction game are in Review.Protocol.Extract. -/
noncomputable section
namespace Ironwood.Boundary.Reference
open Drift Ironwood.Inner Ironwood.Composition Ironwood.Security
open RecoveryJoinSplit Online Check
open Drift.FiatShamir.Blake3 (Digest)
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 5000

/-- An opaque trial identifier and a Merkle root. -/
structure CommitmentId where
  (state root : Digest)

def stamp (x : Public) (id : CommitmentId) : Stamp :=
  ⟨fun i => x[i].toFin,id.state,id.root⟩

structure BridgeProof where
  -- These are the two answers to u. The verifier derives u from the plan.
  (responseX responseY : GF128)
  weightId : Attempts.Label
  -- Claimed weighted sum of the masked table entries.
  mu : GF128
  nonce : UInt32

structure Proof where
  (first second third : CommitmentId)
  inner : InnerProof
  bridge : BridgeProof
  stages : Stages

/-- Compute the bridge equation from public answers. Draw its weights
on the 2,696 reserved addresses in increasing flat order. -/
def bridge (plan : Plan) (m : BridgeProof) :
    Check Composition.Answer ({b : Batch // b.response.plan = plan} × GF128) := do
  let u ← ask (O := Composition.Answer) (.respond plan)
  require (u ≠ 0)
  let response : Response := ⟨plan,u,m.responseX,m.responseY⟩
  -- Choose the two error weights only after X and Y are fixed.
  let (a,d) ← ask (O := Composition.Answer) (.mix response)
  let weights ← ask (O := Composition.Answer) (.weights m.weightId)
  let word := Privacy.Mask.Weights.place weights
  let batch : Batch := ⟨response,a,d,word,m.mu⟩
  -- The last challenge binds the responses, weights and claimed sum.
  let (tag,alpha) ← ask (O := Composition.Answer) (.mask batch m.nonce)
  require (tag = 0 ∧ alpha ≠ 0)
  pure (⟨batch,rfl⟩,alpha)

variable {C : R1CS.ChipCircuit} (dims : Dimensions C)
  (layout : Composition.Layout)

/-- Rejection returns none. Acceptance returns only the three roots,
three fold paths and the reconstructed terminal column. -/
def verify (x : Public) (proof : Proof) : Check Online.Oracle Exits := do
  let circuit := binary dims x
  let a := stamp x proof.first
  let points ← atKey (.first a) (ask (O := Online.Reply (.first a)) .entry)
  -- Bind the same entry values here and in the first fold.
  let pin : EntryPin := ⟨points,proof.stages.entryValues⟩
  let plan ← atKey (.inner a pin) (verifyInner circuit proof.inner)
  let (batch,alpha) ← atKey (.bridge a pin) (bridge plan proof.bridge)
  let claim := layout.claim circuit batch.val alpha
  verifyStages a (stamp x proof.second) (stamp x proof.third) points claim proof.stages

theorem bridge_ok {l : Log Composition.Answer} {plan : Plan} {m : BridgeProof}
    {b : {b : Batch // b.response.plan = plan}} {alpha : GF128} (ok : Pass l (bridge plan m) (b,alpha)) :
    Passed l b.val m.nonce alpha := by
  simp only [bridge,pass_bind,pass_ask,pass_require,pass_pure,Prod.mk.injEq] at ok
  obtain ⟨u,hu,_,nz,⟨a,d⟩,mix,w,_,⟨tag,r⟩,mask,_,⟨zero,active⟩,rfl,rfl⟩ := ok
  dsimp only at zero
  subst tag
  exact ⟨hu,nz,mix,mask,active⟩

/-- A successful online extraction agrees with the costed decoder on the
completed tree log, including when the prover made speculative queries. -/
theorem recover_table {s : Setup} {z : Exits} {t : Online.Transcript} {h : Online.Log} {w : Word}
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h)) (early : hits h < 1)
    (saved : (Outer.Terminal.reconstruct t.z t.last.1).map t.exits = some z)
    (found : t.extract s h = some w) :
    Online.backward s z (z.trees (Commitment.treeLog (raw h))) = w := by
  obtain ⟨col,exit,rfl⟩ := Option.map_eq_some_iff.mp saved
  let z := t.exits col
  have trees : z.trees (Commitment.treeLog (raw h)) = z.trees (raw h) := by
    unfold Online.Exits.trees
    congr 1 <;> funext i <;> exact safe.tree_extract _ _ _ 0 i.val
  rw [trees]
  exact Online.backward_eq s safe early exit found

end Ironwood.Boundary.Reference
