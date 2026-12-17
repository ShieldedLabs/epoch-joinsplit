import Boundary.BackwardPass
import Boundary.Circuit
import Boundary.Ideal
import Boundary.Layout
import Boundary.VerifyInner
import Boundary.VerifyOuter
import Ironwood.Privacy.Algebra.Order

/-!
# Recovery knowledge in the typed oracle model

The adversary chooses a statement and proof after arbitrary oracle calls.
The verifier uses the same oracle, so verification reuses earlier answers.
A trial key includes the 200 statement bytes and the roots of its branch.
Merkle compression has its own domain. Both kinds of calls count toward q.

Read the definitions above the proof section, then `knowledge_soundness`
and `extraction_cost`.
-/
noncomputable section
namespace Ironwood.Boundary.RSM2.Reference
open DriftLab Ironwood.Inner Ironwood.Composition Ironwood.Security
open RecoveryJoinSplit Online RSM2.Check
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 5000

/-- An opaque trial identifier and a Merkle root. -/
structure CommitmentId where
  state : Digest
  root : Digest

def stamp (x : Public) (id : CommitmentId) : Stamp :=
  ⟨fun i => x[i].toFin,id.state,id.root⟩

structure BridgeProof where
  first : GF128
  second : GF128
  weightId : Attempts.Label
  mu : GF128
  nonce : UInt32

structure Proof where
  first : CommitmentId
  second : CommitmentId
  third : CommitmentId
  inner : InnerProof
  bridge : BridgeProof
  stages : Stages

/-- Compute the bridge equation from public answers. Draw its weights
on the 3,597 reserved addresses in increasing flat order. -/
def bridge (plan : Plan) (m : BridgeProof) : Check Composition.Answer (Batch × GF128) := do
  let u ← ask (O := Composition.Answer) (.respond plan)
  require (u ≠ 0)
  let response : Response := ⟨plan,u,m.first,m.second⟩
  let mix ← ask (O := Composition.Answer) (.mix response)
  let weights ← ask (O := Composition.Answer) (.weights m.weightId)
  let word : Word := Privacy.Mask.scatter (fun i : Privacy.Mask.Addresses 16 4 13 =>
    weights (Privacy.Mask.Weights.slot i))
  let batch : Batch := ⟨response,mix.1,mix.2,word,m.mu⟩
  let challenge ← ask (O := Composition.Answer) (.mask batch m.nonce)
  require (challenge.1 = 0 ∧ challenge.2 ≠ 0)
  pure (batch,challenge.2)

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (p : Placement.Checked)

/-- Rejection returns none. Acceptance returns only the three roots,
three fold paths and the reconstructed terminal column. -/
def verify (x : Public) (proof : Proof) : RSM2.Game Exits := do
  let circuit := binary kernel.dimensions x
  let a := stamp x proof.first
  let points ← atKey (.first a) (ask (O := Online.Reply (.first a)) .entry)
  let pin : EntryPin := ⟨points,proof.stages.first.1⟩
  let plan ← atKey (.inner a pin) (verifyInner circuit proof.inner)
  let (batch,alpha) ← atKey (.bridge a pin) (bridge plan proof.bridge)
  let claim := p.layout.claim circuit batch alpha
  verifyStages a (stamp x proof.second) (stamp x proof.third) points claim proof.stages

/-- Use the folded child to select agreeing positions. The same
positions support every lane decoded in this stage. -/
def decodeStage {s : Outer.Schedule} (code : Outer.RS.Code s GF128) (word : s.Word GF128)
    (path : Binary.Path GF128 s.shape.depth 0) (child : Binary.Table GF128 s.shape.m 0) :=
  Coding.Decode.batch (s := s.shape) (s.view code.encode word) code.read path child

/-- No oracle access, prover state or rewind. Read the trees from the
completed compression log and decode in reverse stage order. -/
def extract (x : Public) (exits : Exits) (log : Commitment.History) : Option Transfer :=
  let trees := exits.trees (Commitment.treeLog log)
  let third := decodeStage Outer.RS.exitCode trees.third exits.third exits.column
  let second := decodeStage Outer.RS.secondary trees.second exits.second
    ((Outer.Link.splitColumn GF128 5 7).symm third)
  let table := decodeStage Outer.RS.primary trees.first exits.first
    ((Outer.Link.splitColumn GF128 4 12).symm second)
  let packed := Layout.restore p.layout.privateAt (binary kernel.dimensions x) table
  Boundary.decode kernel.dimensions kernel.certificate x packed

abbrev Adversary := Algo Online.Oracle (Public × Proof)

def experiment (adversary : Adversary) : Algo Online.Oracle (Public × Option Exits) :=
  adversary.bind fun (x,proof) =>
    (verify kernel p x proof).run.bind fun result => .done (x,result)

/-- Rejecting is never a knowledge failure. An accepted proof must
yield an opening of these exact bytes under the Recovery rules. -/
def failure (log : Online.Log) (out : Public × Option Exits) : Prop :=
  match out with
  | (_,none) => False
  | (x,some exits) => ¬∃ transfer, extract kernel p x exits (Online.raw log) = some transfer ∧
                       Security.Opens x transfer

/-- Costed implementation using an index over the final compression history. -/
def inspect (x : Public) (z : Exits) (l : Commitment.History) :=
  let index := Index.build (Raw.history l)
  let (value,work) := Inventory.recover kernel.dimensions kernel.certificate
    p.layout.privateAt x index z
  (value,index.edges,work)

/-! ## Proofs -/

private def statement (a : Stamp) : Public :=
  Vector.ofFn (fun i => UInt8.ofFin (a.statement i))

private theorem bound (x : Public) (id : CommitmentId) : statement (stamp x id) = x := by
  ext i hi
  simp [statement,stamp]

theorem bridge_ok {l : Log Composition.Answer} {plan : Plan} {m : BridgeProof}
    {b : Batch} {alpha : GF128} (ok : Pass l (bridge plan m) (b,alpha)) :
    b.response.plan = plan ∧ Passed l b m.nonce alpha := by
  simp only [bridge,pass_bind,pass_ask,pass_require,pass_pure,Prod.mk.injEq] at ok
  obtain ⟨u,hu,_,nz,⟨a,d⟩,mix,w,_,⟨tag,r⟩,mask,_,⟨zero,active⟩,rfl,rfl⟩ := ok
  dsimp only at zero
  subst tag
  exact ⟨rfl,hu,nz,mix,mask,active⟩

theorem accepted {x : Public} {proof : Proof} {log : Online.Log} {z : Exits}
    (ok : Pass log (verify kernel p x proof) z) :
    ∃ t : Composition.Transcript, statement t.outer.a = x ∧
      t.Accepts Setup.standard (binary kernel.dimensions x) p.layout log ∧
      (Outer.Terminal.reconstruct t.outer.z t.outer.last.1).map t.outer.exits = some z := by
  simp only [verify,pass_bind,pass_key,pass_ask] at ok
  obtain ⟨points,entry,plan,hi,⟨b,alpha⟩,hb,outer⟩ := ok
  have replay := inner_ok _ hi
  obtain ⟨same,passed⟩ := bridge_ok hb
  rw [← same] at replay
  obtain ⟨first,second,third,stages,saved⟩ := stages_ok entry outer
  let t : Composition.Transcript :=
    ⟨proof.stages.transcript (stamp x proof.first) (stamp x proof.second) (stamp x proof.third)
      (p.layout.claim (binary kernel.dimensions x) b alpha) first second third,
      points,proof.inner.labels,b,proof.bridge.nonce,alpha⟩
  exact ⟨t,bound x proof.first,⟨entry,replay,passed,rfl,stages⟩,saved⟩

theorem measured (x : Public) (z : Exits) (l : Commitment.History) :
    (inspect kernel p x z l).1 = extract kernel p x z l := by
  unfold inspect extract
  dsimp only
  rw [Inventory.recover_eq,Raw.treeCalls,Raw.entries_history]
  rfl

private def policy : Adaptive.Policy :=
  fun a => (binary kernel.dimensions (statement a),p.layout)

/-- Use the same table as the composition proof. On a safe log,
discarding non-tree calls and waiting for verification to finish
preserves every word the proof recovered. -/
private theorem recover {x : Public} {z : Exits} {t : Composition.Transcript} {h : Online.Log}
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h)) (early : hits h < 1)
    (saved : (Outer.Terminal.reconstruct t.outer.z t.outer.last.1).map t.outer.exits = some z)
    (ok : t.Recovered Setup.standard (binary kernel.dimensions x) p.layout h) :
    ∃ w, extract kernel p x z (raw h) = some w ∧ Security.Opens x w := by
  obtain ⟨col,exit,rfl⟩ := Option.map_eq_some_iff.mp saved
  obtain ⟨packed,found,sol⟩ := ok
  obtain ⟨word,decoded,rfl⟩ := Option.map_eq_some_iff.mp found
  have back := Online.backward_eq Setup.standard safe early exit decoded
  let z := t.outer.exits col
  have trees : z.trees (Commitment.treeLog (raw h)) = z.trees (raw h) := by
    unfold Online.Exits.trees
    congr 1 <;> funext i <;> exact safe.tree_extract _ _ _ 0 i.val
  obtain ⟨w,result,valid⟩ := Boundary.opens kernel.dimensions kernel.certificate x _ sol
  refine ⟨w,?_,valid⟩
  change Boundary.decode _ _ x (p.layout.words (binary kernel.dimensions x)
    (Online.backward Setup.standard z (z.trees (Commitment.treeLog (raw h))))) = some w
  rw [trees,back]
  exact result

private theorem bad (adversary : Adversary) (log : Online.Log) (out : Public × Option Exits)
    (run : (experiment kernel p adversary).replay log = some out)
    (miss : failure kernel p log out)
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw log)) (early : hits log < 1) :
    Adaptive.Failure (policy kernel p) Setup.standard log := by
  rw [experiment,Algo.replay_bind,Option.bind_eq_some_iff] at run
  obtain ⟨⟨x,proof⟩,_,h⟩ := run
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_|z,ok,eq⟩ := h
  · cases eq
    exact False.elim miss
  · cases eq
    obtain ⟨t,rfl,pass,saved⟩ := accepted kernel p ok
    exact ⟨t,publicPrefix kernel.dimensions _,pass,
      fun sol => miss (recover kernel p safe early saved sol)⟩

/-- Joint probability of acceptance and failed extraction for any
adaptive adversary, charging calls by both parties. -/
theorem knowledge_soundness (adversary : Adversary) :
    let run := experiment kernel p adversary
    let q := maxCalls run
    run.prob (failure kernel p) ≤ (q : ℝ) / 2^128 + 4 * q * (q + 1) / 2^256 :=
  control (policy kernel p) _ _ (bad kernel p adversary)

/-- Inventory for the same extractor, after verification. Each triple
counts column decodes, positions and the strict degree bound. -/
theorem extraction_cost (x : Public) (z : Exits) (l : Commitment.History) :
    (inspect kernel p x z l).1 = extract kernel p x z l ∧
    let (_,edges,work) := inspect kernel p x z l
    edges ≤ 1152 * l.length ∧ work.reverseProbes ≤ 7733245 ∧
    work.stages = [⟨32,2^17,128⟩,⟨16,2^18,4096⟩,⟨16,2^20,65536⟩] ∧
    work.witnessReads = 342 := by
  have edge := Index.edges (Raw.history l)
  rw [Raw.history,List.length_map] at edge
  exact ⟨measured kernel p x z l,edge,Inventory.recover_cost ..⟩

end Ironwood.Boundary.RSM2.Reference
