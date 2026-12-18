import Boundary.BackwardPass
import Boundary.Circuit
import Boundary.Ideal
import Boundary.VerifyInner
import Boundary.VerifyOuter
import Ironwood.Privacy.Algebra.Order

/-!
# Recovery knowledge in the typed oracle model

Fix any layout. Verification and extraction use the same private addresses.
The adversary chooses a statement and proof after arbitrary oracle calls.
The verifier uses the same oracle, so verification reuses earlier answers.
A trial key includes the 200 statement bytes and the roots of its branch.
Merkle compression has its own domain. Both kinds of calls count toward q.

Start with `knowledge_soundness` for the game and failure event. Follow
`verify` and `extract` for the two algorithms. `extraction_cost` counts the
work after acceptance.
-/
noncomputable section
namespace Ironwood.Boundary.Reference
open DriftLab Ironwood.Inner Ironwood.Composition Ironwood.Security
open RecoveryJoinSplit Online Check
open DriftLab.FiatShamir.Blake3 (Digest)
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

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (dims : Dimensions C)
  (groups : R1CS.Circuit.JoinSplit.RootGroups)
  (layout : Composition.Layout) (privateAt : Fin N → Option Slot)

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
  let packed := Layout.restore privateAt (statementBits x) table
  Boundary.decode groups x packed

/-- Costed implementation using an index over the final compression history. -/
def inspect (x : Public) (z : Exits) (l : Commitment.History) :=
  let index := Index.build l
  let (value,work) := Inventory.recover groups privateAt x index z
  (value,index.edges,work)

/-! ## Proofs -/

private def statement (a : Stamp) : Public :=
  Vector.ofFn (fun i => UInt8.ofFin (a.statement i))

private theorem bound (x : Public) (id : CommitmentId) : statement (stamp x id) = x := by
  ext i hi
  simp [statement,stamp]

theorem bridge_ok {l : Log Composition.Answer} {plan : Plan} {m : BridgeProof}
    {b : {b : Batch // b.response.plan = plan}} {alpha : GF128} (ok : Pass l (bridge plan m) (b,alpha)) :
    Passed l b.val m.nonce alpha := by
  simp only [bridge,pass_bind,pass_ask,pass_require,pass_pure,Prod.mk.injEq] at ok
  obtain ⟨u,hu,_,nz,⟨a,d⟩,mix,w,_,⟨tag,r⟩,mask,_,⟨zero,active⟩,rfl,rfl⟩ := ok
  dsimp only at zero
  subst tag
  exact ⟨hu,nz,mix,mask,active⟩

theorem accepted {x : Public} {proof : Proof} {log : Online.Log} {z : Exits}
    (ok : Pass log (verify dims layout x proof) z) :
    ∃ t : Composition.Transcript, statement t.outer.a = x ∧
      t.Accepts Setup.standard (binary dims x) layout log ∧
      (Outer.Terminal.reconstruct t.outer.z t.outer.last.1).map t.outer.exits = some z := by
  simp only [verify,pass_bind,pass_key,pass_ask] at ok
  obtain ⟨points,entry,plan,hi,⟨b,alpha⟩,hb,outer⟩ := ok
  have replay := inner_ok _ hi
  have passed := bridge_ok hb
  rw [← b.property] at replay
  obtain ⟨first,second,third,stages,saved⟩ := stages_ok entry outer
  let t : Composition.Transcript :=
    ⟨proof.stages.transcript (stamp x proof.first) (stamp x proof.second) (stamp x proof.third)
      (layout.claim (binary dims x) b.val alpha) first second third,
      points,proof.inner.labels,b.val,proof.bridge.nonce,alpha⟩
  exact ⟨t,bound x proof.first,⟨entry,replay,passed,rfl,stages⟩,saved⟩

theorem measured (x : Public) (z : Exits) (l : Commitment.History) :
    (inspect groups privateAt x z l).1 = extract groups privateAt x z l := by
  unfold inspect extract
  dsimp only
  rw [Inventory.recover_eq]
  rfl

private def policy : Adaptive.Policy :=
  fun _ a _ => (binary dims (statement a),layout)

/-- A successful online extraction agrees with the costed decoder on the
completed tree log, including when the prover made speculative queries. -/
theorem recover_table {z : Exits} {t : Online.Transcript} {h : Online.Log} {w : Word}
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h)) (early : hits h < 1)
    (saved : (Outer.Terminal.reconstruct t.z t.last.1).map t.exits = some z)
    (found : t.extract Setup.standard h = some w) :
    Online.backward Setup.standard z (z.trees (Commitment.treeLog (raw h))) = w := by
  obtain ⟨col,exit,rfl⟩ := Option.map_eq_some_iff.mp saved
  let z := t.exits col
  have trees : z.trees (Commitment.treeLog (raw h)) = z.trees (raw h) := by
    unfold Online.Exits.trees
    congr 1 <;> funext i <;> exact safe.tree_extract _ _ _ 0 i.val
  rw [trees]
  exact Online.backward_eq Setup.standard safe early exit found

/-- Use the same table as the composition proof. On a safe log,
discarding non-tree calls and waiting for verification to finish
preserves every word the proof recovered. -/
private theorem recover {x : Public} {z : Exits} {t : Composition.Transcript} {h : Online.Log}
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h)) (early : hits h < 1)
    (saved : (Outer.Terminal.reconstruct t.outer.z t.outer.last.1).map t.outer.exits = some z)
    (ok : t.Recovered Setup.standard (binary kernel.dimensions x) layout h) :
    ∃ w, extract kernel.certificate.root.groups layout.privateAt x z (raw h) = some w ∧
      Security.Opens x w := by
  obtain ⟨packed,found,sol⟩ := ok
  obtain ⟨word,decoded,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨w,result,valid⟩ := Boundary.opens kernel.dimensions kernel.certificate x _ sol
  refine ⟨w,?_,valid⟩
  change Boundary.decode _ x (layout.words (binary kernel.dimensions x)
    (Online.backward Setup.standard z (z.trees (Commitment.treeLog (raw h))))) = some w
  rw [recover_table safe early saved decoded]
  exact result

/-! ## Guarantees -/

/-- The adversary and verifier share one oracle. Rejection contributes
zero to the failure probability. After acceptance, the extractor must
return a transfer that opens precisely the submitted statement. -/
theorem knowledge_soundness (adversary : Algo Online.Oracle (Public × Proof)) :
    let run := adversary.bind fun (x,proof) =>
      (verify kernel.dimensions layout x proof).run.bind fun result => .done (x,result)
    let failure (log : Online.Log) (out : Public × Option Exits) : Prop :=
      match out with
      | (_,none) => False
      | (x,some exits) =>
        match extract kernel.certificate.root.groups layout.privateAt x exits (Online.raw log) with
        | none => True
        | some transfer => ¬Security.Opens x transfer
    let q := maxCalls run
    run.prob failure ≤ (q : ℝ) / 2^128 + 4 * q * (q + 1) / 2^256 := by
  intro run failure q
  refine control (policy kernel.dimensions layout) run failure ?_
  intro log out seen miss safe early
  unfold run at seen
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at seen
  obtain ⟨⟨x,proof⟩,_,verified⟩ := seen
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at verified
  obtain ⟨_|z,ok,eq⟩ := verified
  · cases eq
    exact False.elim miss
  · cases eq
    obtain ⟨t,rfl,pass,saved⟩ := accepted kernel.dimensions layout ok
    refine ⟨t,publicPrefix kernel.dimensions _,pass,?_⟩
    intro sol
    obtain ⟨w,found,valid⟩ := recover kernel layout safe early saved sol
    simp only [failure,found] at miss
    exact miss valid

/-- Inventory for the same extractor, after verification. Each triple
counts column decodes, positions and the strict degree bound. -/
theorem extraction_cost (x : Public) (z : Exits) (l : Commitment.History) :
    (inspect groups privateAt x z l).1 = extract groups privateAt x z l ∧
    let (_,edges,work) := inspect groups privateAt x z l
    edges = 256 * (Commitment.treeLog l).length ∧ work.reverseProbes ≤ 7733245 ∧
    work.stages = [⟨32,2^17,128⟩,⟨16,2^18,4096⟩,⟨16,2^20,65536⟩] ∧
    work.witnessReads = 342 := by
  exact ⟨measured groups privateAt x z l,Index.edges l,Inventory.recover_cost ..⟩

end Ironwood.Boundary.Reference
