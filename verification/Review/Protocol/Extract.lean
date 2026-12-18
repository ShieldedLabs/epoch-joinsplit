import Proofs.Recovery.Check
import Review.Proof.Verifier
import Review.Protocol.Send

/-! Knowledge for Recovery with the encoders. The prover chooses
the public bytes, first commitment and remaining messages together. Of
the trial state, only the basis scalar is an input to extraction. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Online Security Composition Check
open Reference (CommitmentId stamp bridge BridgeProof)
open Honest (basis)
open scoped Classical
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000

abbrev Statement := Public × CommitmentId

structure Proof where
  (second third : CommitmentId)
  inner : InnerProof
  bridge : BridgeProof
  stages : Stages

/-- The first commitment fixes the basis for both transitions. -/
def verify (k : Key) (layout : Layout) (x : Statement) (p : Proof) : Check Online.Oracle Exits :=
  let a := stamp x.1 x.2
  Review.check k layout x.1 ⟨x.2,p.second,p.third,p.inner,p.bridge,p.stages⟩
    (primary basis a) (secondary basis a)

structure View where
  statement : Public
  scalar : F
  exits : Exits
  log : Commitment.History

def inputs : Bank View :=
  insert (wire (fun v => publicBits v.statement)) (insert (wire View.scalar) (exitInputs View.exits))

def Knowledge (k : Key) (layout : Layout) :=
  ∃ extract : View → Payload.Data, Cost View.log inputs extract (2^54) ∧
    FailureBound (fun x p => (verify k layout x p).run) fun x z h =>
      Opens x.1 (Payload.unpack (extract ⟨x.1,basis (stamp x.1 x.2),z,raw h⟩))

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (dims : Dimensions C) (layout : Layout)

private def table := Decoder.table View.log View.exits View.scalar

/-- The assignment recovered before reading the private transfer. -/
def recovered (v : View) : Packed :=
  Layout.restore layout.privateAt (statementBits v.statement) (table v)

private def extract (v : View) :=
  Output.read kernel.certificate.root.groups (readPacked (recovered layout v))

theorem cost : Cost View.log inputs (extract kernel layout) (2^54) := by
  have ht : Cost View.log inputs table Decoder.price := by
    apply Decoder.cost <;> apply Cost.input <;>
      simp only [inputs,exitInputs,Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto
  refine Cost.pad (ht.use ?_) Decoder.small
  intro t inc prev
  have src : Cost View.log inputs (fun v => statementBits v.statement) 0 := by
    simp only [inputs,publicBits_eq]
    exact .input (Set.mem_insert ..)
  exact Extract.readCost _ _ (src.more inc) prev

private def publicOf (a : Stamp) : Public :=
  Vector.ofFn (fun i => UInt8.ofFin (a.statement i))

private theorem accepted {x : Statement} {p : Proof} {h : Online.Log} {z : Exits}
    (ok : Pass h (verify (key dims) layout x p) z) :
    ∃ t : Composition.Transcript, t.outer.a = stamp x.1 x.2 ∧
      t.Accepts (setup (basis t.outer.a)) (binary dims x.1) layout h ∧
      (Outer.Terminal.reconstruct t.outer.z t.outer.last.1).map t.outer.exits = some z := by
  have k : key dims = matrices (binary dims x.1) := rfl
  simp only [verify,Review.check,k,inner_eq,pass_bind,pass_key,pass_ask,pass_pure] at ok
  obtain ⟨points,entry,_,⟨plan,hi,rfl⟩,⟨b,alpha⟩,hb,outer⟩ := ok
  have replay := inner_ok _ hi
  have passed := Reference.bridge_ok hb
  have eq : affine (equation layout x.1 (computed plan) b.val alpha) =
      layout.claim (binary dims x.1) b.val alpha := by
    obtain ⟨b,e⟩ := b
    change b.response.plan = plan at e
    subst plan
    rw [show equation layout x.1 (computed b.response.plan) b alpha = _ from
      funext (equation_eq dims layout x.1 b alpha)]
    exact coefficients (layout.compile (binary dims x.1) b alpha)
  rw [eq] at outer
  have same : b.val.response.plan = plan := b.property
  rw [← same] at replay
  let a := stamp x.1 x.2
  obtain ⟨i,j,k,stages,saved⟩ := stages_ok_for _ (primary_eq basis a)
    (secondary_eq basis a) entry outer
  let t : Composition.Transcript :=
    ⟨p.stages.transcript a (stamp x.1 p.second) (stamp x.1 p.third)
      (layout.claim (binary dims x.1) b.val alpha) i j k,
      points,p.inner.labels,b.val,p.bridge.nonce,alpha⟩
  exact ⟨t,rfl,⟨entry,replay,passed,rfl,stages⟩,saved⟩

/-- The same replay argument supports both the full assignment and the
smaller transfer payload. Only the latter is charged to the payload budget. -/
theorem extracts (success : View → Prop)
    (read : ∀ v, Solves (binary dims v.statement) (recovered layout v) → success v) :
    FailureBound (fun x p => (verify (key dims) layout x p).run) fun x z h =>
      success ⟨x.1,basis (stamp x.1 x.2),z,raw h⟩ := by
  intro adversary run failure
  let codes := fun a => setup (basis a)
  let policy : Adaptive.Policy := fun _ a _ => (binary dims (publicOf a),layout)
  let event := fun h => ∃ out, run.replay h = some out ∧ failure h out
  have budget := Reference.spend run []
  rw [List.length_nil,zero_add] at budget
  refine le_trans (run.prob_le_of_replay (b := fun h _ => event h)
    (fun _ out seen miss => ⟨out,seen,miss⟩)) ?_
  refine le_trans (Adaptive.controlAt policy (codes := codes) (fun a => valid (basis a)) ?_ run)
    ((run.expect_mono _ _ _ (fun l _ => bound_le l)).trans budget)
  rintro h safe early ⟨out,seen,miss⟩
  unfold run at seen
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at seen
  obtain ⟨⟨x,p⟩,_,verified⟩ := seen
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at verified
  obtain ⟨_|z,ok,eq⟩ := verified
  · cases eq
    exact False.elim miss
  cases eq
  obtain ⟨t,first,pass,saved⟩ := accepted dims layout ok
  have pub : publicOf t.outer.a = x.1 := by
    rw [first]
    ext i hi
    simp [publicOf,stamp]
  refine ⟨t,?_⟩
  dsimp only [Adaptive.selectAt,policy]
  rw [pub]
  refine ⟨publicPrefix dims _,pass,?_⟩
  rintro ⟨packed,found,sol⟩
  obtain ⟨word,decoded,rfl⟩ := Option.map_eq_some_iff.mp found
  have same : table ⟨x.1,basis (stamp x.1 x.2),z,raw h⟩ = word := by
    rw [← first]
    exact Reference.recover_table safe early saved decoded
  apply miss
  apply read
  unfold recovered
  rw [same]
  exact sol

/-- Full knowledge game, including arbitrary speculative queries and
a prover-chosen basis. Only an opening of the submitted bytes counts. -/
theorem sound : Knowledge (key kernel.dimensions) layout := by
  refine ⟨extract kernel layout,cost kernel layout,?_⟩
  apply extracts kernel.dimensions layout
    (fun v => Opens v.statement (Payload.unpack (extract kernel layout v)))
  intro v sol
  obtain ⟨t,result,valid⟩ :=
    Boundary.opens kernel.dimensions kernel.certificate v.statement _ sol
  unfold extract
  rw [unpack_decoded _ _ _ _ result]
  exact valid

/-- Successful loading fixes the key. Extraction works for every layout. -/
def load : IO {k : Key // ∀ layout, Knowledge k layout} := do
  let ⟨_,kernel⟩ ← checkedDimensions Ironwood.R1CS.Circuit.JoinSplit.recoveryPath
  return ⟨key kernel.dimensions,sound kernel⟩

end Review.Protocol.Recovery
