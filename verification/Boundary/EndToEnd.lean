import Boundary.Inventory

/-!
# RSM2 · What acceptance guarantees

Start at Guarantee for the claim, then follow the names above it with
Go to Definition. The proof section starts immediately after Guarantee.
Review.lean separates the statement (A), the human efficiency review (B)
and matching an implementation to this model (C).
Run ./check rs-knowledge once from the repository root to prepare the imports.

The mathematical claim ends at the Recovery transfer rules. To apply it to
a deployment, check the circuit certificate, the placement, the initial
chaining value and correspondence of the byte verifier. The oracle here is
a random compression function. The cost inventory leaves arithmetic and
the implementation of each solver to the reviewer.
-/
noncomputable section
namespace Ironwood.Boundary
open Security RecoveryJoinSplit
open scoped Classical

namespace RSM2
open Simulator.Flow

/-! ## 1. Public inputs fixed before the adversary runs

Certified contains the circuit dimensions and certificate. Checked contains
an allocation and a proof that it passes the placement check. The seed is
the initial chaining value. No random setup or honest prover is assumed.
-/
variable {C : R1CS.ChipCircuit} (kernel : Certified C)
    (placement : Placement.Checked) (seed : Digest)

/-! ## 2. The verifier

Public is exactly 200 bytes. The proof is an arbitrary byte array.
The parser checks the RSM2 tag and framing. Front.game handles the first
commitment, inner proof and bridge. Pipe.run processes the three RS stages.
Tail.consume accepts only a successful result consuming the entire suffix.
-/
def verify (statementBytes : Public) (proof : Proof) : Game Bool :=
  let circuit := binary kernel.dimensions
  match Verifier.Recovery.parse (Entry.words statementBytes) proof with
  | none => .done false
  | some frame =>
    Front.game seed statementBytes frame (circuit statementBytes) fun points _ cv batch alpha =>
      let anchors := Simulator.pin points frame.answers
      let input : Simulator.Flow.Input :=
        ⟨statementBytes, frame.root, anchors, cv, batch, alpha, frame.tailBytes⟩
      Front.chain (Tail.consume frame.tailBytes.size)
        (Pipe.run Online.Setup.standard circuit (fun _ => placement.layout) input)

/-! ## 3. One backward pass, with its own work report

The only extra input is the completed first-answer log. Index.build indexes
it in both directions. Forward.read replays just the challenges needed for
recovery. The terminal system has 32 unknowns and 96 supplied coordinates.
A failed reconstruction skips the tree walk. Otherwise recover the partial
words and decode the stages in reverse. Layout.restore puts the witness
values back in circuit order. The transfer reader uses a cache of 342 words.
-/
def inspect (statementBytes : Public) (proof : Proof) (log : History) :
    Option Transfer × Inventory.Report :=
  let index := Index.build log
  let path := Inventory.Forward.read seed statementBytes proof
  let (problem, probes) := Inventory.Forward.measure index.table path.game
  let (exit, solves) := match problem with
    | none => (none, 0)
    | some system => Inventory.Square.request system
  match exit with
  | none => (none, ⟨index.edges, probes, solves, 0, [], 0⟩)
  | some finalState =>
    let (words, reads) := (Index.trees finalState).measure index
    let (table, stages) := Inventory.backward Online.Setup.standard finalState words
    let witness := Composition.Layout.restore placement.layout.privateAt
      (binary kernel.dimensions statementBytes) table
    let (transfer, accesses) :=
      Inventory.finish kernel.dimensions kernel.certificate statementBytes witness
    (transfer, ⟨index.edges, probes, solves, reads, stages, accesses⟩)

def extract (statementBytes : Public) (proof : Proof) (log : History) : Option Transfer :=
  (inspect kernel placement seed statementBytes proof log).1

/-! ## 4. The event and the bound

A successful extraction must return a transfer for the very same public
bytes, including SigHash. Follow transferRules for the application checks
and Sequential.defined for the hash guards.
-/
def recovered (statementBytes : Public) (proof : Proof) (log : History) : Prop :=
  ∃ (statement : Statement) (transfer : Transfer),
    Statement.decode statementBytes = some statement ∧
    statement.encode = statementBytes ∧
    extract kernel placement seed statementBytes proof log = some transfer ∧
    transferRules Orchard.parameters statement transfer ∧
    Sequential.defined Orchard.parameters statement transfer

/-- The adversary chooses both inputs after up to q adaptive calls.
Game.mean reuses the first answer to every repeated key. Verification
continues from the adversary's log. This is a joint probability bound,
with no conditioning on acceptance. -/
def failureProbability (adversary : Game (Public × Proof)) : ℝ :=
  Game.mean adversary [] fun prior (statementBytes, proof) =>
    (verify kernel placement seed statementBytes proof).mean prior fun log accepted =>
      indicator (accepted = true ∧ ¬recovered kernel placement seed statementBytes proof log)

/-- The same extractor must meet these limits even on malformed inputs.
Each batch lists the number of full-field column decodes, the number of
positions and the strict polynomial degree bound, in that order. -/
def withinBudget (log : History) (result : Option Transfer × Inventory.Report) : Prop :=
  let (transfer, work) := result
  work.indexEdges ≤ 1152 * log.length ∧
  work.forwardProbes ≤ 1535 ∧
  work.terminalSolves ≤ 1 ∧
  work.reverseProbes ≤ 7733245 ∧
  ((transfer = none ∧ work.reverseProbes = 0 ∧ work.stages = [] ∧ work.witnessReads = 0) ∨
   (work.terminalSolves = 1 ∧
    work.stages = [⟨32, 2^17, 128⟩, ⟨16, 2^18, 4096⟩, ⟨16, 2^20, 65536⟩] ∧
    work.witnessReads = 342))

/-- The complete claim. Only the knowledge clause is probabilistic.
The first two clauses apply to arbitrary bytes and logs. The same fixed
circuit, placement, seed and extraction algorithm occur in all three. -/
structure Guarantee : Prop where
  verifierLimits : ∀ statementBytes proof,
    (verify kernel placement seed statementBytes proof).within (2^20) ∧
    (proof.size > 83564 → verify kernel placement seed statementBytes proof = .done false)
  extractionCost : ∀ statementBytes proof log,
    withinBudget log (inspect kernel placement seed statementBytes proof log)
  knowledge : ∀ (q : ℕ) (adversary : Game (Public × Proof)), adversary.within q →
    let n : ℝ := (q : ℝ) + ((2^20 : ℕ) : ℝ)
    failureProbability kernel placement seed adversary ≤
      n / 2^128 + 8 * n * (n + 1) / 2^256

/-! ## Proofs -/

/-- The generic interface carries a setup argument. RS ignores it. -/
def unused : Setup := fun _ => 0

theorem verifier_eq :
    verify kernel placement seed = placement.verify kernel (fun _ => seed) unused := by
  rfl

theorem extractor_eq :
    inspect kernel placement seed = placement.inspect kernel (fun _ => seed) unused := by
  rfl

theorem counted (statementBytes : Public) (proof : Proof) (log : History) :
    withinBudget log (inspect kernel placement seed statementBytes proof log) := by
  rw [extractor_eq]
  exact (placement.accounted kernel (fun _ => seed)).2 unused statementBytes proof log

end RSM2

/-- For a typed public input the witness opens that very statement.
All 200 bytes participate in the equality, including SigHash. -/
theorem opens_encoded (s : Statement) (t : Transfer) :
    Security.Opens s.encode t ↔ RecoveryJoinSplit.opens Orchard.parameters s t := by
  constructor
  · rintro ⟨r,eq,valid⟩
    have same := congrArg Statement.decode eq
    rw [Statement.decode_encode,Statement.decode_encode] at same
    exact Option.some.inj same ▸ valid
  · exact fun valid => ⟨s,rfl,valid⟩

theorem extracts_iff (e : Extractor) (u : Setup) (x : Public) (π : Proof) (l : History) :
    extracts e u x π l ↔ ∃ (s : Statement) (t : Transfer),
      Statement.decode x = some s ∧ s.encode = x ∧ e u x π l = some t ∧
      RecoveryJoinSplit.opens Orchard.parameters s t := by
  constructor
  · rintro ⟨t,⟨s,rfl,valid⟩,found⟩
    exact ⟨s,t,Statement.decode_encode s,rfl,found,valid⟩
  · rintro ⟨s,t,_,encoded,found,valid⟩
    exact ⟨t,⟨s,encoded,valid⟩,found⟩

namespace RSM2
variable {C : R1CS.ChipCircuit} (kernel : Certified C)
    (placement : Placement.Checked) (seed : Digest)

theorem end_to_end : Guarantee kernel placement seed := by
  have sound := placement.verified kernel (fun _ => seed)
  constructor
  · rw [verifier_eq]
    exact sound.limits unused (always_ready unused)
  · exact counted kernel placement seed
  · intro q adversary cap
    have claim := sound.knowledge unused (always_ready unused) q adversary cap
    simp only [extracts_iff, RecoveryJoinSplit.opens, Placement.Checked.extract,
      knowledgeError, verifierCalls] at claim
    unfold failureProbability recovered extract
    rw [verifier_eq, extractor_eq]
    exact claim

end RSM2
end Ironwood.Boundary
