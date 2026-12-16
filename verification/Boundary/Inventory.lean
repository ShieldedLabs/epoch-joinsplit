import Security.Verifier
import Boundary.Placed
import Boundary.DecodeInventory
import Boundary.IndexedDecoder
import Boundary.Encoding
import Boundary.ForwardReplay
import Boundary.TerminalSolve
import Boundary.TransferInventory

/-! A single extraction schedule and its operation counts. -/
noncomputable section
namespace Ironwood.Boundary

namespace Index.Plan
variable {α : Type} (t : Tables)

def measure : Plan α → α × ℕ
  | .done x => (x,0)
  | .ask d f =>
    let (x,n) := measure (f (t.producer d))
    (x,1+n)

theorem measure_eq (p : Plan α) : measure t p = (p.run t,p.reads t) := by
  induction p with
  | done => rfl
  | ask d f ih => simp only [measure,ih,run,reads]
end Index.Plan

namespace Inventory
open Online
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

structure Report where
  indexEdges : ℕ
  forwardProbes : ℕ
  terminalSolves : ℕ
  reverseProbes : ℕ
  stages : List Batch
  witnessReads : ℕ

/-- Failure before a column is available skips the entire backward pass.
Once it starts, charge even a failed transfer conversion in full. -/
def Report.Valid (r : Report) (h : ℕ) (value : Option RecoveryJoinSplit.Transfer) :=
  r.indexEdges ≤ 1152 * h ∧ r.forwardProbes ≤ 1535 ∧ r.terminalSolves ≤ 1 ∧
  r.reverseProbes ≤ 7733245 ∧
    ((value = none ∧ r.reverseProbes = 0 ∧ r.stages = [] ∧ r.witnessReads = 0) ∨
      (r.terminalSolves = 1 ∧ r.stages = batches ∧ r.witnessReads = 342))

open Security Simulator.Flow

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)
  (addr : Addresses) (seed : Security.Setup → Digest)
  (u : Security.Setup) (x : Public) (π : Proof) (l : History)

def replay (t : Index.Tables) :=
  Forward.measure t.table (Forward.read (seed u) x π).game

def terminal : Option Project.Problem → Option Exits × ℕ
  | none => (none,0)
  | some p => Square.request p

theorem terminal_cost (a : Option Project.Problem) :
    (terminal a).2 ≤ 1 ∧ ((terminal a).1 ≠ none → (terminal a).2 = 1) := by
  cases a with
  | none => simp [terminal]
  | some p => exact Square.cost p

def run : Option RecoveryJoinSplit.Transfer × Report :=
  let t := Index.build l
  let (problem,forward) := replay seed u x π t
  let (out,solves) := terminal problem
  match out with
  | none => (none,⟨t.edges,forward,solves,0,[],0⟩)
  | some z =>
    let (words,reads) := (Index.trees z).measure t
    let (table,stages) := backward (setup u) z words
    let (value,n) := finish d cert x (Composition.Layout.restore addr (binary d x) table)
    (value,⟨t.edges,forward,solves,reads,stages,n⟩)

/-- Projecting the public transcript preserves every success of the full
reader. The extractor does not need to reproduce verifier rejections. -/
theorem result (layout : Public → Composition.Layout) (w : RecoveryJoinSplit.Transfer)
    (found : Index.decoder d cert addr (Pipe.reader layout seed d) u x π l = some w) :
    (run d cert addr seed u x π l).1 = some w := by
  rw [Index.decoder_eq] at found
  unfold backwardDecoder fromTable at found
  obtain ⟨table,seen,value⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨z,accepted,rfl⟩ := Option.map_eq_some_iff.mp seen
  unfold Pipe.reader at accepted
  obtain ⟨p,read,ok⟩ := Project.reader accepted
  have eq : (replay seed u x π (Index.build l)).1 = some p :=
    (Forward.measured _ _).1.trans ((Forward.read_eq l (seed u) x π).trans read)
  dsimp only [run]
  rw [eq,terminal,Square.correct p ok]
  simp only [Index.Plan.measure_eq,finish_eq,backward_eq,Index.trees_eq]
  exact value

theorem counts : (run d cert addr seed u x π l).2.Valid l.length
    (run d cert addr seed u x π l).1 := by
  have cap : (replay seed u x π (Index.build l)).2 ≤ 1535 :=
    (Forward.measured (Index.build l).table (Forward.read (seed u) x π)).2.trans Forward.budget.le
  obtain ⟨solve,full⟩ := terminal_cost (replay seed u x π (Index.build l)).1
  dsimp only [run]
  cases hit : (terminal (replay seed u x π (Index.build l)).1).1 with
  | none => exact ⟨Index.edges l,cap,solve,Nat.zero_le _,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | some z =>
    simp only [Index.Plan.measure_eq,finish_eq]
    exact ⟨Index.edges l,cap,solve,Index.read_bound l z,
      Or.inr ⟨full (by rw [hit]; simp),backward_count ..,rfl⟩⟩

end Inventory

namespace Placement.Checked
open Security

variable (p : Checked) {C : R1CS.ChipCircuit} (kernel : Certified C) (seed : Setup → Digest)

def inspect := Inventory.run kernel.dimensions kernel.certificate p.layout.privateAt seed

def extract : Extractor := fun u x π l => (p.inspect kernel seed u x π l).1

theorem preserves (u : Setup) (x : Public) (π : Proof) (l : History) (w : RecoveryJoinSplit.Transfer)
    (found : p.recover kernel seed u x π l = some w) :
    p.extract kernel seed u x π l = some w :=
  Inventory.result kernel.dimensions kernel.certificate p.layout.privateAt seed u x π l
    (fun _ => p.layout) w found

/-- The counted extractor can only shrink the original failure event. -/
theorem verified : Verification Ready (p.verify kernel seed) (p.extract kernel seed) where
  limits := (p.reference kernel seed).limits
  knowledge u ready q a cap := by
    have ref := p.reference kernel seed
    refine (failure_mono (ref.limits u ready) cap (P := extracts (p.extract kernel seed) u)
      (Q := extracts (p.recover kernel seed) u) ?_).trans (ref.knowledge u ready q a cap)
    rintro x π l _ _ ⟨w,opens,found⟩
    exact ⟨w,opens,p.preserves kernel seed u x π l w found⟩

/-- The probability bound and the inventory refer to the same extractor.
The inventory also covers histories that could never lead to acceptance. -/
theorem accounted :
    Verification Ready (p.verify kernel seed) (p.extract kernel seed) ∧
    ∀ u x π l, (p.inspect kernel seed u x π l).2.Valid l.length (p.extract kernel seed u x π l) :=
  ⟨p.verified kernel seed,
   Inventory.counts kernel.dimensions kernel.certificate p.layout.privateAt seed⟩

/-- At the public proof and log limits, including failed extraction.
The byte counts are lengths of the canonical encodings. -/
theorem bounds (u : Setup) (x : Public) (π : Proof) (l : History) (q : ℕ)
    (size : π.size ≤ 83564) (log : l.length ≤ q + verifierCalls) :
    let r := (p.inspect kernel seed u x π l).2
    (rsInputBytes x π l).length ≤ 83772 + 176 * (q + verifierCalls) ∧
    r.indexEdges ≤ 1152 * (q + verifierCalls) ∧
    r.forwardProbes ≤ 1535 ∧ r.terminalSolves ≤ 1 ∧ r.reverseProbes ≤ 7733245 ∧
    (r.stages.map Inventory.Batch.solves).sum ≤ 64 ∧ r.witnessReads ≤ 342 ∧
    ∀ w, p.extract kernel seed u x π l = some w →
      r.terminalSolves = 1 ∧ (r.stages.map Inventory.Batch.solves).sum = 64 ∧
      r.witnessReads = 342 ∧ (witnessBytes w).length ≤ 2704 := by
  obtain ⟨edges,forward,solve,reads,stages⟩ := (p.accounted kernel seed).2 u x π l
  refine ⟨?_,edges.trans (Nat.mul_le_mul_left _ log),forward,solve,reads,?_⟩
  · rw [input_length]
    omega
  rcases stages with ⟨miss,_,empty,zero⟩ | ⟨one,full,all⟩
  · simp only [empty,zero,miss,List.map_nil,List.sum_nil]
    exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ h => by contradiction⟩
  · simp only [full,all,one]
    exact ⟨by decide,le_rfl,fun w _ => ⟨trivial,by decide,trivial,witness_bound w⟩⟩

end Placement.Checked
end Ironwood.Boundary
