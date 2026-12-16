import Ironwood.Online.Setup
import Boundary.TreeReads
import Boundary.DecodeInventory
import Boundary.TransferInventory

/-! The same pass serves both verifiers. Start with the three roots, fold
paths and reconstructed terminal column. The log supplies hashes only.
There is no challenge oracle, candidate list, prover or witness argument. -/
noncomputable section
namespace Ironwood.Boundary.Inventory
open Online Security

structure Work where
  reverseProbes : ℕ
  stages : List Batch
  witnessReads : ℕ

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)
    (addr : Fin Composition.N → Option Composition.Slot) (x : Public) (t : Index.Tables) (z : Exits)

def recover : Option RecoveryJoinSplit.Transfer × Work :=
  let (words,reads) := (Index.trees z).measure t
  let (table,stages) := backward Online.Setup.standard z words
  let witness := Composition.Layout.restore addr (binary d x) table
  let (value,n) := finish d cert x witness
  (value,⟨reads,stages,n⟩)

/-- The bounds hold even if the index is inconsistent or the exit is bogus. -/
theorem recover_cost :
    let w := (recover d cert addr x t z).2
    w.reverseProbes ≤ 7733245 ∧ w.stages = batches ∧ w.witnessReads = 342 := by
  simp only [recover,Index.Plan.measure_eq,finish_eq]
  exact ⟨Index.Plan.reads_le (Index.trees_bound z) _,backward_count ..,trivial⟩

theorem recover_eq (l : History) :
    (recover d cert addr x (Index.build l) z).1 =
      decode d cert x (Composition.Layout.restore addr (binary d x)
        (Online.backward Online.Setup.standard z (z.trees (Raw.treeCalls l)))) := by
  simp only [recover,Index.Plan.measure_eq,finish_eq,backward_eq,Index.trees_eq]

end Ironwood.Boundary.Inventory
