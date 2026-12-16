import Boundary.TreeReads
import Boundary.Lowering

/-! Share one index across verifier replay and the three reconstructed
words. The existing replay theorem can use this decoder unchanged. -/
noncomputable section
namespace Ironwood.Boundary.Index
open Online

def Tables.table (t : Tables) : Channel.Table :=
  fun k => (t.lookup k).getD ((0,0),(0,0))

theorem table_eq (l : Security.History) : (build l).table = Entry.table l := by
  funext k
  simp only [Tables.table,lookup,Entry.table]

variable {S : Type} {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)
    (addr : Addresses) (driver : Simulator.Driver S)

def reconstruct : Reader Composition.Word := fun u x π l => do
  let t := build l
  let trace ← Verifier.Recovery.verify (driver.engine u t.table) (Entry.words x) π
  let z ← driver.exit trace.exit
  let words := (trees z).run t
  return Online.backward (setup u) z words

def decoder : Decoder := fromTable d cert addr (reconstruct driver)

theorem decoder_eq : decoder d cert addr driver = backwardDecoder d cert addr driver.reader := by
  unfold decoder backwardDecoder
  apply congrArg (fromTable d cert addr)
  funext u x π l
  simp only [reconstruct,Simulator.Driver.reader,table_eq,trees_eq,Option.map_eq_bind]
  cases Verifier.Recovery.verify (driver.engine u (Entry.table l)) (Entry.words x) π <;> rfl

/-- The bound counts reverse index probes, including misses. It holds
also on histories with collisions, and for arbitrary terminal data. -/
theorem read_bound (l : Security.History) (z : Exits) :
    (trees z).reads (build l) ≤ 7733245 :=
  Plan.reads_le (trees_bound z) _

end Ironwood.Boundary.Index
