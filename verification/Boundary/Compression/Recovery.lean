import Boundary.Packed
import Boundary.Circuit
import Boundary.Compression.Setup
import Boundary.Compression.Oracle
import Boundary.Compression.Extraction
import Ironwood.Online.Backward
import Ironwood.Commitment.TreeLog

/-! Reconstruct the backward decoder's inputs from the completed public
history. Only the proof uses the protected ideal transcript. -/
noncomputable section
namespace Ironwood.Boundary
open Drift Ironwood.Composition Online Outer Outer.Family
open scoped Classical

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)

abbrev Addresses := Fin N → Option Slot

/-- Only successful backwards extractions on protected histories need
to be reproduced. The guard is paid by the ideal account, and is never
evaluated by the raw decoder. -/
def extract (s : Setup) (x : Security.Public) (L : Layout) (h : Online.Log)
    (t : Composition.Transcript) :=
  if Commitment.Safe Commitment.LaneCodec.iv (raw h) ∧ hits h < 1 then
    (t.extract s (binary d x) L h).bind (decode cert.root.groups x)
  else none

def Raw.entries (l : Security.History) : Commitment.History :=
  l.map fun e => ⟨e.1,e.2⟩

@[simp] theorem Raw.entries_history (l : Commitment.History) : Raw.entries (Raw.history l) = l := by
  simp [Raw.entries,Raw.history,Function.comp_def]

/-- The exit reader sees the entire history. The commitment
inverse only sees flags 0 through 4, excluding transcript flags 16 and 24. -/
def Raw.treeCalls (l : Security.History) := Commitment.treeLog (Raw.entries l)

private theorem projected_word {α : Type} {h : Online.Log} {l : Security.History}
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h))
    (calls : Raw.treeCalls l = Commitment.treeLog (raw h))
    (d : Security.Digest) (s : Commitment.Layout α) (n : ℕ) :
    (⟨Raw.treeCalls l,d⟩ : Commitment.Root).word s n =
      (⟨raw h,d⟩ : Commitment.Root).word s n := by
  rw [calls]
  funext i
  exact safe.tree_extract s n d 0 i.val

abbrev Reader (α : Type) := Security.Setup → Security.Public → Security.Proof → Security.History →
  Option α

def fromTable (_dims : Dimensions C) (cert : Recovery.Certificate C) (addr : Addresses) (find : Reader Word) : Decoder := fun u x π l =>
  (find u x π l).bind fun w => decode cert.root.groups x (Layout.restore addr (statementBits x) w)

private theorem fromTable_eq {addr : Addresses} {find : Reader Word} {u x π l L h}
    {t : Composition.Transcript} (layout : addr = Layout.privateAt L)
    (same : Commitment.Safe Commitment.LaneCodec.iv (raw h) → hits h < 1 → ∀ word,
      t.outer.extract (setup u t.outer.a) h = some word → find u x π l = some word)
    {w} (found : extract d cert (setup u t.outer.a) x L h t = some w) :
    fromTable d cert addr find u x π l = some w := by
  unfold extract at found
  split at found
  · rename_i good
    obtain ⟨packed,table,decoded⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨word,picked,eq⟩ := Option.map_eq_some_iff.mp table
    refine Option.bind_eq_some_iff.mpr ⟨word,same good.1 good.2 word picked,?_⟩
    simp only [Layout.words,binary] at eq
    rw [layout,eq]
    exact decoded
  · contradiction

/-- Implementation target. No enumeration of pin candidates, ideal log
or ideal cutoff is passed to the decoder. -/
def backwardDecoder (addr : Addresses) (read : Reader (BitVec 128 × Exits)) : Decoder :=
  fromTable d cert addr fun u x π l =>
    (read u x π l).map fun p => Online.backward (basisSetup p.1) p.2 (p.2.trees (Raw.treeCalls l))

/-- Sufficient for the witness clause of Simulation.replay. The histories
may differ on transcript calls. -/
theorem backwardDecoder_eq {addr : Addresses} {read : Reader (BitVec 128 × Exits)}
    {u x π l L h} {t : Composition.Transcript} {col}
    (layout : addr = Layout.privateAt L)
    (exit : Outer.Terminal.reconstruct t.outer.z t.outer.last.1 = some col)
    (seen : read u x π l = some (t.outer.a.state.2,t.outer.exits col))
    (calls : Raw.treeCalls l = Commitment.treeLog (raw h))
    {w} (found : extract d cert (setup u t.outer.a) x L h t = some w) :
    backwardDecoder d cert addr read u x π l = some w := by
  refine fromTable_eq d cert layout ?_ found
  intro safe early word picked
  refine Option.map_eq_some_iff.mpr ⟨_,seen,?_⟩
  unfold Exits.trees
  rw [projected_word safe calls,projected_word safe calls,projected_word safe calls]
  exact Online.backward_eq _ safe early exit picked

end Ironwood.Boundary
