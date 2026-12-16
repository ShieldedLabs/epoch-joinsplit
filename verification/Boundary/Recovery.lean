import Boundary.Circuit
import Boundary.Setup
import Boundary.Oracle
import Boundary.Extraction
import Ironwood.Online.Backward
import Ironwood.Commitment.TreeLog

/-! The first commitment, its entry points and answers, and the private
word addresses suffice to recover the transfer from the final raw log.
This is a mathematical specification. Pin.candidate uses choice. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab Ironwood.Composition Online Outer Outer.Family
open scoped Classical

structure EntryData where
  root : Security.Digest
  pin : EntryPin

def EntryData.ofTranscript (t : Composition.Transcript) : EntryData :=
  ⟨t.outer.a.root,t.pin⟩

def EntryData.leaves (a : EntryData) (l : Commitment.History) :=
  (⟨l,a.root⟩ : Commitment.Root).word Commitment.LaneCodec.first First.logN

theorem final_leaves (t : Composition.Transcript) (h : Online.Log)
    (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h)) (early : hits h < 1) :
    (EntryData.ofTranscript t).leaves (raw h) = one h t.outer.a := by
  exact final_word h safe early t.outer.a Commitment.LaneCodec.first First.logN

def EntryData.table (a : EntryData) (s : Setup) (l : Commitment.History) : Option Word :=
  a.pin.candidate (RS.entryView (a.leaves l) s.first)

theorem final_table {t : Composition.Transcript} {s : Setup} {I : Circuit} {L : Layout}
    {h : Online.Log} (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h)) (early : hits h < 1)
    (pass : t.Accepts s I L h) {w} (found : t.outer.extract s h = some w) :
    (EntryData.ofTranscript t).table s (raw h) = some w := by
  obtain ⟨p,hit,pick⟩ := t.outer.pinned s h found
  rw [pass.entry] at hit
  cases hit
  unfold EntryData.table
  rw [final_leaves t h safe early]
  exact pick

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)

abbrev Addresses := Fin N → Option Slot

/-- Only successful backwards extractions on protected histories need
to be reproduced. The guard is paid by the ideal account, and is never
evaluated by the raw decoder. -/
def extract (s : Setup) (x : Security.Public) (L : Layout) (h : Online.Log)
    (t : Composition.Transcript) :=
  if Commitment.Safe Commitment.LaneCodec.iv (raw h) ∧ hits h < 1 then
    (t.extract s (binary d x) L h).bind (decode d cert x)
  else none

def Raw.entries (l : Security.History) : Commitment.History :=
  l.map fun e => ⟨e.1,e.2⟩

@[simp] theorem Raw.entries_history (l : Commitment.History) : Raw.entries (Raw.history l) = l := by
  simp [Raw.entries,Raw.history,Function.comp_def]

/-- The entry and exit readers see the entire history. The commitment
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

def fromTable (addr : Addresses) (find : Reader Word) : Decoder := fun u x π l =>
  (find u x π l).bind fun w => decode d cert x (Layout.restore addr (binary d x) w)

private theorem fromTable_eq {addr : Addresses} {find : Reader Word} {u x π l L h}
    {t : Composition.Transcript} (layout : addr = Layout.privateAt L)
    (same : Commitment.Safe Commitment.LaneCodec.iv (raw h) → hits h < 1 → ∀ word,
      t.outer.extract (setup u) h = some word → find u x π l = some word)
    {w} (found : extract d cert (setup u) x L h t = some w) :
    fromTable d cert addr find u x π l = some w := by
  unfold extract at found
  split at found
  · rename_i good
    obtain ⟨packed,table,decoded⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨word,picked,eq⟩ := Option.map_eq_some_iff.mp table
    refine Option.bind_eq_some_iff.mpr ⟨word,same good.1 good.2 word picked,?_⟩
    unfold Layout.words at eq
    rw [layout,eq]
    exact decoded
  · contradiction

abbrev ReadEntry := Reader EntryData

/-- Reference for comparing replays. This may require arbitrary list search. -/
def decoder (addr : Addresses) (read : ReadEntry) : Decoder :=
  fromTable d cert addr fun u x π l =>
    (read u x π l).bind fun a => a.table (setup u) (Raw.treeCalls l)

theorem decoder_eq {addr : Addresses} {read : ReadEntry} {u x π l L h}
    {t : Composition.Transcript} (entry : read u x π l = some (.ofTranscript t))
    (layout : addr = Layout.privateAt L)
    (calls : Raw.treeCalls l = Commitment.treeLog (raw h))
    (pass : t.Accepts (setup u) (binary d x) L h) {w}
    (found : extract d cert (setup u) x L h t = some w) :
    decoder d cert addr read u x π l = some w := by
  refine fromTable_eq d cert layout ?_ found
  intro safe early word picked
  have final := final_table safe early pass picked
  rw [entry,Option.bind_some]
  unfold EntryData.table at final ⊢
  unfold EntryData.leaves at final ⊢
  rw [projected_word safe calls,final]

/-- Implementation target. No enumeration of pin candidates, ideal log
or ideal cutoff is passed to the decoder. -/
def backwardDecoder (addr : Addresses) (read : Reader Exits) : Decoder :=
  fromTable d cert addr fun u x π l =>
    (read u x π l).map fun z => Online.backward (setup u) z (z.trees (Raw.treeCalls l))

/-- Sufficient for the witness clause of Simulation.replay. The histories
may differ on transcript calls. -/
theorem backwardDecoder_eq {addr : Addresses} {read : Reader Exits}
    {u x π l L h} {t : Composition.Transcript} {col}
    (layout : addr = Layout.privateAt L)
    (exit : Outer.Terminal.reconstruct t.outer.z t.outer.last.1 = some col)
    (seen : read u x π l = some (t.outer.exits col))
    (calls : Raw.treeCalls l = Commitment.treeLog (raw h))
    {w} (found : extract d cert (setup u) x L h t = some w) :
    backwardDecoder d cert addr read u x π l = some w := by
  refine fromTable_eq d cert layout ?_ found
  intro safe early word picked
  refine Option.map_eq_some_iff.mpr ⟨_,seen,?_⟩
  unfold Exits.trees
  rw [projected_word safe calls,projected_word safe calls,projected_word safe calls]
  exact Online.backward_eq _ safe early exit picked

end Ironwood.Boundary
