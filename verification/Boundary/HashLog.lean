import Security.Experiment
import Ironwood.Commitment.TreeLog

/-! Convert between the typed Merkle log and the key/value pairs used
by the decoder. Only tree domains may produce a node in the index. -/
namespace Ironwood.Boundary
open DriftLab

def Raw.history (l : Commitment.History) : Security.History :=
  l.map fun e => (e.input,e.output)

def Raw.entries (l : Security.History) : Commitment.History :=
  l.map fun e => ⟨e.1,e.2⟩

@[simp] theorem Raw.entries_history (l : Commitment.History) : Raw.entries (Raw.history l) = l := by
  simp [Raw.entries,Raw.history,Function.comp_def]

def Raw.treeCalls (l : Security.History) := Commitment.treeLog (Raw.entries l)

end Ironwood.Boundary
