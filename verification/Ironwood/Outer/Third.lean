module
public import Ironwood.Outer.Certified

/-! Stage 3 over a fixed partial word. The indices on fresh counts run
from 4 down to zero. Only the last fold keeps its fresh equations separate. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Third
open DriftLab Folding

def shape : Shape :=
  { m := 7, depth := 5, anchors := 27, fresh := fun n => if n = 0 then 5 else 3, workBits := 15 }

def logN : ℕ := 17
def schedule : Schedule :=
  { shape := shape
    logN := logN, queries := 11, cutoff := 133, width := 4, pathBits := 1429 }

theorem certificate : schedule.Valid := by constructor <;> decide +kernel

end Ironwood.Outer.Third
