module
public import Ironwood.Outer.Certified

/-! One schedule per stage. The suffix of each folded table becomes the
next stage's input. In fresh n, n counts the folds still to come. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Folding

namespace First
def schedule : Schedule :=
  -- 16 lanes, each with 2^16 coefficients. Four folds leave one lane.
  { shape := { m := 16, depth := 4, anchors := 2, fresh := fun _ => 4, workBits := 12 }
    logN := 20, queries := 56, cutoff := 268406, width := 197, pathBits := 7 }
abbrev shape := schedule.shape
end First

namespace Second
def schedule : Schedule :=
  -- Reinterpret the 2^16 survivors as 16 lanes of 2^12 coefficients.
  { shape := { m := 12, depth := 4, anchors := 2, fresh := fun _ => 4, workBits := 12 }
    logN := 18, queries := 38, cutoff := 33642, width := 64, pathBits := 9 }
abbrev shape := schedule.shape
end Second

namespace Third
def shape : Shape :=
  -- 32 lanes of 128. The 27 anchors and 5 final probes give 32 equations.
  { m := 7, depth := 5, anchors := 27, fresh := fun n => if n = 0 then 5 else 3, workBits := 15 }

def logN : ℕ := 17
def schedule : Schedule :=
  { shape := shape
    logN := logN, queries := 11, cutoff := 133, width := 4, pathBits := 1429 }

theorem certificate : schedule.Valid := by constructor <;> decide +kernel
end Third
end Ironwood.Outer
