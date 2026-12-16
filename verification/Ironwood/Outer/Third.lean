module
public import Ironwood.Outer.Certified

/-! Stage 3 over a fixed partial word. The indices on fresh counts run
from 4 down to zero. Only the last fold keeps its fresh equations separate. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Third
open DriftLab Binary Folding Finset
open scoped Classical

def shape : Shape where
  m := 7
  depth := 5
  anchors := 27
  fresh n := if n = 0 then 5 else 3
  workBits := 15

def logN : ℕ := 17
def schedule : Schedule where
  shape := shape
  logN := logN
  queries := 11
  cutoff := 133
  width := 4
  pathBits := 1429

theorem certificate : schedule.Valid := by constructor <;> decide +kernel

abbrev Position := Fin (2 ^ logN)
abbrev Column (F : Type) := Cube 7 F
variable {F D : Type} [Field F] [Fintype F]

abbrev CodeBounds (encode : Column F →ₗ[F] (Position → F)) := schedule.CodeBounds encode

variable (card_F : Fintype.card F = Schedule.Q)
  (encode : Column F →ₗ[F] (Position → F)) (word : Position → Option (Cube 5 F)) (O : D → Type)

abbrev view := schedule.view encode word
abbrev stage := schedule.stage encode word O

theorem honest (t : Table F 7 5) :
    Preserves (stage encode word O)
      (fun x h => ((view encode word).valid x h ∧ h = t) ∧ x.quadratic = 0)
      (Wire.valid (s := shape) (view encode word) t) :=
  schedule.honest encode word O t

variable [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
include card_F in
theorem sound (bounds : CodeBounds encode) :
    Accounted (stage encode word O) (Log.weightedCount price) :=
  Schedule.sound (s := schedule) (F := F) encode word O certificate card_F bounds

end Ironwood.Outer.Third
