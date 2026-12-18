module

public import Drift.Sumcheck.Round
public import Drift.LaneSkip.Interpolation

@[expose] public section
/-! Boolean forms and the terminal mix of three gate claims and a copy check. -/
noncomputable section
namespace Ironwood.BinaryR1CS
open Drift Binary
variable {H F : Type} [Field F] {n : ℕ}

def parity (w : Bits n) (l : List (Fin n)) := l.foldr (fun j b => w j ^^ b) false

abbrev Input (H F : Type) (b : ℕ) := LaneSkip.Input H F b
abbrev Terminal (H F : Type) [Field F] (b : ℕ) :=
  Sumcheck.State (Input H F b × F) F b 0

abbrev Mix (F : Type) := Fin 3 → F

def rhs {b : ℕ} (x : Terminal H F b) (m : F × F) (r : Mix F) :=
  m.1 + r 0 * m.2 + r 1 * (x.target + x.scale * (m.1 * m.2))

end Ironwood.BinaryR1CS
