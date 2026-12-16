module
public import Ironwood.Outer.Fold
public import Ironwood.Outer.Pin

/-! A stage consumes one coordinate per fold and returns an agreement score. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding
open scoped Classical

variable {F I D : Type} [Field F] {s : Shape} (O : D → Type)
  [Fintype I] [Fintype F] (v : View F I s.m s.depth) (bad : Pins F s → Prop)

open EntryPoint

/-- Retain the downstream table only if the entry alone singles it out.
This check belongs to extraction. The verifier never enumerates candidates. -/
def retain (l : Log (Answer F s O)) (_ : Binary.Sum F s.m s.depth)
    (y : Fin s.anchors → F) (t : Table F s.m s.depth) :=
  if ∃ p, l.lookup .entry = some p ∧ ¬bad p ∧ (Pin.mk p y).agrees v t then some t else none

def initialPin :=
  { pin O bad (.input v.valid (Table F s.m s.depth)) (creditAt v) id with
    extract := retain O v bad }

def enter : Reduction (.input v.valid (Table F s.m s.depth))
    (guarded O v bad s.depth) (Fin s.anchors → F) :=
  ((initialPin O v bad).compose (attach v O bad)).repack
    (Equiv.prodPUnit _) id (potential := (guarded O v bad s.depth).potential)

/-- At zero remaining variables keep the ordinary equation and every
outstanding evaluation separate. The ambiguity allowance can now be dropped. -/
def leave : Reduction (guarded O v bad 0)
    (pinnedBoundary (s := s) (R := Answer F s O) v 0) Unit where
  reduce x _ := .done x
  prove _ t := .done ((),t)
  extract _ _ _ := some

def rounds : (n : ℕ) → Reduction (guarded O v bad n)
    (pinnedBoundary (s := s) (R := Answer F s O) v 0) (Wire.Rounds F s n)
  | 0 => leave O v bad
  | n+1 => (step O v bad n).compose (rounds n)

def reduceStage := (enter O v bad).compose (rounds O v bad s.depth)

end Ironwood.Outer
