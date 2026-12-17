module
public import Ironwood.Outer.Oracle

/-! One fold. Read `moves` first. The three intermediate statements record
exactly the information that has become public since the last fold.
Only the proof looks at the final log when assigning a potential. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding Finset
open scoped Classical

namespace Fold

structure Announced (F : Type) (s : Shape) (n : ℕ) where
  state : State F s (n+1)
  header : Wire.Header F s

structure Probed (F : Type) (s : Shape) (n : ℕ) extends Announced F s n where
  points : Points F s n
  origin : Wire.ProbeId

structure Answered (F : Type) (s : Shape) (n : ℕ) extends Probed F s n where
  endpoints : Reply F s n

variable {F I D : Type} [Field F] {s : Shape} {n : ℕ}

def Answered.next (y : Answered F s n) (c : Coins F s n) :=
  advance y.state y.header.packet y.points y.endpoints c

def Answered.key (y : Answered F s n) (i : Nonce s) : Key F s D :=
  .close y.state y.header.packet y.origin y.points y.endpoints i

variable (O : D → Type) [Fintype I] [Fintype F]
  (v : View F I s.m s.depth) (bad : Pins F s → Prop)

/-- A recorded nonce has the potential of its successor. An unqueried
nonce cannot close on this log, so it receives the incoming score. -/
def outcome (l : Log (Answer F s O)) (y : Answered F s n)
    (w : Option (Table F s.m s.depth)) (i : Nonce s) : ℝ :=
  match l.lookup (y.key i) with
  | some c => (guarded O v bad n).potential l (y.next c) w
  | none => (guarded O v bad (n+1)).potential l y.state w

/-- Once the endpoints are fixed, only the nonce can still be chosen. -/
def answered (n : ℕ) : Boundary (Answer F s O) where
  Public := Answered F s n
  Private := Table F s.m (n+1)
  Witness := Table F s.m s.depth
  potential l y w := univ.sup' univ_nonempty (outcome O v bad l y w)

/-- After the draw every vector of endpoint pairs is still available. -/
def probed (n : ℕ) : Boundary (Answer F s O) where
  Public := Probed F s n
  Private := Table F s.m (n+1)
  Witness := Table F s.m s.depth
  potential l z w := univ.sup' univ_nonempty fun e =>
    (answered O v bad n).potential l (Answered.mk z e) w

/-- The header fixes the probe key and leaves the score unchanged. -/
def announced (n : ℕ) : Boundary (Answer F s O) where
  Public := Announced F s n
  Private := Table F s.m (n+1)
  Witness := Table F s.m s.depth
  potential l a w := (guarded O v bad (n+1)).potential l a.state w

def announce (n : ℕ) : Reduction (guarded O v bad (n+1)) (announced O v bad n)
    (Wire.Header F s) where
  reduce x h := .done (Announced.mk x h)
  prove x t := .done (Wire.header x t,t)
  extract _ _ _ := some

def probe (n : ℕ) : Reduction (announced O v bad n) (probed O v bad n) Wire.ProbeId where
  reduce a id := .query (.probes a.state a.header.packet id) fun p => .done (Probed.mk a p id)
  prove a t := .query (.probes a.state a.header.packet default) fun _ => .done (default,t)
  extract _ _ _ := some

def reply (n : ℕ) : Reduction (probed O v bad n) (answered O v bad n) (Reply F s n) where
  reduce z e := .done (Answered.mk z e)
  prove z t := .done (answer z.points t,t)
  extract _ _ _ := some

def trial (y : Answered F s n) (i : Nonce s) : Algo (Answer F s O) (Coins F s n) :=
  .query (y.key i) .done

def close (n : ℕ) : Reduction (answered O v bad n) (guarded O v bad n) (Nonce s) where
  reduce y i := (trial O y i).bind fun c => .done (y.next c)
  prove y t := (search (trial O y) (List.finRange _)).bind fun (i,r) => .done (i,fold r t)
  extract _ _ _ := some

def moves (n : ℕ) :=
  (announce O v bad n).compose (
    (probe O v bad n).compose (
      (reply O v bad n).compose (close O v bad n)))

end Fold

variable {F I D : Type} [Field F] {s : Shape} (O : D → Type)
  [Fintype I] [Fintype F] (v : View F I s.m s.depth) (bad : Pins F s → Prop)

/-- Keep the two-field wire format at the stage interface. -/
def step (n : ℕ) : Reduction (guarded O v bad (n+1))
    (guarded O v bad n) (Wire.Named F s n) :=
  (Fold.moves O v bad n).repack Wire.pack id (potential := (guarded O v bad n).potential)

/-- The composed verifier makes exactly the original two draws, in order. -/
theorem step_reduce (n : ℕ) (x : State F s (n+1)) (m : Wire.Named F s n) :
    (step O v bad n).reduce x m =
      (Folding.round v (draws O m.origin (s := s)) n).reduce x (Wire.expand m.toFold) := rfl

end Ironwood.Outer
