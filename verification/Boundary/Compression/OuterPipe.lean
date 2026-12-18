import Boundary.Compression.OuterHandoff
import Boundary.Compression.OuterTerminal
import Boundary.Compression.Tail

/-! Assemble the streaming outer verifier and the corresponding ideal
selector. Only roots, the three paths and the reconstructed column
survive in the decoder output. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security Speculation Ironwood.Inner Outer Binary
open Verifier.Recovery (familyStamp)
open scoped Classical
set_option maxHeartbeats 1280000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 7000

theorem Linkage.game_eq {s : Outer.Schedule} {b : Shape} {X K : Type}
    (fmt : Commitment.Layout (Cube s.shape.depth GF128)) (old : Digest)
    (L : Link GF128 s.Position K s.shape b s.queries) (r t : Linkage s b)
    (x : State GF128 s.shape 0) (next : Linkage.After b X) (cv : Digest) (w : WireIn) :
    Linkage.game fmt old L r x next cv w = Linkage.game fmt old L t x next cv w := by
  unfold Linkage.game
  apply congrArg (Successor.game _ _ _)
  funext root d v p
  rw [Lane.game_eq _ (t.lane (familyStamp cv root))]
  rfl

namespace Pipe
variable (u : Online.Setup)

def left := RS.firstLink (fun _ => none) (fun _ => none)
  u.first u.second
def right := RS.secondLink (fun _ => none) (fun _ => none)
  u.second

abbrev X := ℕ × Online.Exits
abbrev A := State GF128 First.shape 0
abbrev B := State GF128 Second.shape 0
abbrev C := State GF128 Third.shape 0

def exit (a b c : Digest) (x : A) (y : B) (z : C) : Last.End X :=
  fun w h => (w.offset,⟨a,b,c,x.path,y.path,z.path,h⟩)

def final (a b c : Digest) (x : A) (y : B) : Lane.Then Third.shape 0 X :=
  fun cv w z => Last.game (Format.vector 96) z c (exit a b c x y z) cv w

def second (a b : Digest) (x : A) : Lane.Then Second.shape 0 X :=
  fun cv w y => Linkage.game Commitment.LaneCodec.second b (right u)
    (Linkage.third (familyStamp cv a) (familyStamp cv b)) y (fun c => final a b c x y) cv w

def first (a : Digest) : Lane.Then First.shape 0 X :=
  fun cv w x => Linkage.game Commitment.LaneCodec.first a (left u)
    (Linkage.second (familyStamp cv a)) x (fun b => second u a b x) cv w

variable (circ : Public → Composition.Circuit) (layout : Public → Composition.Layout)

def initial (q : Public) (pin : Online.EntryPin) (batch : Composition.Batch) (alpha : GF128) :=
  Folding.start (s := First.shape) ((layout q).claim (circ q) batch alpha) pin.points pin.values

def run (data : Input) : Game Output :=
  (Lane.first (familyStamp data.cv data.commitment.digest)).game (first u data.commitment.digest) First.shape.depth
    data.cv ⟨data.remaining,0⟩ (initial circ layout data.statement data.pin data.batch data.alpha)

def finish : Tail := fun _ data =>
  run (basisSetup data.commitment.basis) circ layout data

def visitB (a b : Online.Stamp) (y : B) :=
  Linkage.visit (right u) (Linkage.third a b) y (fun c z => Last.selector a b c z (Format.vector 96))

def visitA (a : Online.Stamp) (x : A) :=
  Linkage.visit (left u) (Linkage.second a) x (visitB u a)

def selector (codes : Online.Codes) : Flow.Outer := fun q a pin batch alpha =>
  (Lane.first a).sequence (visitA (codes a) a) First.shape.depth le_rfl (initial circ layout q pin batch alpha)

end Pipe
end Ironwood.Boundary.Simulator.Flow
