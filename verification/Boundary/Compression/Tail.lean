import Boundary.Compression.Front
import Boundary.Compression.Lowering

/-! A verifier with a single remaining callback. The callback receives
the first root and anchors, the folded application claim and the bytes
following the mask nonce. It must report how many bytes it consumed. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Ironwood.Inner Speculation
open Verifier.Recovery (Frame)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

structure Input where
  statement : Public
  commitment : Verifier.Recovery.FirstCommitment
  pin : Online.EntryPin
  cv : Digest
  batch : Composition.Batch
  alpha : GF128
  remaining : ByteArray

abbrev Output := Option (ℕ × Online.Exits)
abbrev Tail := Security.Setup → Input → Game Output

namespace Tail
variable (finish : Tail) (u : Security.Setup) (x : Public) (a : Frame)

def consume (n : ℕ) : Output → Game Bool
  | none => .done false
  | some (m,_) => .done (m == n)

def invoke : Front.End := fun p _ cv batch alpha =>
  Front.chain (consume a.tailBytes.size)
    (finish u ⟨x,a.commitment,Simulator.pin p a.answers,cv,batch,alpha,a.tailBytes⟩)

def raw (domain : Digest) (circ : Public → Composition.Circuit) (π : Proof) : Game Bool :=
  match Verifier.Recovery.parse (Entry.words x) π with
  | none => .done false
  | some frame => Front.game domain x frame (circ x) (invoke finish u x frame)

variable {finish u x a}

def Bounded (finish : Tail) (u : Security.Setup) :=
  ∀ data : Input, data.remaining.size ≤ 83576 →
    (finish u data).within (verifierCalls - 743)

end Tail
end Ironwood.Boundary.Simulator.Flow
