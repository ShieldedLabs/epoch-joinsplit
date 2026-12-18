import Rust.History
import Rust.Opening

/-! The Merkle walk changes only the oracle log. Between the two
transcript reads, switch to that extended log while retaining every
pending byte, including a full uncompressed block. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.codec
open Drift Binary
open Ironwood.Security (Key Game)
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def resume {X : Type} (go : WireIn → Channel.State → Game (Option X)) :
    Opening.Continue X := fun s ss w => Channel.receive (go w) s (ss.flatMap Entry.rootBytes)

theorem reset {s : Outer.Schedule} {X : Type}
    (fmt : Commitment.Layout (Cube s.shape.depth F128)) (root : Security.Digest)
    (path : Path F128 s.shape.depth 0) (pos : Fin s.queries ↪ s.Position)
    (y : Fin s.queries → F128) (state : Channel.State) (calls : List Key) (w : WireIn)
    (go : WireIn → Channel.State → Game (Option X))
    (same : ∀ u t cs, go u {t with calls := cs} = go u t) :
    Opening.authenticate fmt root path pos y {state with calls := calls} w (resume go) =
      Opening.authenticate fmt root path pos y state w (resume go) := by
  unfold Opening.authenticate
  split
  · rfl
  apply Wire.receive_reset
  intro t cs
  congr 1
  funext d
  cases d with
  | none => rfl
  | some d =>
    simp only [Opening.check]
    split
    · exact Wire.receive_reset _ (same _) _ _ _
    · rfl

/-- Replay sibling absorption at the log returned by the tree walker.
The incoming log may already contain any of those keys. -/
theorem resume_eq (f : Channel.Table) {X : Type}
    (go : WireIn → Channel.State → Game (Option X))
    (same : ∀ u t cs, go u {t with calls := cs} = go u t)
    (state : Channel.State) (ss : List Security.Digest) (w : WireIn)
    (calls : List Key) {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let out := Channel.absorb f {state with calls := calls} (ss.flatMap Entry.rootBytes)
    Drift.Table.play f (Raw.program (resume go state ss w)) (Channel.log f l calls) =
      Drift.Table.play f (Raw.program (go w out)) (Channel.log f l out.calls) := by
  unfold resume
  rw [← Wire.receive_reset (go w) (same w) state calls]
  exact Channel.receive_eq f _ {state with calls := calls} _ consistent

end Ironwood.Verifier.Rust.OuterMerkle
