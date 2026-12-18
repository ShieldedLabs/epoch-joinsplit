import Rust.Authentication
import Rust.OuterFields

/-! Replay the two production calls on either side of the opening boundary.
The transcript holds the packed lanes while the Merkle walk extends the
oracle history. Sibling absorption starts at that extended history. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.codec
open Drift Binary
open Ironwood.Security (Key)
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem fronts {s : Outer.Schedule} (f : Channel.Table)
    {r w} (aligned : Wire.Aligned origin r w) {state : Channel.State} {c : Live}
    (tracked : First.Tracks state c) (k : Usize)
    (len : k.val = s.queries * Opening.stride s)
    {sent : alloc.vec.Vec F128} {mid : WireReader} {after : Live}
    (read : outer.exchange.read_and_observe_fields (First.methods f) r c k =
      ok (.Ok sent,mid,after)) :
    ∃ xs : Opening.Fronts s, ∃ u, w.take (s.queries * Opening.stride s) = some (xs,u) ∧
      sent.val = List.ofFn xs ∧ Wire.Aligned origin mid u ∧
      First.Tracks (Channel.absorb f state (Entry.fields (List.ofFn xs))) after := by
  have h := Wire.receive aligned f tracked k read
  rw [len] at h
  exact h

theorem opening (f : Channel.Table) {s : Outer.Schedule}
    (stage_id : U16) {n : ℕ} (width : 2 ^ s.shape.depth = n * 4)
    (positive : 1 ≤ n) (fits : 2 ^ s.shape.depth ≤ 32) (log : s.logN ≤ 48)
    (levels : Usize) (height : levels.val = s.logN)
    (path : Path F128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (ids : Fin s.queries → Usize)
    (positions : Slice Usize) (indexed : ∀ j, (ids j).val = (pos j).val)
    (order : positions.val = List.ofFn ids)
    (y : Fin s.queries → F128) (values folds : Slice F128)
    (points : values.val = List.ofFn y) (coins : folds.val = Verifier.Leaf.draws path)
    (root : Wire.Digest) {r w} (aligned : Wire.Aligned origin r w)
    {state : Channel.State} {c : Live} (tracked : First.Tracks state c)
    (k : Usize) (len : k.val = s.queries * Opening.stride s) (cap : k.val < Usize.max)
    {sent : alloc.vec.Vec F128} {mid last : WireReader} {after : Live}
    {siblings : Slice Wire.Digest} {calls : List Key}
    (read : outer.exchange.read_and_observe_fields (First.methods f) r c k =
      ok (.Ok sent,mid,after))
    (auth : outer.opening.authenticate (Framing.keyOracle f) mid after.oracle stage_id levels
      folds positions values sent.deref root = ok (some siblings,last,calls))
    {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let fmt := Commitment.LaneCodec.layout stage_id.bv s.shape.depth n width
    let ss := siblings.val.map toDigest
    ∃ t v, Wire.Aligned origin last v ∧ Framing.Stored t after.channel ∧
      ss.length = Opening.siblings pos ∧
      ∀ {X : Type} (next : Opening.Continue X),
        Drift.Table.play f (Raw.program (Opening.authenticate fmt (toDigest root) path pos y state w next))
          (Channel.log f l state.calls) =
        Drift.Table.play f (Raw.program (next t ss v)) (Channel.log f l calls) := by
  intro fmt ss
  obtain ⟨xs,u,parse,data,offset,stored⟩ := fronts (s := s) f aligned tracked k len read
  have packed : sent.deref.val = List.ofFn xs := by simpa [alloc.vec.Vec.deref] using data
  have room : sent.deref.val.length < Usize.max := by rw [packed,List.length_ofFn,← len]; exact cap
  obtain ⟨digests,size,advance,batch⟩ := Draw.post auth
    (authenticate_eq f stage_id width positive (by omega) fits log path pos ids indexed y xs
      folds positions values sent.deref coins order points packed room levels height root offset
      after.oracle consistent) siblings rfl
  dsimp only at digests advance batch
  refine ⟨_,_,advance,stored.1,by rw [show ss = _ from digests,size],?_⟩
  intro X next
  rw [Opening.authenticate,parse]
  dsimp only
  rw [Channel.receive_eq f _ _ _ consistent,Front.chain_play,← stored.2,batch]
  dsimp only [Opening.check]
  rw [ite_eq_left rfl,show ss = _ from digests]

end Ironwood.Verifier.Rust.OuterMerkle
