import Rust.Solve
import Rust.Transition
import Rust.StageLast

/-! The final reduction reads just the tail. The solver supplies
the word used in the last Merkle check, with no independent input. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator Simulator.Flow Ironwood.Outer
open EntryCodec (Live)
open Drift Folding
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 6400

theorem disclose {code : outer.encoder.Encoder}
    (p : Stage.Descriptor code Third.schedule 8 Commitment.LaneCodec.third)
    (table : Native.Table Third.shape.m Third.schedule.logN code.domain)
    {off : F128} {d out : Deferred} {r w} (aligned : Wire.Aligned origin r w) (f : Channel.Table)
    {c : Live} {cv : Security.Digest} (start : Framing.Stored (Channel.empty cv) c.channel)
    {e : outer.protocol.VerifiedEntry} {last after} {word : Stage.Values}
    (x : State F128 Third.shape Third.shape.depth) (path : x.path = .start)
    (ready : Ready off d e.anchors Third.shape.depth x)
    (room : d.folds.val.length + Third.shape.depth ≤ Usize.max)
    (fit : d.probes.val.length + 5*Third.shape.depth ≤ Usize.max)
    (run : outer.protocol.Deferred.disclose (Framing.keyOracle f) d r c code e =
      ok (.Ok word,out,last,after))
    {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    ∃ (z : Terminal.Exit F128) (h : Last.Column), ∃ u t,
      Chain off out z Third.shape.depth x d ∧ out.target = z.ordinary.target + correction off out ∧
      out.folds.val = d.folds.val ++ Verifier.Leaf.draws z.path ∧ out.links = d.links ∧
      word.val = List.ofFn (h Fin.elim0 ∘ (Drift.Coding.index 7).symm) ∧
      Wire.Aligned origin last u ∧ First.Tracks t after ∧
      ∀ {D X : Type} {O : D → Type} (lane : Lane Third.shape O) (finish : Terminal.Exit F128 → Last.End X),
        Drift.Table.play f (Raw.program (lane.game (fun v w y => Last.game (Format.vector 96)
          y (OuterMerkle.toDigest e.root) (finish y) v w) Third.shape.depth cv w x))
          (Channel.log f l c.oracle) =
        (Channel.log f l after.oracle,if z.ordinary.holds h then some (finish z u h) else none) := by
  obtain ⟨reader,live,pending,len,tail,mid,ch,folds,ids,values,
    fold,size,read,solve,slice,opened⟩ := Stage.disclosure run
  obtain ⟨z,seed,j,target,exit,seen,keep,_,chain,move,stored,play⟩ :=
    reduce p thirdLimits x ready room fit aligned start path fold
  have count : z.count = 5 := chain.count (by decide)
  have qty : pending.len = 32#usize := by
    apply UScalar.eq_of_val_eq
    change pending.slice.val.length = 32
    rw [exit.all.1,count]; rfl
  rw [qty] at size
  have dim : len = 96#usize := by
    apply UScalar.eq_of_val_eq
    rw [(Draw.post size (UScalar.sub_spec (by scalar_tac))).1]; rfl
  subst len
  have initial : Wire.Following live.oracle (Channel.empty seed) live :=
    ⟨stored,(List.append_nil _).symm⟩
  obtain ⟨v,m,take,data,aligned',tracked⟩ := Wire.following_fields move f initial _ read
  have sent : tail.deref.val = List.ofFn v := by simp only [alloc.vec.Vec.deref,Slice.from_val,data]
  obtain ⟨h,recovers,packed⟩ := Gauss.reconstruct exit count sent solve
  have wordData : word.deref.val = List.ofFn (h Fin.elim0 ∘ (Drift.Coding.index 7).symm) := by
    simp only [alloc.vec.Vec.deref,Slice.from_val,packed]
  rw [← Format.vector_bytes] at tracked
  have coins := stageFolds (x := z) (d := d) seen slice
  obtain ⟨u,t,done,final,auth⟩ := Stage.last p.toParameters table wordData p.codec f aligned'
    (Format.vector 96) v seed tracked z coins opened ok
  refine ⟨z,h,u,t,chain,target,seen,keep,packed,done,final,?_⟩
  intro D X O lane finish
  refine (play lane (fun v w y => Last.game (Format.vector 96)
    y (OuterMerkle.toDigest e.root) (finish y) v w) l ok).trans ?_
  change j.take 96 = some (v,m) at take
  simp only [Last.game,take,recovers]
  exact auth (finish z)

end Ironwood.Verifier.Rust.Fold
