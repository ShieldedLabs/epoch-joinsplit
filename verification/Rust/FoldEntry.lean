import Rust.Offset
import Rust.Key
import Rust.StageLink

/-! The actual first bindings and bridge outputs initialize the first
stage. In particular, the public term is fixed before the folds. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Composition Ironwood.Inner
open Ironwood.Boundary Simulator Simulator.Flow
open Drift Folding
open EntryCodec (Live)
set_option maxHeartbeats 1050000
set_option maxRecDepth 6900

theorem zip {k m n : ℕ} (p : Fin k → Binary.Point F128 m n) (y : Fin k → F128)
    (v : Buffer) (ps : List Anchors.Values)
    (coords : ps.map alloc.vec.Vec.val = List.ofFn (fun i => Wire.coordinates (p i)))
    (eq : v.val = List.zipWith outer.probes.Evaluation.mk ps (List.ofFn y)) :
    All v.slice (fun i => ⟨p i,y i⟩) := by
  have len : ps.length = k := by
    simpa only [List.length_map,List.length_ofFn] using congrArg List.length coords
  change v.slice.val = _ at eq
  refine ⟨by simp [eq,len],?_⟩
  intro i
  have atI := congrArg (fun xs => xs[i.val]?) coords
  simp only [List.getElem?_map,List.getElem?_eq_getElem (by omega : i.val < ps.length),
    List.getElem?_ofFn,dite_eq_left i.isLt,Option.map_some,Option.some.injEq] at atI
  rw [eq,List.getElem?_eq_getElem (by simp [len]),List.getElem_zipWith,List.getElem_ofFn]
  exact ⟨_,rfl,atI,rfl⟩

theorem firstReady (circ : Security.Public → Circuit) (layout : Security.Public → Layout)
    (q : Security.Public) {a p entry} (bound : First.Bound a p entry)
    {vc batch alpha t masks} (cross : BridgeProof.Represents 17#usize t masks vc batch alpha)
    {d : Deferred} (new : Deferred.new vc.target = ok d) :
    Ready (publicTerm (layout q) (circ q) batch) d entry.anchors Outer.First.shape.depth
      (Pipe.initial circ layout q (Simulator.pin p a.answers) batch alpha) := by
  obtain ⟨base,folds,_,_⟩ := Draw.post new (init vc.target)
  refine ⟨?_,?_⟩
  · change d.target = (Layout.claim (layout q) (circ q) batch alpha).target +
      (∑ i : Fin 0, _) + _
    rw [Fintype.sum_empty,add_zero,base,cross.target,offset,
      correction,folds,List.prod_nil,mul_one,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · obtain ⟨ps,coords,eq⟩ := bound.2
    exact zip p (fun i => Recovery.value (a.answers i)) entry.anchors ps coords eq

/-- A later entry reads its root and all anchors from the proof. The
successor game exposes the answer read to its continuation, while Rust
has already absorbed those answers into the live channel. -/
theorem successor {s : Outer.Schedule} {code : outer.encoder.Encoder} {k fmt}
    (param : Stage.Descriptor code s k fmt) (lim : Limits s.shape)
    {r w} (aligned : Wire.Aligned origin r w) (f : Channel.Table)
    {c : Live} {cv : Security.Digest} (start : Framing.Stored (Channel.empty cv) c.channel)
    {root r₁ r₂ ys e after}
    (read : codec.WireReader.read_digest r = ok (.Ok root,r₁))
    (take : outer.exchange.take_fields r₁ code.shape.anchors = ok (.Ok ys,r₂))
    (run : outer.protocol.VerifiedEntry.bind (Framing.keyOracle f) root ys c code.shape =
      ok (.Ok e,after)) :
    ∃ (d : Security.Digest) (v u : WireIn) (p : Outer.Pins F128 s.shape)
        (y : Fin s.shape.anchors → F128) (prior : List Security.Key),
      v.take s.shape.anchors = some (y,u) ∧ Wire.Aligned origin r₂ u ∧
      All e.anchors.slice (fun i => ⟨p i,y i⟩) ∧
      Wire.Following prior (Channel.absorb f (Channel.empty d) (Entry.fields (List.ofFn y))) after ∧
      ∀ {X : Type} (go : Security.Digest → Security.Digest → WireIn → Outer.Pins F128 s.shape →
          Security.Game (Option X)) l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (Successor.game s.shape cv w go)) (Channel.log f l c.oracle) =
        Drift.Table.play f (Raw.program (go (OuterMerkle.toDigest e.root) d v p)) (Channel.log f l prior) := by
  obtain ⟨a,v,wire,bytes,move⟩ := Wire.digest aligned read
  have fields := Wire.take_fields move _ take
  rw [param.anchors] at fields
  obtain ⟨y,u,parse,data,advance⟩ := fields
  unfold outer.protocol.VerifiedEntry.bind at run
  obtain ⟨_,_,run⟩ := Draw.bind_eq_ok run
  obtain ⟨ch,obs,run⟩ := Draw.bind_eq_ok run
  have initial : First.Tracks (Channel.empty cv c.oracle) c :=
    ⟨⟨start.bound,start.cv,start.len,start.data⟩,rfl⟩
  have seen := Draw.post obs (First.root f initial root)
  have enc : Framing.bytes root.val = Entry.rootBytes a := bytes
  rw [enc,Channel.chunk _ _ _ (by simp [Channel.empty,Successor.small])] at seen
  obtain ⟨dim,h,run⟩ := Draw.bind_eq_ok run
  have size := Draw.post h (First.dimension _ _ param.dimension (by rw [param.depth]; exact lim.dimension))
  rw [param.depth,Nat.add_comm] at size
  obtain ⟨⟨res,live⟩,ask,run⟩ := Draw.bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  rename_i ps
  have sample := Wire.sample f seen _ _ _ _ size ask
  rw [param.anchors] at sample
  obtain ⟨d,p,coords,kept,play⟩ := sample
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨out,absorb,run⟩ := Draw.bind_eq_ok run
  obtain ⟨values,pack,run⟩ := Draw.bind_eq_ok run
  cases Result.ok_injective run
  have length := congrArg List.length coords
  simp only [List.length_map,List.length_ofFn] at length
  have eq := Draw.post pack (Anchors.evaluations ps ys (by simp [data,length]))
  rw [data] at eq
  have fresh : Wire.Following live.oracle (Channel.empty d) live :=
    ⟨⟨kept.bound,kept.cv,kept.len,kept.data⟩,(List.append_nil _).symm⟩
  have final := Draw.post absorb (First.observe f (Wire.following_iff.mp fresh) ys.deref)
  have val : ys.deref.val = ys.val := by simp [alloc.vec.Vec.deref]
  rw [val,data,Wire.absorb_prepend] at final
  refine ⟨d,v,u,p,y,live.oracle,parse,advance,zip _ _ _ _ coords eq,
    Wire.following_iff.mpr final,?_⟩
  intro X go l ok
  simp only [Successor.game,wire,OuterMerkle.toDigest_of_rootBytes root a bytes]
  exact play (go a · v ·) l ok

end Ironwood.Verifier.Rust.Fold
