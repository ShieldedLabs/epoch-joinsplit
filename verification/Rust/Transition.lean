import Rust.Stages

/-! A complete translated nonterminal stage, including the change
of dimension and the retained probes needed at terminal evaluation. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Drift Folding
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

theorem Chain.count {s : Shape} {off d out n} {x : State F128 s n} {y}
    (chain : Chain off out y n x d) (pos : 0 < n) : y.count = s.fresh 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    obtain ⟨z,_,_,_,_,_,qty,_,_,_,_,_,tail⟩ := chain
    cases n with
    | zero =>
      obtain ⟨rfl,_⟩ := tail
      exact qty
    | succ => exact ih tail (by omega)

theorem stageFolds {s : Shape} {x : State F128 s 0}
    {d : Deferred} {v : Anchors.Values} {folds}
    (path : v.val = d.folds.val ++ Verifier.Leaf.draws x.path)
    (slice : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F128)
      v ⟨d.folds.len⟩ = ok folds) :
    folds.val = Verifier.Leaf.draws x.path := by
  have bound : d.folds.len.val ≤ v.val.length := by
    change d.folds.val.length ≤ _
    rw [path,List.length_append]; omega
  have read := (Draw.post slice (alloc.vec.Vec.index_RangeFrom_spec v _ bound)).1
  change folds.val = v.val.drop d.folds.val.length at read
  rw [read,path,List.drop_left]

variable {s b : Outer.Schedule} {K : Type}
    (L : Outer.Link F128 s.Position K s.shape b.shape s.queries)

def Carried (off : F128) (x : State F128 s.shape 0) (d out : Deferred)
    (y : State F128 b.shape b.shape.depth) (small : s.logN < 32) :=
  ∃ (p : Outer.Pins F128 b.shape) (answers : Fin b.shape.anchors → F128)
      (pos : Fin s.queries ↪ s.Position) (v : Fin s.queries → F128)
      (a : Outer.Link.Index x s.queries → F128) (pending : Buffer)
      (ids : Stage.Indices) (weights : Stage.Values),
    let claim := ((Outer.Link.batchAt (b := b.shape) L.old.encode L.layout x pos v).mix a).claim
    y = Folding.start claim p answers ∧
    d.target = x.ordinary.target + correction off d ∧ Exit pending x ∧
    out.folds = d.folds ∧
    out.probes.val = d.probes.val ++ pending.val.zip (List.ofFn (probeWeights (s := s) a)) ∧
    out.links.val = d.links.val ++ [⟨ids,weights,pending.len,d.folds.len⟩] ∧
    weights.val.drop pending.len.val = List.ofFn (queryWeights (s := s) a) ∧
    ids.val = List.ofFn (fun j => Positions.index small (pos j))

theorem transition {code next : outer.encoder.Encoder} {j k fmt fmt'}
    (old : Stage.Descriptor code s j fmt) (param : Stage.Descriptor next b k fmt')
    (lims : Limits s.shape) (limb : Limits b.shape) (hs : 0 < s.shape.depth)
    (hb : 0 < b.shape.depth) {off : F128} {d out : Deferred}
    {r w} (aligned : Wire.Aligned origin r w) (f : Channel.Table)
    {c : Live} {cv : Security.Digest} (start : Framing.Stored (Channel.empty cv) c.channel)
    {e entry : outer.protocol.VerifiedEntry} {last after}
    (x : State F128 s.shape s.shape.depth) (path : x.path = .start)
    (ready : Ready off d e.anchors s.shape.depth x)
    (room : d.folds.val.length + s.shape.depth ≤ Usize.max)
    (fit : d.probes.val.length + 5*s.shape.depth + (s.shape.anchors + 5) ≤ Usize.max)
    (links : d.links.val.length < Usize.max)
    (run : outer.protocol.Deferred.transition (Framing.keyOracle f) d r c code next e =
      ok (.Ok entry,out,last,after))
    {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    ∃ (z : State F128 s.shape 0) (m : Deferred) (y : State F128 b.shape b.shape.depth)
        (digest seed : Security.Digest) (u : WireIn),
      Chain off m z s.shape.depth x d ∧ Carried L off z m out y old.small ∧
      out.folds.val = d.folds.val ++ Verifier.Leaf.draws z.path ∧
      out.links.val.length = d.links.val.length + 1 ∧
      out.probes.val.length ≤ d.probes.val.length + 5*s.shape.depth + (s.shape.anchors + 5) ∧
      Ready off out entry.anchors b.shape.depth y ∧ y.path = .start ∧
      Wire.Aligned origin last u ∧ Framing.Stored (Channel.empty digest) after.channel ∧
      ∀ {D X : Type} {O : D → Type} (lane : Lane s.shape O)
          (route : Security.Digest → Linkage s b.shape)
          (go : State F128 s.shape 0 → Linkage.After b.shape X),
        let root := OuterMerkle.toDigest entry.root
        Drift.Table.play f (Raw.program (lane.game (fun v w a =>
          Linkage.game fmt (OuterMerkle.toDigest e.root) L (route v) a (go a) v w)
          s.shape.depth cv w x)) (Channel.log f l c.oracle) =
        Drift.Table.play f (Raw.program (((route seed).lane (Recovery.familyStamp seed root)).game
          (go z root) b.shape.depth digest u y)) (Channel.log f l after.oracle) := by
  obtain ⟨m,reader,live,pending,root,r₁,ys,r₂,bound,folds,ids,values,mid,ch,count,weights,
    fold,read,take,bind,slice,opened,size,draw,mixed⟩ := Stage.transition run
  obtain ⟨z,seed,t,target,exit,seen,keep,le,chain,move,stored,play⟩ :=
    reduce old lims x ready room (by omega) aligned start path fold
  have qty := chain.count hs
  have few : z.count ≤ 5 := qty.trans_le (lims.batch ⟨0,hs⟩)
  have coins := stageFolds (x := z) (d := d) seen slice
  obtain ⟨p,answers,pos,v,a,digest,u,ready',same,added,retained,suffix,order,_,_,done,clean,link⟩ :=
    handoff old.toParameters param limb move f stored z coins exit target (by omega)
      (by rw [keep]; exact links) hb L read take bind opened size draw mixed ok
  let claim := ((Outer.Link.batchAt (b := b.shape) L.old.encode L.layout z pos v).mix a).claim
  refine ⟨z,m,Folding.start claim p answers,digest,seed,u,chain,
    ⟨p,answers,pos,v,a,pending,ids,weights,rfl,target,exit,same,added,retained,suffix,order⟩,
    by rw [same,seen],by rw [retained,keep,List.length_append,List.length_singleton],?_,
    ready',rfl,done,clean,?_⟩
  · obtain ⟨left,right,eq,hl,hr⟩ := exit
    rw [added,List.length_append,List.length_zip,eq,List.length_append,hl.1,hr.1]
    omega
  intro D X O lane route go root
  rw [← old.codec]
  exact (play lane (fun v w a => Linkage.game (Stage.layout old.toParameters)
    (OuterMerkle.toDigest e.root) L (route v) a (go a) v w) l ok).trans (link (route seed) (go z))

end Ironwood.Verifier.Rust.Fold
