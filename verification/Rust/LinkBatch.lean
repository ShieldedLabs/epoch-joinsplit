import Rust.FoldEntry

/-! Exit probes precede the sampled positions in the link draw.
The running claim is carried across the change in word shape. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Drift Folding
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Ironwood.Outer (Schedule)
set_option maxHeartbeats 900000
set_option maxRecDepth 6700

variable {s : Schedule} {x : State F128 s.shape 0}

def pendingAt {s : Shape} (x : State F128 s 0) := Fin.append x.anchors x.fresh

theorem Exit.all {s : Shape} {x : State F128 s 0} {pending : Buffer}
    (exit : Exit pending x) : All pending.slice (pendingAt x) := by
  obtain ⟨b,c,eq,hb,hc⟩ := exit
  change pending.slice.val = _ at eq
  refine ⟨by rw [eq,List.length_append,hb.1,hc.1],?_⟩
  intro i
  rw [eq]
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.val_castAdd,List.getElem?_append_left (by rw [hb.1]; exact i.isLt),
      pendingAt,Fin.append_left]
    exact hb.2 i
  | right j =>
    rw [Fin.val_natAdd,List.getElem?_append_right (by rw [hb.1]; omega)]
    rw [hb.1,Nat.add_sub_cancel_left,pendingAt,Fin.append_right]
    exact hc.2 j

def probeWeights (a : Outer.Link.Index x s.queries → F128) :=
  Fin.append (fun i => a (.inl i)) (fun j => a (.inr (.inl j)))

def queryWeights (a : Outer.Link.Index x s.queries → F128) :=
  fun j => a (.inr (.inr j))

theorem splitFields (a : Outer.Link.Index x s.queries → F128) :
    Stage.weightFields (s := s) x a =
      List.ofFn (probeWeights (s := s) a) ++ List.ofFn (queryWeights (s := s) a) := by
  unfold Stage.weightFields probeWeights queryWeights
  rw [List.ofFn_add,List.append_assoc]
  have left (i : Fin s.shape.anchors) :
      Fin.append (fun i => a (.inl i)) (fun j => a (.inr (.inl j)))
        (Fin.castLE (Nat.le_add_right _ x.count) i) = a (.inl i) :=
    Fin.append_left _ _ i
  simp only [left,Fin.append_right]

theorem linkTarget {b : Shape} {K : Type}
    (L : Outer.Link F128 s.Position K s.shape b s.queries)
    (pos : Fin s.queries ↪ s.Position) (v : Fin s.queries → F128)
    (a : Outer.Link.Index x s.queries → F128) :
    ((Outer.Link.batchAt (b := b) L.old.encode L.layout x pos v).mix a).claim.target =
      (x.ordinary.batch (pendingAt x) (probeWeights (s := s) a)).target +
      ∑ i, queryWeights (s := s) a i * v i := by
  simp only [Outer.Equation.claim,Outer.Batch.mix,Outer.Link.Index,Fintype.sum_sum_type,
    Outer.Link.batchAt,Binary.Sum.batch,Fin.sum_univ_add,pendingAt,probeWeights,
    Fin.append_left,Fin.append_right,queryWeights,add_assoc]

private theorem dot (v w : Fin s.queries → F128) {a b : Slice F128}
    (left : a.val = List.ofFn v) (right : b.val = List.ofFn w) :
    field.gf128.dot a b ⦃ z => z = ∑ j, w j * v j ⦄ := by
  apply spec_mono (Native.dot_eq a b (by simp [left,right]))
  intro z eq
  rw [eq,left,right,← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn,mul_comm]

/-- The retained link points at the suffix of the original draw.
The depth is measured before any challenges from the successor. -/
theorem combine {b : Shape} {K : Type}
    (L : Outer.Link F128 s.Position K s.shape b s.queries)
    (pos : Fin s.queries ↪ s.Position) (v : Fin s.queries → F128)
    (a : Outer.Link.Index x s.queries → F128)
    {d : Deferred} {pending : Buffer} {ids : Stage.Indices} {values : Slice F128}
    {weights : Stage.Values} {off : F128}
    (exit : Exit pending x) (target : d.target = x.ordinary.target + correction off d)
    (items : values.val = List.ofFn v) (fields : weights.val = Stage.weightFields (s := s) x a)
    (fit : d.probes.val.length + (s.shape.anchors + x.count) ≤ Usize.max)
    (room : d.links.val.length < Usize.max) :
    d.combine pending ids values weights ⦃ out =>
      out.target = ((Outer.Link.batchAt (b := b) L.old.encode L.layout x pos v).mix a).claim.target +
        correction off out ∧
      out.folds = d.folds ∧
      out.probes.val = d.probes.val ++ pending.val.zip (List.ofFn (probeWeights (s := s) a)) ∧
      out.links.val = d.links.val ++ [⟨ids,weights,pending.len,d.folds.len⟩] ∧
      weights.val.drop pending.len.val = List.ofFn (queryWeights (s := s) a) ⦄ := by
  let probes := probeWeights (s := s) a
  let queries := queryWeights (s := s) a
  have split : weights.val = List.ofFn probes ++ List.ofFn queries :=
    fields.trans (splitFields a)
  have len : pending.len.val = (List.ofFn probes).length := by
    rw [List.length_ofFn]
    exact exit.all.1
  have size : pending.len.val ≤ weights.val.length := by
    rw [split,List.length_append,len]; omega
  have suffix : weights.val.drop pending.len.val = List.ofFn queries := by
    rw [split,len,List.drop_left]
  unfold Deferred.combine
  apply spec_bind (alloc.vec.Vec.index_RangeTo_spec weights ⟨pending.len⟩ size)
  rintro ws ⟨get,_⟩
  have data : ws.val = List.ofFn probes := by
    change ws.val = List.slice 0 pending.len.val weights.val at get
    rw [get,List.slice,split,len]
    simp
  let initial := { x.ordinary with target := d.target }
  apply spec_bind (mix d initial pending ws (pendingAt x) probes rfl exit.all data fit)
  rintro mid ⟨eq,folds,links,added⟩
  apply spec_bind (alloc.vec.Vec.index_RangeFrom_spec weights ⟨pending.len⟩ size)
  rintro qs ⟨get,_⟩
  apply spec_bind (dot (s := s) v queries items (get.trans suffix))
  rintro z rfl
  rw [Native.xor_eq,bind_ok]
  apply spec_bind (alloc.vec.Vec.push_spec mid.links _ (links.symm ▸ room))
  intro saved hs
  apply (spec_ok _).mpr
  rw [data] at added
  refine ⟨?_,folds,added,?_,suffix⟩
  · dsimp only [correction]
    rw [eq,folds,linkTarget]
    simp only [initial,Binary.Sum.batch,target,probes,queries,correction]
    ac_rfl
  · dsimp only
    rw [hs,links,folds]

private theorem ready_start {shape : Shape} {d : Deferred} {off : F128}
    {a : Buffer} {p : Outer.Pins F128 shape} {y : Fin shape.anchors → F128}
    {claim : Binary.Sum F128 shape.m shape.depth}
    (pos : 0 < shape.depth)
    (packed : All a.slice (fun i => ⟨p i,y i⟩))
    (target : d.target = claim.target + correction off d) :
    Ready off d a shape.depth (Folding.start claim p y) := by
  obtain ⟨m,_|n,k,f,w⟩ := shape
  · exact False.elim (Nat.lt_irrefl 0 pos)
  · refine ⟨?_,packed⟩
    change d.target = claim.target + (∑ i : Fin 0, _) + _
    rw [Fintype.sum_empty,add_zero]
    exact target

/-- Both nonterminal transitions bind the successor before authenticating
the previous stage. The translated combination initializes the successor with the
correct target, probe list and retained position weights. -/
theorem handoff {s b : Outer.Schedule} {code next : outer.encoder.Encoder} {j k fmt}
    (old : Stage.Parameters code s j) (param : Stage.Descriptor next b k fmt)
    (lim : Limits b.shape)
    {r w} (aligned : Wire.Aligned origin r w) (f : Channel.Table)
    {c : Live} {cv : Security.Digest} (start : Framing.Stored (Channel.empty cv) c.channel)
    (x : State F128 s.shape 0) {folds : Slice F128} (coins : folds.val = Verifier.Leaf.draws x.path)
    {pending : Buffer} (exit : Exit pending x)
    {d updated : Deferred} {off : F128}
    (target : d.target = x.ordinary.target + correction off d)
    (fit : d.probes.val.length + (s.shape.anchors + x.count) ≤ Usize.max)
    (room : d.links.val.length < Usize.max)
    (depth : 0 < b.shape.depth)
    {K : Type} (L : Outer.Link F128 s.Position K s.shape b.shape s.queries)
    {root r₁ r₂ ys e after prior ids values mid ch count weights last out}
    (read : codec.WireReader.read_digest r = ok (.Ok root,r₁))
    (take : outer.exchange.take_fields r₁ next.shape.anchors = ok (.Ok ys,r₂))
    (bind : outer.protocol.VerifiedEntry.bind (Framing.keyOracle f) root ys c next.shape =
      ok (.Ok e,after))
    (opened : outer.protocol.verify_open_stage (Framing.keyOracle f) r₂ after code prior folds none =
      ok (.Ok (ids,values),mid,ch))
    (size : pending.len + ids.len = ok count)
    (draw : outer.exchange.read_and_draw_bounded (First.methods f) mid ch 13#u32 count
      4#usize 4294967296#u64 = ok (.Ok weights,last,out))
    (mixed : d.combine pending ids values.deref weights = ok updated)
    {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    ∃ (p : Outer.Pins F128 b.shape) (y : Fin b.shape.anchors → F128)
        (pos : Fin s.queries ↪ s.Position) (v : Fin s.queries → F128)
        (a : Outer.Link.Index x s.queries → F128) (digest : Security.Digest) (u : WireIn),
      let claim := ((Outer.Link.batchAt (b := b.shape) L.old.encode L.layout x pos v).mix a).claim
      Ready off updated e.anchors b.shape.depth (Folding.start claim p y) ∧
      updated.folds = d.folds ∧
      updated.probes.val = d.probes.val ++ pending.val.zip (List.ofFn (probeWeights (s := s) a)) ∧
      updated.links.val = d.links.val ++ [⟨ids,weights,pending.len,d.folds.len⟩] ∧
      weights.val.drop pending.len.val = List.ofFn (queryWeights (s := s) a) ∧
      ids.val = List.ofFn (fun j => Positions.index old.small (pos j)) ∧
      values.val = List.ofFn v ∧ weights.val = Stage.weightFields (s := s) x a ∧
      Wire.Aligned origin last u ∧ Framing.Stored (Channel.empty digest) out.channel ∧
      ∀ {X : Type}
          (route : Linkage s b.shape) (go : Linkage.After b.shape X),
        let z := OuterMerkle.toDigest e.root
        Drift.Table.play f (Raw.program (Linkage.game (Stage.layout old) (OuterMerkle.toDigest prior)
          L route x go cv w)) (Channel.log f l c.oracle) =
        Drift.Table.play f (Raw.program ((route.lane (Recovery.familyStamp cv z)).game (go z)
          b.shape.depth digest u (Folding.start claim p y))) (Channel.log f l out.oracle) := by
  obtain ⟨seed,t,v,p,y,history,parse,move,packed,seen,play⟩ :=
    successor param lim aligned f start read take bind
  obtain ⟨pos,data,q,state,order,items,moved,tracked,link⟩ :=
    Stage.link old f move (b := b.shape) y seed seen x coins opened ok
  have len : count.val = s.shape.anchors + (x.count + s.queries) := by
    obtain ⟨left,right,eq,hl,hr⟩ := exit
    have h := UScalar.add_equiv pending.len ids.len
    rw [size] at h
    -- The two pending slices are exactly the anchors and last probes.
    rw [h.2.1]
    change pending.val.length + ids.val.length = _
    rw [eq,List.length_append,hl.1,hr.1,order,List.length_ofFn,Nat.add_assoc]
  obtain ⟨u,bound,a,done,kept,fields,close⟩ :=
    Stage.drawWeights f moved tracked x count len draw
  have vs : values.deref.val = List.ofFn data := by
    simpa only [alloc.vec.Vec.deref,Slice.from_val] using items
  obtain ⟨eq,keep,probes,links,suffix⟩ := Draw.post mixed
    (combine L pos data a.2 exit target vs fields fit room)
  refine ⟨p,y,pos,data,a.2,bound,u,ready_start depth packed eq,keep,probes,links,suffix,
    order,items,fields,done,
    ⟨kept.bound,kept.cv,kept.len,kept.data⟩,?_⟩
  intro X route go z
  let next := (route.lane (Recovery.familyStamp cv z)).game (go z) b.shape.depth
  let resume : Linkage.Resume b.shape X := fun v c m => next c v (Folding.start m p y)
  unfold Linkage.game
  rw [play _ l ok]
  simp only [Linkage.reserve,parse]
  refine (link L resume).trans ?_
  have h := close (fun v d a => resume v d
    ((Outer.Link.batchAt (b := b.shape) L.old.encode L.layout x pos data).mix a.2).claim) l ok
  rw [tracked.2]
  exact h

end Ironwood.Verifier.Rust.Fold
