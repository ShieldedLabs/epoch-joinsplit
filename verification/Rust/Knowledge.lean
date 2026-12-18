import Rust.Application

/-! The acceptance event is a successful call to the translated Rust
driver on the submitted bytes. The remaining hypotheses concern the
compiled circuit, the placement and the deterministic contraction. -/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.codec
open Ironwood.Boundary Ironwood.Boundary.Compression
open Ironwood.Boundary.Simulator.Flow EntryCodec
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 6000

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Composition.Layout)
    (d : Seed)

def resume (u : Security.Setup) (x : Security.Public) (a : Recovery.Frame)
    (f : Channel.Table) (s : Channel.State) (used : ℕ) :=
  Front.chain (Front.begin a (binary kernel.dimensions x) (report kernel layout u x a used))
    (Entry.innerGame (Entry.nonce a) (First.pins f s a) (First.state f s a))

private theorem space (f : Channel.Table) (s : Channel.State) (a : Recovery.Frame) :
    (First.state f s a).pending.length ≤ 56 := by
  unfold First.state
  rw [Channel.chunk _ _ _ (by simp [First.drawn,Channel.empty,Entry.fields_eq])]
  simp [First.drawn,Channel.empty,Entry.fields_eq]

attribute [local irreducible] Front.begin Entry.firstGame Channel.receive Channel.absorb
  Raw.program Drift.Table.play Front.chain Pipe.finish

private theorem publicStep (u : Security.Setup) (f : Channel.Table)
    (x : Security.Public) (π : Security.Proof) (a : Recovery.Frame)
    (m : Drift.Log Raw.O) {t : Drift.Log Raw.O}
    (consistent : Sampling.Consistent f m)
    (parsed : Recovery.parse (Entry.words x) π = some a)
    (run : Drift.Table.play f (Raw.program (resume kernel layout u x a f (initial f d x) a.tailBytes.size))
      (Channel.log f m (First.state f (initial f d x) a).calls) = (t,true)) :
    Drift.Table.play f (Raw.program (verifier kernel layout (Channel.seed (bytes d.val)) u x π)) m =
      (t,true) := by
  let seed := Channel.seed (bytes d.val)
  let k := Entry.firstGame (Entry.nonce a) (Entry.fields (Entry.answers a.answers))
  let xs := Entry.publicBytes (Entry.words x)
  let ys := Entry.commitmentBytes a.commitment
  have full := Channel.receive_eq f k (Channel.empty seed) (xs ++ ys) consistent
  have root := Channel.receive_eq f k (initial f d x) ys consistent
  rw [Channel.append] at full
  have same := (full.trans root.symm).trans (First.play f (initial f d x) a consistent)
  unfold verifier Pipe.verifier Machine.verifier Tail.raw
  simp only [parsed]
  unfold Front.game Front.entry Entry.game
  unfold resume at run
  rw [Front.chain_play] at run ⊢
  exact (congrArg (fun z : Drift.Log Raw.O × Entry.Result => Drift.Table.play f (Raw.program
    (Front.begin a (binary kernel.dimensions x)
      (Tail.invoke (Pipe.finish (binary kernel.dimensions) (fun _ => layout)) u x a) z.2)) z.1)
    same).trans run

variable {T : Type} (ev : composition.bridge.CircuitEvaluation T) (key : composition.recovery.Key T)

theorem refines {u : Security.Setup}
    (config : Stage.Configured key.outer) (prepared : MaskRuns.Prepared key.outer.masks)
    (dims : ev.verifier_dimensions key.circuit = ok (21#usize,17#usize,26#usize))
    (place : PadSum.Placed key.layout layout)
    (pairing : CircuitPairing kernel.dimensions ev key.circuit layout.privateAt) :
    Refines (acceptsCall ev key)
      (verifier kernel layout (Channel.seed (bytes key.domain.val))) u := by
  rintro f _ _ calls ⟨b,input,w,rfl,rfl,pub,pass⟩ m consistent
  obtain ⟨r,c,frame,seeded,entry,live,chals,after,vc,mid,deferred,word,last,final,tbl,packed,linear,y,
    start,scalar,bound,innerRun,cross,stages,weights,pack,app,terminal,check,done,rfl⟩ :=
    verified_calls ev key dims (w := w) pass
  let d := key.domain
  have hw := statement kernel.dimensions b
  rw [pub,spec_ok] at hw
  have h := begin_with_oracle f d w _ hw.2 input
  rw [start,spec_ok] at h
  unfold Started at h
  split at h
  · obtain ⟨_,bad⟩ := h
    contradiction
  rename_i a parsed
  obtain ⟨_,_,_,eq,decoded,stored⟩ := h
  cases eq
  obtain ⟨shape,tracked⟩ := First.bind_first f
    (s := initial f d (Statement.bytes b)) (c := ⟨_,_⟩) ⟨stored,rfl⟩ config.entry decoded scalar bound
  obtain ⟨t,out,rep,clean,replay⟩ := InnerReplay.transcript_eq f decoded.inner
    InnerReplay.inner_pow tracked (space _ _ _) (First.pins f (initial f d (Statement.bytes b)) a) innerRun
  let I := binary kernel.dimensions (Statement.bytes b)
  have alg := InnerAlgebraic.bridge_expand_eq I 17#usize (by decide) rep
    (InnerAlgebraic.matches_cts_of_frame decoded.inner)
  obtain ⟨cv,batch,alpha,linked,plan,ready,game⟩ := BridgeProof.crossing f (Front.input a I out t)
    prepared.size alg decoded.inner.x decoded.inner.y decoded.mask decoded.nonce clean cross
  have value := application kernel.dimensions layout ev key.circuit pairing place pub pack linked
    plan (rs := deferred.folds) (h := word) weights app
  have run := Fold.consume kernel layout u (Statement.bytes b) config prepared decoded shape linked
    ready stages weights terminal value check done consistent
  apply publicStep kernel layout d u f _ _ _ _ consistent parsed
  unfold resume
  exact (replay _ _ m consistent).trans ((game _ m consistent).trans run)

theorem knowledge_bound (u : Security.Setup)
    {masks : outer.layout.MaskSchedule}
    (scheduled : outer.layout.MaskSchedule.build = ok masks)
    (built : outer.Key.new masks = ok key.outer)
    (dims : ev.verifier_dimensions key.circuit = ok (21#usize,17#usize,26#usize))
    (place : PadSum.Placed key.layout layout)
    (pairing : CircuitPairing kernel.dimensions ev key.circuit layout.privateAt)
    (q : ℕ) (adv : Security.Game (Security.Public × Security.Proof)) (cap : adv.within q) :
    failure (acceptsCall ev key)
      (extractor kernel layout (Channel.seed (bytes key.domain.val))) u adv ≤
      Security.knowledgeError q := by
  obtain ⟨rfl,config⟩ := Draw.post built (Stage.key masks)
  exact transfer (knowledge kernel layout _ u q)
    (refines kernel layout ev key config (Draw.post scheduled MaskRuns.build) dims place pairing)
    adv cap

end Ironwood.Verifier.Rust
