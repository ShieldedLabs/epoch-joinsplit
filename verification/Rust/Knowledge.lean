import Rust.Crossing
import Rust.Wire
import Rust.Masks
import Rust.Key
import Boundary.Compression.Implementation

/-!
# Production verifier cut at the outer stages

The suffix receives the actual values returned by Rust. On success it
reports the trace and final reader. Rust's finish checks exact consumption.
-/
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

abbrev Suffix := Channel.Table → Statement.Words → WireReader → Live →
  outer.protocol.VerifiedEntry → composition.bridge.VerifiedCrossing →
  WireReader → List Security.Key → Prop

def accepts (key : outer.Key) (d : Seed) (suffix : Suffix) : Accepts := fun f x π calls =>
  ∃ b input w r c frame entry live chals after vc mid last,
    Statement.bytes b = x ∧ proof input.val = π ∧
    recovery.public_words b = ok w ∧
    composition.recovery.begin_with_oracle (Framing.keyOracle f) d 26#usize w.to_slice
      input 21#usize [] = ok (.Ok (r,c,frame)) ∧
    outer.protocol.Key.bind_first (Framing.keyOracle f) key frame.root frame.answers c =
      ok (.Ok entry,live) ∧
    inner.replay.verify_inner_transcript (First.methods f) 21#usize frame.inner
      composition.recovery.INNER live = ok (.Ok chals,after) ∧
    composition.bridge.verify_crossing (First.methods f) 17#usize key.masks chals
      frame.inner.cts frame.responses frame.mask after = ok (.Ok vc,mid) ∧
    suffix f w r mid entry vc last calls ∧ WireReader.finish last = ok (.Ok ())

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Composition.Layout)
    (d : Seed)

def report (u : Security.Setup) (x : Security.Public) (a : Recovery.Frame)
    (used : ℕ) : Front.End := fun p _ cv batch alpha =>
  Front.chain (Tail.consume used)
    (Pipe.finish (binary kernel.dimensions) (fun _ => layout) u
      ⟨x,a.root,Simulator.pin p a.answers,cv,batch,alpha,a.tailBytes⟩)

def resume (u : Security.Setup) (x : Security.Public) (a : Recovery.Frame)
    (f : Channel.Table) (s : Channel.State) (used : ℕ) :=
  Front.chain (Front.begin a (binary kernel.dimensions x) (report kernel layout u x a used))
    (Entry.innerGame (Entry.nonce a) (First.pins f s a) (First.state f s a))

/-- The remaining verifier receives the translated bridge output and
reader. Neither the mathematical tape nor the game history is an input. -/
def Corresponds (key : outer.Key) (u : Security.Setup) (suffix : Suffix) : Prop :=
  ∀ f x input w r c frame a entry p vc t cv b alpha last calls,
    Statement.limbs w = Entry.words x →
    Decoded input a r frame →
    First.Bound a p entry →
    BridgeProof.Represents 17#usize t key.masks vc b alpha →
    b.response.plan = t.plan (binary kernel.dimensions x) (Tagged.pads a) →
    InnerDraw.Clean cv c →
    suffix f w r c entry vc last calls →
    ∃ used, Wire.Aligned a.tailBytes last ⟨a.tailBytes,used⟩ ∧
    ∀ m, Sampling.Consistent f m →
      InnerDraw.play f m c (report kernel layout u x a used p t cv b alpha) =
        (Channel.log f m calls,true)

private theorem space (f : Channel.Table) (s : Channel.State) (a : Recovery.Frame) :
    (First.state f s a).pending.length ≤ 56 := by
  unfold First.state
  rw [Channel.chunk _ _ _ (by simp [First.drawn,Channel.empty,Entry.fields_eq])]
  simp [First.drawn,Channel.empty,Entry.fields_eq]

attribute [local irreducible] Front.begin Entry.firstGame Channel.receive Channel.absorb
  Raw.program Table.play Front.chain Pipe.finish

private theorem publicStep (u : Security.Setup) (f : Channel.Table)
    (x : Security.Public) (π : Security.Proof) (a : Recovery.Frame)
    (m : DriftLab.Log Raw.O) {t : DriftLab.Log Raw.O}
    (consistent : Sampling.Consistent f m)
    (parsed : Recovery.parse (Entry.words x) π = some a)
    (run : Table.play f (Raw.program (resume kernel layout u x a f (initial f d x) a.tailBytes.size))
      (Channel.log f m (First.state f (initial f d x) a).calls) = (t,true)) :
    Table.play f (Raw.program (verifier kernel layout (Channel.seed (bytes d.val)) u x π)) m =
      (t,true) := by
  let seed := Channel.seed (bytes d.val)
  let k := Entry.firstGame (Entry.nonce a) (Entry.fields (Entry.answers a.answers))
  let xs := Entry.publicBytes (Entry.words x)
  let ys := Entry.rootBytes a.root
  have full := Channel.receive_eq f k (Channel.empty seed) (xs ++ ys) consistent
  have root := Channel.receive_eq f k (initial f d x) ys consistent
  rw [Channel.append] at full
  have same := (full.trans root.symm).trans (First.play f (initial f d x) a consistent)
  unfold verifier Pipe.verifier Machine.verifier Tail.raw
  simp only [parsed]
  unfold Front.game Front.entry Entry.game
  unfold resume at run
  rw [Front.chain_play] at run ⊢
  exact (congrArg (fun z : DriftLab.Log Raw.O × Entry.Result => Table.play f (Raw.program
    (Front.begin a (binary kernel.dimensions x)
      (Tail.invoke (Pipe.finish (binary kernel.dimensions) (fun _ => layout)) u x a) z.2)) z.1)
    same).trans run

theorem refines {u : Security.Setup} {suffix : Suffix}
    {key : outer.Key} (config : First.Parameters key)
    (count : key.masks.total_masks.val = 2696)
    (rest : Corresponds kernel layout key u suffix) :
    Refines (accepts key d suffix) (verifier kernel layout (Channel.seed (bytes d.val))) u := by
  rintro f _ _ calls ⟨b,input,w,r,c,frame,entry,live,chals,after,vc,mid,last,
    rfl,rfl,pub,start,bound,innerRun,cross,pass,done⟩ m consistent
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
    (s := initial f d (Statement.bytes b)) (c := ⟨_,_⟩) ⟨stored,rfl⟩ config decoded bound
  obtain ⟨t,out,rep,clean,replay⟩ := InnerReplay.transcript_eq f decoded.inner
    InnerReplay.inner_pow tracked (space _ _ _) (First.pins f (initial f d (Statement.bytes b)) a) innerRun
  let I := binary kernel.dimensions (Statement.bytes b)
  have alg := InnerAlgebraic.bridge_expand_eq I 17#usize (by decide) rep
    (InnerAlgebraic.matches_cts_of_frame decoded.inner)
  obtain ⟨cv,batch,alpha,linked,plan,ready,game⟩ := BridgeProof.crossing f (Front.input a I out t)
    count alg decoded.inner.x decoded.inner.y decoded.mask decoded.nonce clean cross
  obtain ⟨used,aligned,run⟩ :=
    rest f _ input w _ mid _ a entry _ vc t cv batch alpha last calls hw.2 decoded
      shape linked plan ready pass
  have complete : used = a.tailBytes.size := (Wire.finish aligned).mp done
  subst used
  apply publicStep kernel layout d u f _ _ _ _ consistent parsed
  unfold resume
  exact (replay _ _ m consistent).trans ((game _ m consistent).trans (run m consistent))

theorem knowledge_bound {u : Security.Setup} {suffix : Suffix}
    {masks : outer.layout.MaskSchedule} {key : outer.Key}
    (scheduled : outer.layout.MaskSchedule.build = ok masks)
    (built : outer.Key.new masks = ok key)
    (rest : Corresponds kernel layout key u suffix)
    (q : ℕ) (adv : Security.Game (Security.Public × Security.Proof)) (cap : adv.within q) :
    failure (accepts key d suffix) (extractor kernel layout (Channel.seed (bytes d.val))) u adv ≤
      Security.knowledgeError q := by
  have count := (Draw.post scheduled MaskRuns.build).size
  obtain ⟨rfl,config⟩ := Draw.post built (Stage.key masks)
  exact transfer (knowledge kernel layout _ u q)
    (refines kernel layout d config.entry count rest) adv cap

end Ironwood.Verifier.Rust
