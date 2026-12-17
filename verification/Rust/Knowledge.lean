import Rust.InnerReplay
import Rust.Wire
import Boundary.Compression.Implementation

/-!
# Production verifier cut at the bridge

The suffix receives the actual values returned by Rust. On success it
reports the trace and final reader. Rust's finish checks exact consumption.
-/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.codec
open Ironwood.Boundary Ironwood.Boundary.RSM2.Compression
open Ironwood.Boundary.Simulator.Flow EntryCodec
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 6000

abbrev Suffix := Channel.Table → Statement.Words → WireReader → Live →
  composition.recovery.Frame → outer.protocol.VerifiedEntry → inner.InnerChals → WireReader → List Security.Key → Prop

def accepts (key : outer.Key) (d : Seed) (suffix : Suffix) : Accepts := fun f x π calls =>
  ∃ b input w r c frame entry live chals after last,
    Statement.bytes b = x ∧ proof input.val = π ∧
    recovery.public_words b = ok w ∧
    composition.recovery.begin_with_oracle (Framing.keyOracle f) d 26#usize w.to_slice
      input 21#usize [] = ok (.Ok (r,c,frame)) ∧
    outer.protocol.Key.bind_first (Framing.keyOracle f) key frame.root frame.answers c =
      ok (.Ok entry,live) ∧
    inner.replay.verify_inner_transcript (First.methods f) 21#usize frame.inner
      composition.recovery.INNER live = ok (.Ok chals,after) ∧
    suffix f w r after frame entry chals last calls ∧ WireReader.finish last = ok (.Ok ())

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

/-- The remaining verifier starts with the Rust challenges and an empty
buffer. Its inputs exclude the game tape and the adversary history. -/
def Corresponds (u : Security.Setup) (suffix : Suffix) : Prop :=
  ∀ f x input w r c frame a entry p chals t out last calls,
    Statement.limbs w = Entry.words x →
    Decoded input a r frame →
    First.Bound a p entry →
    InnerReplay.Represents chals t out →
    InnerDraw.Clean out c →
    suffix f w r c frame entry chals last calls →
    ∃ used, Wire.Aligned last ⟨a.tailBytes,used⟩ ∧
    ∀ m, Sampling.Consistent f m →
      InnerDraw.play f m c (Crossing.game (Front.input a (binary kernel.dimensions x) out t)
        (report kernel layout u x a used p t)) = (Channel.log f m calls,true)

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
    (rest : Corresponds kernel layout u suffix) :
    Refines (accepts key d suffix) (verifier kernel layout (Channel.seed (bytes d.val))) u := by
  rintro f _ _ calls ⟨b,input,w,r,c,frame,entry,live,chals,after,last,rfl,rfl,pub,start,bound,innerRun,pass,done⟩ m consistent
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
  obtain ⟨used,aligned,run⟩ :=
    rest f _ input w _ after _ a entry _ chals t out last calls hw.2 decoded shape rep clean pass
  have complete : used = a.tailBytes.size := (Wire.finish aligned).mp done
  subst used
  apply publicStep kernel layout d u f _ _ _ _ consistent parsed
  unfold resume
  exact (replay _ _ m consistent).trans (run m consistent)

theorem knowledge_bound {u : Security.Setup} {suffix : Suffix}
    {key : outer.Key} (config : First.Parameters key)
    (rest : Corresponds kernel layout u suffix)
    (q : ℕ) (adv : Security.Game (Security.Public × Security.Proof)) (cap : adv.within q) :
    failure (accepts key d suffix) (extractor kernel layout (Channel.seed (bytes d.val))) u adv ≤
      Security.knowledgeError q :=
  transfer (knowledge kernel layout _ u q) (refines kernel layout d config rest) adv cap

end Ironwood.Verifier.Rust
