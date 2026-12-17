import Rust.First
import Rust.Wire
import Boundary.Compression.Implementation

/-!
# Production verifier cut after first entry binding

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
  composition.recovery.Frame → outer.protocol.VerifiedEntry → WireReader → List Security.Key → Prop

def accepts (key : outer.Key) (d : Seed) (suffix : Suffix) : Accepts := fun f x π calls =>
  ∃ b input w r c frame entry live last,
    Statement.bytes b = x ∧ proof input.val = π ∧
    recovery.public_words b = ok w ∧
    composition.recovery.begin_with_oracle (Framing.keyOracle f) d 26#usize w.to_slice
      input 21#usize [] = ok (.Ok (r,c,frame)) ∧
    outer.protocol.Key.bind_first (Framing.keyOracle f) key frame.root frame.answers c =
      ok (.Ok entry,live) ∧
    suffix f w r live frame entry last calls ∧ WireReader.finish last = ok (.Ok ())

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Composition.Layout)
    (d : Seed)

def resume (u : Security.Setup) (x : Security.Public) (a : Recovery.Frame)
    (f : Channel.Table) (s : Channel.State) (used : ℕ) :=
  let tail := Pipe.finish (binary kernel.dimensions) (fun _ => layout)
  let report : Front.End := fun p _ cv batch alpha =>
    Front.chain (Tail.consume used)
      (tail u ⟨x,a.root,Simulator.pin p a.answers,cv,batch,alpha,a.tailBytes⟩)
  Front.chain (Front.begin a (binary kernel.dimensions x) report)
    (Entry.innerGame (Entry.nonce a) (First.pins f s a) (First.state f s a))

/-- Remaining proof obligation, starting with the pending pair of anchor answers.
The suffix gets neither the adversary history nor the mathematical parser. -/
def Corresponds (u : Security.Setup) (suffix : Suffix) : Prop :=
  ∀ f x input w r c frame a entry last calls,
    Statement.limbs w = Entry.words x →
    Decoded input a r frame →
    First.Bound a (First.pins f (initial f d x) a) entry →
    First.Tracks (First.state f (initial f d x) a) c →
    suffix f w r c frame entry last calls →
    ∃ used, Wire.Aligned last ⟨a.tailBytes,used⟩ ∧
    ∀ m, Sampling.Consistent f m →
      Table.play f (Raw.program (resume kernel layout u x a f (initial f d x) used))
        (Channel.log f m (First.state f (initial f d x) a).calls) = (Channel.log f m calls,true)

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
    (rest : Corresponds kernel layout d u suffix) :
    Refines (accepts key d suffix) (verifier kernel layout (Channel.seed (bytes d.val))) u := by
  rintro f _ _ calls ⟨b,input,w,r,c,frame,entry,live,last,rfl,rfl,pub,start,bound,pass,done⟩ m consistent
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
  obtain ⟨used,aligned,run⟩ :=
    rest f _ input w _ live _ a entry last calls hw.2 decoded shape tracked pass
  have complete : used = a.tailBytes.size := (Wire.finish aligned).mp done
  subst used
  exact publicStep kernel layout d u f _ _ _ _ consistent parsed (run m consistent)

theorem knowledge_bound {u : Security.Setup} {suffix : Suffix}
    {key : outer.Key} (config : First.Parameters key)
    (rest : Corresponds kernel layout d u suffix)
    (q : ℕ) (adv : Security.Game (Security.Public × Security.Proof)) (cap : adv.within q) :
    failure (accepts key d suffix) (extractor kernel layout (Channel.seed (bytes d.val))) u adv ≤
      Security.knowledgeError q :=
  transfer (knowledge kernel layout _ u q) (refines kernel layout d config rest) adv cap

end Ironwood.Verifier.Rust
