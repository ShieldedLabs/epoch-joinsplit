import Rust.Begin
import Rust.Wire
import Boundary.Compression.Implementation

/-!
# Production verifier cut after public absorption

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
  composition.recovery.Frame → WireReader → List Security.Key → Prop

def accepts (d : Seed) (suffix : Suffix) : Accepts := fun f x π calls =>
  ∃ b input w r c frame last,
    Statement.bytes b = x ∧ proof input.val = π ∧
    recovery.public_words b = ok w ∧
    composition.recovery.begin_with_oracle (Framing.keyOracle f) d 26#usize w.to_slice
      input 21#usize [] = ok (.Ok (r,c,frame)) ∧
    suffix f w r c frame last calls ∧ WireReader.finish last = ok (.Ok ())

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Composition.Layout)
    (d : Seed)

def resume (u : Security.Setup) (x : Security.Public) (a : Recovery.Frame)
    (s : Channel.State) (used : ℕ) :=
  let tail := Pipe.finish (binary kernel.dimensions) (fun _ => layout)
  let report : Front.End := fun p _ cv batch alpha =>
    Front.chain (Tail.consume used)
      (tail u ⟨x,a.root,Simulator.pin p a.answers,cv,batch,alpha,a.tailBytes⟩)
  Front.chain (Front.begin a (binary kernel.dimensions x) report)
    (Channel.receive (Entry.firstGame (Entry.nonce a) (Entry.fields (Entry.answers a.answers)))
      s (Entry.rootBytes a.root))

/-- Remaining proof obligation, starting with the pending final two public words.
The suffix gets neither the adversary history nor the mathematical parser. -/
def Corresponds (u : Security.Setup) (suffix : Suffix) : Prop :=
  ∀ f x input w r c frame a last calls,
    Statement.limbs w = Entry.words x →
    Decoded input a r frame →
    Framing.Stored (initial f d x) c →
    suffix f w r ⟨c,(initial f d x).calls⟩ frame last calls →
    ∃ used, Wire.Aligned last ⟨a.tailBytes,used⟩ ∧
    ∀ m, Sampling.Consistent f m →
      Table.play f (Raw.program (resume kernel layout u x a (initial f d x) used))
        (Channel.log f m (initial f d x).calls) = (Channel.log f m calls,true)

attribute [local irreducible] Front.begin Entry.firstGame Channel.receive Channel.absorb
  Raw.program Table.play Front.chain Pipe.finish

private theorem publicStep (u : Security.Setup) (f : Channel.Table)
    (x : Security.Public) (π : Security.Proof) (a : Recovery.Frame)
    (m : DriftLab.Log Raw.O) {t : DriftLab.Log Raw.O}
    (consistent : Sampling.Consistent f m)
    (parsed : Recovery.parse (Entry.words x) π = some a)
    (run : Table.play f (Raw.program (resume kernel layout u x a (initial f d x) a.tailBytes.size))
      (Channel.log f m (initial f d x).calls) = (t,true)) :
    Table.play f (Raw.program (verifier kernel layout (Channel.seed (bytes d.val)) u x π)) m =
      (t,true) := by
  let seed := Channel.seed (bytes d.val)
  let k := Entry.firstGame (Entry.nonce a) (Entry.fields (Entry.answers a.answers))
  let xs := Entry.publicBytes (Entry.words x)
  let ys := Entry.rootBytes a.root
  have full := Channel.receive_eq f k (Channel.empty seed) (xs ++ ys) consistent
  have root := Channel.receive_eq f k (initial f d x) ys consistent
  rw [Channel.append] at full
  have same := full.trans root.symm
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
    (rest : Corresponds kernel layout d u suffix) :
    Refines (accepts d suffix) (verifier kernel layout (Channel.seed (bytes d.val))) u := by
  rintro f _ _ calls ⟨b,input,w,r,c,frame,last,rfl,rfl,pub,start,pass,done⟩ m consistent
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
  obtain ⟨used,aligned,run⟩ := rest f _ input w _ _ _ a last calls hw.2 decoded stored pass
  have complete : used = a.tailBytes.size := (Wire.finish aligned).mp done
  subst used
  exact publicStep kernel layout d u f _ _ _ _ consistent parsed (run m consistent)

theorem knowledge_bound {u : Security.Setup} {suffix : Suffix}
    (rest : Corresponds kernel layout d u suffix)
    (q : ℕ) (adv : Security.Game (Security.Public × Security.Proof)) (cap : adv.within q) :
    failure (accepts d suffix) (extractor kernel layout (Channel.seed (bytes d.val))) u adv ≤
      Security.knowledgeError q :=
  transfer (knowledge kernel layout _ u q) (refines kernel layout d rest) adv cap

end Ironwood.Verifier.Rust
