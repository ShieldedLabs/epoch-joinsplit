import Rust.FinalEquation
import Boundary.Compression.Implementation

/-! The application evaluation has no compression effects. Once its
value is identified, the translated outer calls and final comparison
determine the completed log and consumption of the original proof. -/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator.Flow Ironwood.Composition
open EntryCodec (Live)
open Ironwood.Boundary.Compression
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
attribute [local irreducible] Front.chain Raw.program Drift.Table.play Pipe.run

def report {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Layout)
    (u : Security.Setup) (x : Security.Public) (a : Recovery.Frame)
    (used : ℕ) : Front.End := fun p _ cv batch alpha =>
  Front.chain (Tail.consume used)
    (Pipe.finish (binary kernel.dimensions) (fun _ => layout) u
      ⟨x,a.commitment,Simulator.pin p a.answers,cv,batch,alpha,a.tailBytes⟩)

namespace Fold

theorem consume {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Layout)
    (u : Security.Setup) (q : Security.Public)
    {key : outer.Key} (config : Stage.Configured key) (prepared : MaskRuns.Prepared key.masks)
    {input a r frame} (parsed : EntryCodec.Decoded input a r frame)
    {p entry} (bound : First.Bound a p entry)
    {vc batch alpha t} (cross : BridgeProof.Represents 17#usize t key.masks vc batch alpha)
    {f : Channel.Table} {c : Live} {cv : Security.Digest} (clean : InnerDraw.Clean cv c)
    {out word last after}
    (run : outer.protocol.Key.verify_stages (Framing.keyOracle f) key r c entry vc.target =
      ok (.Ok (out,word),last,after))
    {tbl y} (weights : epoch_joinsplit.eq.eq_table_boolean out.folds.deref = ok tbl)
    (terminalRun : out.terminal key.encoders frame.z vc.mask_weights vc.alpha word.deref tbl.deref = ok y)
    {linear : F128} (value : out.folds.val.length = 13 → word.val.length = 128 →
      linear = linearValue layout (binary kernel.dimensions q) batch word.val out.folds.val)
    (check : linear + y = out.target) (finish : last.finish = ok (.Ok ()))
    {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    InnerDraw.play f l c (report kernel layout u q a a.tailBytes.size p t cv batch alpha) =
      (Channel.log f l after.oracle,true) := by
  obtain ⟨z,h,used,hist,target,data,aligned,exits,play⟩ :=
    pipeline (basisSetup a.commitment.basis) (binary kernel.dimensions) (fun _ => layout) q
      config parsed bound cross clean run ok
  have complete : used = a.tailBytes.size := (Wire.finish aligned).mp finish
  subst used
  have wordEq : word.deref.val = word.val := by simp [alloc.vec.Vec.deref]
  rw [value hist.buffers.1 (by rw [data,List.length_ofFn]; rfl),← wordEq] at check
  rw [parsed.basis] at terminalRun
  have holds := (terminal_iff (circ := binary kernel.dimensions) (layout := fun _ => layout)
    (q := q) (pin := Simulator.pin p a.answers) (h := h) (b := batch) (alpha := alpha) hist target config prepared cross (wordEq.trans data) weights
    terminalRun).mpr check
  rw [ite_eq_left holds] at play
  unfold InnerDraw.play report Pipe.finish
  rw [Front.chain_play,play]
  simp only [Tail.consume,beq_self_eq_true]
  rw [Raw.program,Drift.Table.play]

end Fold
end Ironwood.Verifier.Rust
