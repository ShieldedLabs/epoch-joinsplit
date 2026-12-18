import Boundary.Compression.Forward
import Boundary.Compression.InnerGame

/-! The table interpreter uses only the parsed fields and nonces,
the input chaining value and the packet challenge. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Forward
open Drift Security FieldStream Speculation Ironwood.Inner
open Ironwood.Composition (InnerTape)
open Tagged (Nonces Values)
open Sequence (Msg)
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 5200

variable (f : Channel.Table) (ns : Nonces)
def sc : (n : ℕ) → Digest → Msg n → (Fin n → GF128) → Result Values
  | 0,cv,_,_ => some (cv,fun _ => 0)
  | n+1,cv,msg,y =>
    seq (sample f (.step n) ⟨cv,Entry.fields [msg.1.1,msg.1.2],[]⟩ (ns n)) fun d r =>
    if r (0 : Fin 1) ≠ 1 + y 0 then
      seq (sc n d msg.2 (Fin.tail y)) fun out ys => some (out,Function.update ys n (r (0 : Fin 1)))
    else none

def fb : (n : ℕ) → Digest → Messages GF128 n → Result Values
  | 0,cv,_ => some (cv,fun _ => 0)
  | n+1,cv,msg =>
    seq (sample f (.frob n) ⟨cv,Entry.fields [msg.1],[]⟩ (ns n)) fun d r =>
    seq (fb n d msg.2) fun out ys => some (out,Function.update ys n (r (0 : Fin 1)))

attribute [local irreducible] Tagged.game Reads
theorem sc_read (n : ℕ) (cv : Digest) (msg : Msg n) (y : Fin n → GF128) :
    Reads f (Tagged.sc ns n cv msg y) (sc f ns n cv msg y) := by
  induction n generalizing cv with
  | zero => exact give _ _
  | succ n ih =>
    rw [sc]
    have unfold_sc : Tagged.sc ns (n+1) cv msg y =
        (fun k => Tagged.game (.step n) cv (Entry.fields [msg.1.1,msg.1.2]) (ns n) fun d r =>
        if r (0 : Fin 1) ≠ 1 + y 0 then
          Tagged.sc ns n d msg.2 (Fin.tail y) fun out ys => k out (Function.update ys n (r (0 : Fin 1)))
        else .done false) := by funext; rw [Tagged.sc]
    rw [unfold_sc]
    refine Reads.seq (short (.step n) cv (Entry.fields [msg.1.1,msg.1.2]) (ns n) (by simp [fields_len])) ?_
    intro d r
    by_cases h : r (0 : Fin 1) ≠ 1+y 0
    · simp only [ite_eq_left h]
      exact (ih d msg.2 (Fin.tail y)).transform (fun ys => Function.update ys n (r (0 : Fin 1)))
    · simp only [ite_eq_right h]
      exact refuse

theorem fb_read (n : ℕ) (cv : Digest) (msg : Messages GF128 n) :
    Reads f (Tagged.fb ns n cv msg) (fb f ns n cv msg) := by
  induction n generalizing cv with
  | zero => exact give _ _
  | succ n ih =>
    have unroll : Tagged.fb ns (n+1) cv msg =
        (fun k => Tagged.game (.frob n) cv (Entry.fields [msg.1]) (ns n) fun d r =>
          Tagged.fb ns n d msg.2 fun out ys => k out (Function.update ys n (r (0 : Fin 1)))) := by
      funext; rw [Tagged.fb]
    rw [unroll,fb]
    refine Reads.seq (short (.frob n) cv (Entry.fields [msg.1]) (ns n) (by simp [fields_len])) ?_
    intro d r
    exact (ih d msg.2).transform (fun ys => Function.update ys n (r (0 : Fin 1)))

variable (a : Verifier.Recovery.Frame) (cv : Digest) (high : Entry.High)

def decode (c : Composition.Pads) (ns : Tagged.Work) : Result InnerTape :=
  let path := beforeSkip f cv c.skip
  seq (sample f .skip ⟨path.1,trailer c.skip,path.2⟩ (ns 1)) fun d z =>
    if h : offGrid (z (0 : Fin 1)) then
      seq (sc f (Tagged.steps ns) 21 d c.rounds (initialPoint high)) fun e ys =>
      seq (sample f .mix ⟨e,Entry.fields [c.a,c.b],[]⟩ (ns 23)) fun j mix =>
      seq (fb f (Tagged.switches ns) 7 j c.frob) fun out rho =>
      some (out,⟨high,⟨z (0 : Fin 1),h⟩,Tagged.step ys,mix,rho,label (Bridge.respond out)⟩)
    else none

def body : Result InnerTape := decode f cv high (Tagged.pads a) a.nonces

attribute [local irreducible] Tagged.sc Tagged.fb sc fb sample
theorem body_read : Reads f (Tagged.body a cv high) (body f a cv high) := by
  let c := Tagged.pads a
  unfold body decode
  refine Reads.seq (segment .skip cv _ (a.nonces 1) (skip_absorb f cv c.skip)) ?_
  intro d z
  by_cases h : offGrid (z (0 : Fin 1))
  · simp only [dite_eq_left h]
    refine Reads.seq (sc_read _ _ _ _ _ _) ?_
    intro e ys
    refine Reads.seq (short .mix e (Entry.fields [c.a,c.b]) (a.nonces 23) (by simp [fields_len])) ?_
    intro j mix
    refine Reads.seq (fb_read _ _ _ _ _) ?_
    intro out rho
    exact give _ _
  · simp only [dite_eq_right h]
    exact refuse

attribute [local irreducible] Tagged.body body
theorem both {g : Context} {m : RawLog} {a : Verifier.Recovery.Frame}
    {b : Block} {high : Entry.High} {next : Tagged.Resume} (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (Tagged.body a (Bridge.resume g.table b) high next)) m =
      (g.raw,true)) :
    ∃ (bs : Sequence.Blocks) (t : InnerTape) (p : RawLog),
      bs.initial = b ∧ t.high = high ∧ t.origin = label (Bridge.respond (finalCV g.table bs)) ∧
      Flow.Reads g t bs (Tagged.pads a) ∧
      body g.table a (Bridge.resume g.table b) high = some (finalCV g.table bs,t) ∧
      Sampling.Consistent g.table p ∧
      Drift.Table.play g.table (Raw.program (next (finalCV g.table bs) t)) p = (g.raw,true) := by
  let cv := Bridge.resume g.table b
  let guard : Tagged.Resume := fun d t =>
    if body g.table a cv high = some (d,t) then next d t else .done false
  have checked : Forward.run g.table (Tagged.body a cv high guard) m = (g.raw,true) := by
    have h := body_read g.table a cv high
    unfold Reads at h
    obtain ⟨d,t,p,found,_,play,same⟩ := h (k := next) ok run
    rw [same guard]
    unfold guard
    rw [ite_eq_left found]
    exact play
  obtain ⟨bs,t,p,eq,hi,origin,reads,prior,go⟩ :=
    Tagged.body_run (b := b) (g := g) ok checked
  unfold guard at go
  split at go
  · exact ⟨bs,t,p,eq,hi,origin,reads,by assumption,prior,go⟩
  · cases (show false = true from congrArg Prod.snd go)

end Ironwood.Boundary.Simulator.Flow.Forward
