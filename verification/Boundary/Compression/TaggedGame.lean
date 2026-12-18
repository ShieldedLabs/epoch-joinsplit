import Boundary.Compression.SkipStream

/-! Raw inner trials. Counter zero is checked before any continuation
is exposed. A failed tag records no new continuation answers. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tagged
open Drift Security FieldStream Ironwood.Inner Speculation Verifier.Query
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5000

variable (s : Stage) (b : Block)

abbrev Next := Digest → (Fin s.count → GF128) → Game Bool
def good (a : Answer) := (eight a 7).val < 2^(64-s.bits)
def coins (z : Batch s.more) := (workFields s.fits s.size z).1.2

def draw (next : Next s) : Game Bool :=
  .ask (key b 0) fun a =>
    if good s a then
      FieldStream.read b 1 s.more fun tail => next a.1 (coins s (Fin.cons a tail))
    else .done false

def block (state : Channel.State) (i : UInt16) :=
  Channel.block state s.bits (i.toBitVec.setWidth 64)

def game (cv : Digest) (xs : Channel.Bytes) (i : UInt16) (next : Next s) :=
  Channel.receive (fun state => draw s (block s state i) next) (Channel.empty cv) xs

theorem legal (state : Channel.State) (i : UInt16) :
    (label (block s state i)).2 ≠ 0xffffffffffffffff := by
  rw [block,label_nonce _ (show s.bits > 0 by cases s <;> simp [Stage.bits])]
  intro e
  have hi := congrArg UInt64.toNat e
  change (i.toBitVec.setWidth 64).toNat = 18446744073709551615 at hi
  rw [BitVec.toNat_setWidth_of_le (by decide)] at hi
  have h := i.toBitVec.isLt
  omega

theorem within (cv : Digest) (xs : Channel.Bytes) (i : UInt16) (next : Next s) {q a : ℕ}
    (space : xs.length ≤ 64*(a+1)) (bound : ∀ cv ys, (next cv ys).within q) :
    (game s cv xs i next).within (a+(s.more+1+q)) := by
  apply Channel.receive_within _ _ _ (by simp [Channel.empty]) (by simpa [Channel.empty] using space)
  intro t
  rw [draw,Nat.succ_add,Game.within]
  intro x
  split
  · exact read_cost _ _ _ _ (fun _ => bound _ _)
  · trivial

variable (f : Channel.Table) {m : RawLog}

theorem draw_eq (next : Next s) (ok : Sampling.Consistent f m) :
    Drift.Table.play f (Raw.program (draw s b next)) m =
    if good s (f (key b 0)) then
      Drift.Table.play f (Raw.program (next (Bridge.resume f b) (s.coins f b).2)) (recorded f m b s.more)
    else (Sampling.record f m (key b 0),false) := by
  rw [draw,Sampling.ask f _ _ _ ok]
  split
  · rw [read_eq _ _ _ _ _ (Sampling.kept f ok _)]
    have whole : Fin.cons (f (key b 0)) (fun j : Fin s.more => f (key b (1+j.val))) =
        stream f b s.more := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simp [stream,add_comm]
    rw [whole,recorded,counters,List.range_eq_range',← trace_eq,Sampling.trace]
    rfl
  · rfl

variable {s b f} {g : Context} {cv : Digest} {xs : Channel.Bytes}
    {i : UInt16} {next : Next s}

def Passed (g : Context) (m : RawLog) (s : Stage) (b : Block) (next : Next s) :=
  Accepted g b s (s.coins g.table b).2 ∧
  Drift.Table.play g.table (Raw.program (next (Bridge.resume g.table b) (s.coins g.table b).2))
    (recorded g.table m b s.more) = (g.raw,true)

theorem accepted (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (game s cv xs i next)) m = (g.raw,true)) :
    let t := Channel.absorb g.table (Channel.empty cv) xs
    Passed g (Channel.log g.table m t.calls) s (block s t i) next := by
  intro t
  change Drift.Table.play g.table _ (Channel.log g.table m (Channel.empty cv).calls) = _ at run
  rw [game,Channel.receive_eq _ _ _ _ ok,draw_eq _ _ _ _ (Channel.consistent _ ok _)] at run
  split at run
  · rename_i valid
    let b := block s t i
    have h := extends_log g.table (Raw.program (next (Bridge.resume g.table b)
      (s.coins g.table b).2)) (recorded g.table (Channel.log g.table m t.calls) b s.more)
    erw [run] at h
    exact ⟨⟨Logged.of_recorded (Channel.consistent _ ok _) h,legal s t i,valid,rfl⟩,run⟩
  · simp at run

theorem short (fit : xs.length ≤ 56) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (game s cv xs i next)) m = (g.raw,true)) :
    Passed g m s (block s ⟨cv,xs,[]⟩ i) next := by
  have h := accepted ok run
  rw [Channel.chunk _ _ _ (by simp [Channel.empty]; omega)] at h
  exact h

end Ironwood.Boundary.Simulator.Flow.Tagged
