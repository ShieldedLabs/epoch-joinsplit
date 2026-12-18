import Boundary.Compression.OuterSplit
import Boundary.Compression.Burst

/-! A fixed field draw from the raw oracle. The pending block can be
full. A malformed nonce rejects before preparation, and a failed tag
after preparation exposes only counter zero. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Squeeze
open Drift Security FieldStream Speculation Verifier.Query
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {X A : Type} (s : Split A) (bits : ℕ) (b : Block)
    (next : Digest → A → Game (Option X))

def valid (a : Answer) := (eight a 7).val < 2^(64-bits)

def draw : Game (Option X) :=
  .ask (key b 0) fun a =>
    if valid bits a then
      FieldStream.read b 1 s.more fun tail => next a.1 (s.iso (Fin.cons a tail)).1
    else .done none

def prepare (state : Channel.State) (i : BitVec 64) : Game (Option X) :=
  if bits > 0 ∧ state.pending.length > 56 then
    .ask (Channel.input state) fun a =>
      draw s bits (Channel.block (Channel.resume state a) bits i) next
  else draw s bits (Channel.block state bits i) next

def game (cv : Digest) (xs : Channel.Bytes) (nonce : Option (BitVec 64)) :=
  Channel.receive (fun t => match nonce with
    | none => .done none
    | some i => prepare s bits next t i) (Channel.empty cv) xs

theorem weaken {g : Game X} {k m : ℕ} (cap : g.within k) (le : k ≤ m) :
    g.within m := by
  induction g generalizing k m with
  | done => trivial
  | ask i next ih =>
    cases k with
    | zero => exact False.elim cap
    | succ k =>
      cases m with
      | zero => omega
      | succ m => exact fun a => ih a (cap a) (by omega : k ≤ m)

theorem draw_cap {q : ℕ} (bound : ∀ d y, (next d y).within q) :
    (draw s bits b next).within (s.more+1+q) := by
  rw [draw,Nat.succ_add,Game.within]
  intro a
  split
  · exact read_cost _ _ _ _ (fun _ => bound _ _)
  · trivial

theorem within {q n : ℕ} (cv : Digest) (xs : Channel.Bytes) (nonce : Option (BitVec 64))
    (space : xs.length ≤ 64*(n+1)) (bound : ∀ d y, (next d y).within q) :
    (game s bits next cv xs nonce).within (n+((s.more+1+q)+1)) := by
  apply Channel.receive_within _ _ _ (by simp [Channel.empty]) (by simpa [Channel.empty] using space)
  intro t
  cases nonce with
  | none => trivial
  | some i =>
    dsimp only
    rw [prepare]
    split
    · exact fun _ => draw_cap _ _ _ _ bound
    · exact weaken (draw_cap _ _ _ _ bound) (Nat.le_succ _)

variable (f : Channel.Table) {m : RawLog}

theorem draw_eq (ok : Sampling.Consistent f m) :
    Drift.Table.play f (Raw.program (draw s bits b next)) m =
    if valid bits (f (key b 0)) then
      Drift.Table.play f (Raw.program (next (Bridge.resume f b) (s.read f b))) (recorded f m b s.more)
    else (Sampling.record f m (key b 0),none) := by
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

theorem prepare_eq (state : Channel.State) (i : BitVec 64) (ok : Sampling.Consistent f m) :
    let t := Channel.prepare f state bits
    Drift.Table.play f (Raw.program (prepare s bits next state i)) (Channel.log f m state.calls) =
      Drift.Table.play f (Raw.program (draw s bits (Channel.block t bits i) next))
        (Channel.log f m t.calls) := by
  simp only [prepare,Channel.prepare]
  split
  · rw [Sampling.ask f _ _ _ (Channel.consistent _ ok _),← Channel.resume_log f m state]
    rfl
  · rfl

variable {g : Context} {cv : Digest} {xs : Channel.Bytes} {nonce : Option (BitVec 64)} {x : X}

structure Success (g : Context) (m : RawLog) (x : X) : Prop where
  seen : Logged g b s.more
  tag : valid bits (g.table (key b 0))
  consistent : Sampling.Consistent g.table (recorded g.table m b s.more)
  run : Drift.Table.play g.table (Raw.program (next (Bridge.resume g.table b) (s.read g.table b)))
    (recorded g.table m b s.more) = (g.raw,some x)

theorem accepted (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (game s bits next cv xs nonce)) m = (g.raw,some x)) :
    let t := Channel.prepare g.table (Channel.absorb g.table (Channel.empty cv) xs) bits
    let p := Channel.log g.table m t.calls
    ∃ i, nonce = some i ∧ p <+: g.raw ∧ Success s bits (Channel.block t bits i) next g p x := by
  intro t p
  change Drift.Table.play g.table _ (Channel.log g.table m (Channel.empty cv).calls) = _ at run
  rw [game,Channel.receive_eq _ _ _ _ ok] at run
  cases nonce with
  | none => cases (show (none : Option X) = some x from congrArg Prod.snd run)
  | some i =>
    dsimp only at run
    rw [prepare_eq _ _ _ _ _ _ ok,draw_eq _ _ _ _ _ (Channel.consistent _ ok _)] at run
    split at run
    · rename_i valid
      let b := Channel.block t bits i
      have h := extends_log g.table (Raw.program (next (Bridge.resume g.table b)
        (s.read g.table b))) (recorded g.table p b s.more)
      erw [run] at h
      have good := Channel.consistent g.table ok t.calls
      exact ⟨i,rfl,(Channel.log_prefix _ _ _).trans h,Logged.of_recorded good h,valid,
        Channel.consistent _ good _,run⟩
    · simp at run

end Ironwood.Boundary.Simulator.Flow.Squeeze
