import Boundary.Compression.RawChain
import Boundary.Compression.ReadBody
import Boundary.Compression.BridgeGame

/-! End-to-end channel prefix on a parsed frame. The continuation
runs on the same oracle, including all earlier first answers. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Front
open Drift Security FieldStream Ironwood.Inner Speculation
open Ironwood.Composition (InnerTape)
open Verifier.Recovery (Frame)
open scoped Classical
set_option maxHeartbeats 560000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 5600

variable (d : Digest) (x : Public) (a : Frame) (I : Composition.Circuit)
abbrev End := Entry.Pins → InnerTape → Crossing.Next

def input (cv : Digest) (t : InnerTape) : Crossing.Input :=
  ⟨cv,t.plan I (Tagged.pads a),Verifier.Recovery.value a.x,Verifier.Recovery.value a.y,
    Verifier.Recovery.value a.mu,a.nonce⟩

def begin (k : End) : Entry.Result → Game Bool
  | none => .done false
  | some (cv,p,high) =>
    Tagged.body a cv high fun out t => Crossing.game (input a I out t) (k p t)

def entry := Entry.game (Entry.nonce a) d (Entry.publicBytes (Entry.words x) ++ Entry.commitmentBytes a.commitment)
  (Entry.fields (Entry.answers a.answers))

def game (k : End) := chain (begin a I k) (entry d x a)

attribute [local irreducible] Tagged.body Crossing.game Entry.game Entry.run Channel.log

theorem within {k : End} {q : ℕ} (cap : ∀ p t cv v alpha, (k p t cv v alpha).within q) :
    (game d x a I k).within (743+q) := by
  rw [show 743+q = 19+(46+(678+q)) by omega]
  refine chain_cost (m := 19) (q := 46+(678+q)) ?_ ?_
  · rw [entry,Entry.public_eq,Entry.fields_eq]
    exact Entry.within _ _ _ _ (Entry.header_len ..) (Entry.answer_len ..)
  rintro (_|⟨cv,p,high⟩)
  · trivial
  exact Tagged.body_cost _ _ _ _ fun _ _ => Crossing.within _ _ (cap _ _)

variable (f : Channel.Table) (m : RawLog)

def child := Entry.child f d x a.commitment a.answers (Entry.nonce a)
def high := (Entry.innerSplit (stream f (child d x a f) 4)).2.2.1
def here := points f d x a.commitment
def after := Channel.log f m (Entry.trace f d x a)
def packet : Entry.Result := some (Bridge.resume f (child d x a f),here d x a f,high d x a f)

theorem enters {l : RawLog} {k : End} (ok : Sampling.Consistent f m)
    (run : Drift.Table.play f (Raw.program (game d x a I k)) m = (l,true)) :
    outcome f d x a.commitment a.answers (Entry.nonce a) = packet d x a f ∧
    Drift.Table.play f (Raw.program (Tagged.body a (Bridge.resume f (child d x a f)) (high d x a f)
      (fun out t => Crossing.game (input a I out t) (k (here d x a f) t)))) (after d x a f m) =
        (l,true) := by
  rw [game,chain_play,entry,Entry.public_eq,Entry.fields_eq,Entry.play _ _ _ _ _ ok] at run
  change Drift.Table.play f (Raw.program (begin a I k (outcome f d x a.commitment a.answers (Entry.nonce a))))
    (after d x a f m) = (l,true) at run
  have h := Entry.frames f d x a.commitment a.answers (Entry.nonce a)
  dsimp only at h
  rw [ite_eq_right (not_le.mpr ((Entry.nonce_lt a).trans (by decide)))] at h
  have out : outcome f d x a.commitment a.answers (Entry.nonce a) = packet d x a f := by
    unfold outcome at run ⊢
    rw [h] at run ⊢
    split at run
    · rename_i good
      rw [ite_eq_left good]
      rfl
    · cases (show false = true from congrArg Prod.snd run)
  rw [out] at run
  exact ⟨out,run⟩

theorem observed {l : RawLog} (ok : Sampling.Consistent f m) (cut : after d x a f m <+: l) :
    Observed f x a.commitment a.answers d l ∧
    l.lookup (key (child d x a f) 0) = some (f (key (child d x a f) 0)) := by
  have logged (k) (hk : k ∈ Entry.trace f d x a) : l.lookup k = some (f k) := by
    obtain ⟨t,eq⟩ := cut
    rw [← eq,Log.lookup_append,after]
    have seen := Channel.logged f ok hk
    rw [seen]
    rfl
  refine ⟨fun k hk => logged k ((Entry.includes f d x a.commitment a.answers (Entry.nonce a)).subset hk),
    logged _ ?_⟩
  have frame := Entry.frames f d x a.commitment a.answers (Entry.nonce a)
  dsimp only at frame
  rw [ite_eq_right (not_le.mpr ((Entry.nonce_lt a).trans (by decide)))] at frame
  rw [Entry.trace,Entry.calls,frame]
  split
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton_self _)

variable {d x a f m} {g : Context}

theorem enter_live (ok : Sampling.Consistent g.table m)
    (cut : after g.domain x a g.table m <+: g.raw) (len : g.raw.length < 2^128)
    (tag : outcome g.table g.domain x a.commitment a.answers (Entry.nonce a) = packet g.domain x a g.table)
    (stamp_eq : g.stamp = branch g.table g.domain x a.commitment g.raw)
    (pin_eq : g.pin = pin (here g.domain x a g.table) a.answers) :
    let b := child g.domain x a g.table
    Matched g.table g.domain x a.commitment a.answers (Entry.nonce a) g.raw g.ideal
      (packet g.domain x a g.table) ∧
    Live g (Bridge.resume g.table b) (g.start x g.stamp g.pin (high g.domain x a g.table)) := by
  intro b
  obtain ⟨c,walk⟩ := g.walk
  obtain ⟨seen,zero⟩ := observed _ _ _ _ _ ok cut
  have entry := Walk.matched (plan := schedule g.domain (select g.start)) g.table x a.commitment a.answers
    (Entry.nonce a) walk len g.good ok ((Entry.nonce_lt a).trans (by decide)) cut
  rw [tag] at entry
  have ready := started (n := Entry.nonce a) walk len g.good seen zero entry
  refine ⟨entry,base g.table g.domain x a.commitment a.answers (Entry.nonce a),?_⟩
  rw [stamp_eq,pin_eq]
  exact ready

variable (g x a) (circ : Public → Composition.Circuit) (k : End) (cont : Outer)

def crossed (bs : Sequence.Blocks) (t : InnerTape) :=
  input a (circ x) (finalCV g.table bs) t

def continuation (bs : Sequence.Blocks) (t : InnerTape) (p : RawLog) :=
  let c := crossed x a g circ bs t
  let cv := Bridge.resume g.table (Crossing.trial c g.table)
  let v := Crossing.v c g.table
  let alpha := (Crossing.result c g.table).2
  Live g cv (cont x g.stamp g.pin v alpha) ∧ Sampling.Consistent g.table p ∧
  Drift.Table.play g.table (Raw.program (k g.pin.points t cv v alpha)) p = (g.raw,true)

structure Replayed (bs : Sequence.Blocks) (t : InnerTape) (p : RawLog) : Prop where
  matched : Matched g.table g.domain x a.commitment a.answers (Entry.nonce a) g.raw g.ideal
    (packet g.domain x a g.table)
  reader : Forward.body g.table a (Bridge.resume g.table (child g.domain x a g.table))
    (high g.domain x a g.table) = some (finalCV g.table bs,t)
  valid : let c := crossed x a g circ bs t
          Crossing.u c g.table ≠ 0 ∧ a.nonce.toNat < 2^16 ∧
            (Crossing.result c g.table).1 = 0 ∧ (Crossing.result c g.table).2 ≠ 0
  replay : Composition.Replays (circ x)
    (Ironwood.Outer.Family.slice g.ideal (.inner g.stamp g.pin))
    (t.plan (circ x) (Tagged.pads a)) bs.labels
  bridge : let c := crossed x a g circ bs t
           BridgePlayed g (Crossing.start c) (Crossing.v c g.table) a.nonce
             (Crossing.result c g.table).2
  rest : continuation x a g circ k cont bs t p

variable {g x a circ k cont}

theorem replays (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (game g.domain x a (circ x) k)) m = (g.raw,true))
    (len : g.raw.length < 2^128) (start_eq : g.start = driver circ cont)
    (stamp_eq : g.stamp = branch g.table g.domain x a.commitment g.raw)
    (pin_eq : g.pin = pin (here g.domain x a g.table) a.answers) :
    after g.domain x a g.table m <+: g.raw ∧
    ∃ bs t p, Replayed x a g circ k cont bs t p := by
  obtain ⟨tag,body⟩ := enters _ _ _ _ _ _ ok run
  have cut := Tagged.initial_log body
  obtain ⟨entry,pos⟩ := enter_live ok cut len tag stamp_eq pin_eq
  obtain ⟨bs,t,p,head,hi,origin,reads,reader,prior,go⟩ :=
    Forward.both (g := g) (Channel.consistent _ ok _) body
  have first : Sequence.packet t g.ideal g.stamp g.pin bs.initial := by
    rw [head,stamp_eq,pin_eq]
    apply Matched.packet (cv := Bridge.resume g.table (child g.domain x a g.table)) _ ((Entry.nonce_lt a).trans (by decide))
    rw [hi]
    exact entry
  rw [start_eq,← head,← hi] at pos
  unfold driver at pos
  obtain ⟨inner,ready⟩ := reads.replays first pos
  let c := crossed x a g circ bs t
  have plan : planned t (circ x) (Tagged.pads a) (label (Crossing.start c)) = c.plan := by
    change planned t (circ x) (Tagged.pads a) (label (Bridge.respond (finalCV g.table bs))) =
      t.plan (circ x) (Tagged.pads a)
    rw [← origin]
    rfl
  obtain ⟨active,small,tagged,valid,_⟩ := Crossing.accepted (a := c) prior go
  obtain ⟨lookups,live,rest⟩ := Crossing.replays (a := c) prior go ready plan origin
  refine ⟨cut,bs,t,Crossing.fourth c g.table p,entry,reader,⟨active,small,tagged,valid⟩,
    inner,lookups,live,
    g.consistent.before (Tagged.initial_log rest),?_⟩
  rw [pin_eq]
  exact rest

end Ironwood.Boundary.Simulator.Flow.Front
