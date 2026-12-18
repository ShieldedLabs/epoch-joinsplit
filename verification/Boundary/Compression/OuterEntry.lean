import Boundary.Compression.OuterStage

/-! Successor commitments. The anchor key includes the incoming CV
and root. The selector recovers these directly from the raw family,
before reading points or any of the subsequent anchor answers. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner
open Ironwood.Outer
open Verifier.Recovery (familyStamp)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6100

def WireIn.digest (w : WireIn) : Option (Digest × WireIn) :=
  if h : w.offset+32 ≤ w.bytes.size then
    some ((Verifier.Recovery.fieldAt w.bytes w.offset (by omega),
      Verifier.Recovery.fieldAt w.bytes (w.offset+16) (by omega)),⟨w.bytes,w.offset+32⟩)
  else none

structure Successor (s : Shape) {D : Type} (O : D → Type) where
  lane : Online.Stamp → Lane s O
  name : ∀ a, nameOf ((lane a).query .entry) = direct (label (anchor a))
  size : Split.plainMore (s.anchors * (s.depth+s.m)) < 2^64

namespace Successor

def second (a : Online.Stamp) : Successor Second.shape (Link.Result
    (F := GF128) (I := First.schedule.Position) (a := First.shape) (b := Second.shape)
    (j := First.schedule.queries) Routes.Closed) :=
  ⟨Lane.second a,fun _ => rfl,by decide⟩

def third (a b : Online.Stamp) : Successor Third.shape (Link.Result
    (F := GF128) (I := Second.schedule.Position) (a := Second.shape) (b := Third.shape)
    (j := Second.schedule.queries) Routes.Closed) :=
  ⟨Lane.third a b,fun _ => rfl,by decide⟩

def identify (b : Block) : Online.Stamp := (familyStamp b.1 b.2.1)

theorem root_block (cv r : Digest) :
    Channel.block ⟨cv,Entry.rootBytes r,[]⟩ 0 0 = anchor (familyStamp cv r) := by
  have bytes : Entry.rootBytes r =
      Entry.fields [Verifier.Recovery.value r.1,Verifier.Recovery.value r.2] := by
    simp [Entry.fields,Entry.rootBytes,Verifier.Recovery.value]
  rw [bytes]
  simp [Channel.block,Bridge.pack_pair,anchor,familyStamp,Bridge.pair,Verifier.Recovery.value]

variable {s : Shape} {D : Type} {O : D → Type} (r : Successor s O)

def offer : Outside where
  input b := (r.lane (identify b)).query .entry
  bound b := by rw [r.name]; simp [direct]
  split b := (Split.points s.m s.depth s.anchors).map ((r.lane (identify b)).answer .entry).symm
  limit _ := r.size

def ask (next : Online.Stamp → Pins GF128 s → Flow) :=
  r.offer.ask fun b y => next (identify b) ((r.lane (identify b)).answer .entry y)

theorem read {g : Context} (cv d : Digest) {next : Online.Stamp → Pins GF128 s → Flow}
    (pos : Live g cv (r.ask next))
    (seen : Logged g (anchor (familyStamp cv d)) (Split.points s.m s.depth s.anchors).more) :
    let a := familyStamp cv d
    let p := (Split.points s.m s.depth s.anchors).read g.table (anchor a)
    ((r.lane a).localLog g.ideal).lookup .entry = some p ∧
    Live g (Bridge.resume g.table (anchor a)) (next a p) := by
  intro a p
  unfold ask at pos
  obtain ⟨look,after⟩ := pos.trail.outside r.offer (b := anchor a) seen (by
    intro f _
    change (nameOf ((r.lane a).query .entry)).matches f (anchor a)
    rw [r.name,direct_matches])
  change g.ideal.lookup ((r.lane a).query .entry) =
    some (((r.lane a).answer .entry).symm p) at look
  rw [(r.lane a).lookup,look,Option.map_some,Equiv.apply_symm_apply]
  change Trail g _ (next a (((r.lane a).answer .entry) (((r.lane a).answer .entry).symm p))) _ at after
  rw [Equiv.apply_symm_apply] at after
  exact ⟨rfl,after.live⟩

variable {X : Type}

def game (s : Shape) (cv : Digest) (w : WireIn)
    (go : Digest → Digest → WireIn → Pins GF128 s → Game (Option X)) : Game (Option X) :=
  match w.digest with
  | none => .done none
  | some (d,v) => Squeeze.draw (Split.points s.m s.depth s.anchors) 0
    (Channel.block ⟨cv,Entry.rootBytes d,[]⟩ 0 0) (fun c p => go d c v p)

theorem small (d : Digest) : (Entry.rootBytes d).length = 32 := by
  simp [Entry.rootBytes,Entry.le128,Entry.le64]

theorem within {q : ℕ} (cv : Digest) (w : WireIn)
    {go : Digest → Digest → WireIn → Pins GF128 s → Game (Option X)}
    (cap : ∀ d c v p, (go d c v p).within q) :
    (game s cv w go).within ((Split.points s.m s.depth s.anchors).more+1+q) := by
  unfold game
  split
  · trivial
  rename_i d v _
  exact Squeeze.draw_cap _ _ _ _ (fun c p => cap d c v p)

theorem replay {g : Context} {cv : Digest} {w : WireIn} {z : X} {m : RawLog}
    {next : Online.Stamp → Pins GF128 s → Flow}
    {go : Digest → Digest → WireIn → Pins GF128 s → Game (Option X)}
    (pos : Live g cv (r.ask next)) (ok : Sampling.Consistent g.table m)
    (play : Drift.Table.play g.table (Raw.program (game s cv w go)) m = (g.raw,some z)) :
    ∃ (a : Online.Stamp) (p : Pins GF128 s) (c : Digest) (v : WireIn) (l : RawLog),
      ((r.lane a).localLog g.ideal).lookup .entry = some p ∧ Live g c (next a p) ∧
      Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (go a.root c v p)) l = (g.raw,some z) := by
  unfold game at play
  split at play
  · cases (show (none : Option X) = some z from congrArg Prod.snd play)
  rename_i d v _
  rw [root_block,Squeeze.draw_eq _ _ _ _ _ ok] at play
  split at play
  · let a : Online.Stamp := (familyStamp cv d)
    let p := (Split.points s.m s.depth s.anchors).read g.table (anchor a)
    let l := recorded g.table m (anchor a) (Split.points s.m s.depth s.anchors).more
    have pre := extends_log g.table (Raw.program (go d (Bridge.resume g.table (anchor a)) v p)) l
    change Drift.Table.play g.table (Raw.program (go d (Bridge.resume g.table (anchor a)) v p)) l = _ at play
    rw [play] at pre
    obtain ⟨look,after⟩ := r.read cv d pos (Logged.of_recorded ok pre)
    exact ⟨a,p,Bridge.resume g.table (anchor a),v,l,look,after,g.consistent.before pre,play⟩
  · simp at play

end Successor
end Ironwood.Boundary.Simulator.Flow
