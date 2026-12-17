import Boundary.Compression.Start

/-! The induction invariant for the inner and bridge schedule. One
successful verifier draw gives a shared masked receipt and moves the
selector to the next CV, with no requirement on first-answer order. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Speculation Ironwood.Composition Ironwood.Privacy
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 5500

structure Context where
  domain : Digest
  start : Start
  raw : RawLog
  ideal : Online.Log
  table : Channel.Table
  stamp : Online.Stamp
  pin : Online.EntryPin
  walk : ∃ c, Walk (follow domain start) raw ideal c
  good : ¬Entry.Bad domain raw
  consistent : Sampling.Consistent table raw

def Live (g : Context) (cv : Digest) (z : Flow) :=
  ∃ ks, At g.domain g.start g.raw g.ideal cv ks z ∧
    Pinned g.domain g.start g.raw g.ideal g.stamp g.pin ks

def Logged (g : Context) (b : Block) (n : ℕ) :=
  ∀ i : Fin (n+1), g.raw.lookup (key b i.val) = some (g.table (key b i.val))

variable {g : Context} {stage : Stage} {cv : Digest} {b : Block} {k : Security.Key}
  {s : Online.Stamp} {p : Online.EntryPin} {t : InnerTape}

theorem Live.absorb {next : Security.Key → Flow} (pos : Live g k.1 (.absorb next))
    (used : g.raw.lookup k = some (g.table k)) : Live g (g.table k).1 (next k) := by
  obtain ⟨ks,here,pin⟩ := pos
  exact ⟨_,here.absorb used,pin.extend⟩

abbrev Questions (stage : Stage) := Block → Pads → Round stage

def issue (s : Online.Stamp) (p : Online.EntryPin) (later : stage ≠ .init)
    (u : Questions stage) (b : Block) :=
  (u b zeroPads).ticket (u b) s p b later

def trial (s : Online.Stamp) (p : Online.EntryPin) (later : stage ≠ .init)
    (u : Questions stage) (next : ∀ b, ClearCoins (u b zeroPads).query → Flow) : Flow :=
  .draw (issue s p later u) fun b y =>
    match Inner.Attempts.decode ((Round.hide b (u b zeroPads) (u b)).read zeroPads y) with
    | none => .stop
    | some x => next b x

def Pass (t : InnerTape) (f : Channel.Table) (b : Block) (u : Pads → Round stage) :=
  (label b).2 ≠ 0xffffffffffffffff ∧
  ∀ w, Inner.Attempts.decode (Round.parse b (u w) (stage.coins f b)) = some (t.oracle (u w).query)

theorem Live.trial {later : stage ≠ .init} {u : Questions stage}
    {next : ∀ b, ClearCoins (u b zeroPads).query → Flow}
    (pos : Live g b.1 (trial g.stamp g.pin later u next))
    (seen : Logged g b stage.more) (ok : Pass t g.table b (u b)) :
    Receipt t g.ideal g.stamp g.pin b (u b) ∧
    Live g (Bridge.resume g.table b) (next b (t.oracle (u b zeroPads).query)) := by
  obtain ⟨ks,here,pin⟩ := pos
  obtain ⟨c,walk⟩ := g.walk
  let q := u b zeroPads
  have hit : Recognized g.domain (select g.start) g.raw g.ideal b
      (q.ticket (u b) g.stamp g.pin b later) := by
    apply here.recognized g.good rfl
    intro m v past
    refine ⟨⟨names_round q (u b),?_,fun _ _ => trivial⟩,q.ready _ _ _ _ later (pin m v past)⟩
    intro s p j eq
    have imp : Online.Context.inner g.stamp g.pin = .bridge s p := congrArg Sigma.fst eq
    contradiction
  have read := q.recorded _ _ _ _ later walk (labeled g.start) hit seen
  refine ⟨⟨ok.1,q,stage.coins g.table b,read,ok.2⟩,ks ++ [key b 0],?_,pin.extend⟩
  unfold Flow.trial at here
  have adv := here.draw (b := b) (seen 0)
    (x := Round.draw b q (stage.coins g.table b)) (by
      intro m v past
      obtain ⟨a,prev⟩ := past.walk
      exact walk.retained (labeled g.start) prev past.sub past.pre read (b := b) rfl
        (past.used (List.mem_append_right _ (List.mem_singleton_self _))))
  erw [Round.read,ok.2 zeroPads] at adv
  exact adv

end Ironwood.Boundary.Simulator.Flow
