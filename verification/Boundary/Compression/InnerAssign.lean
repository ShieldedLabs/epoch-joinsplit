import Boundary.Compression.InnerPath

/-! When a complete tagged field group is read, its assigned ideal
answer gives the same trial under every pad, including a failed filter.
The full group can span many interleaved first answers. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Ironwood.Inner Ironwood.Composition FieldStream
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6000

variable {stage : Stage} (q : Round stage) (u : Pads → Round stage)
    (s : Online.Stamp) (p : Online.EntryPin) (b : Block)

def Round.key : Simulator.Request := ⟨.inner s p,Round.hide b q u⟩

theorem Round.not_initial (later : stage ≠ .init) (j : Online.Stamp) (a : Online.EntryPin)
    (g : Block) : q.key u s p b ≠ initialRequest j a g := by
  intro eq
  obtain ⟨rfl,rfl⟩ := Online.Context.inner.inj (congrArg Sigma.fst eq)
  have same : Round.hide b q u = masked g := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  have kind := congrArg (fun z : Masked => z.publicKey.1) same
  change q.query = (Entry.request (label g)).1 at kind
  cases q <;> first | contradiction | simp [Round.query,Entry.request] at kind

def Round.ticket (later : stage ≠ .init) : Ticket b :=
  Ticket.ofSplit b (q.key u s p b) (by simp [key]) (by simp [key,pinRequest])
    (q.not_initial u s p b later) (Round.split b q) stage.limit (Round.locality b q)
    (Uniform.equiv (Equiv.refl _))

theorem Round.ready (later : stage ≠ .init) {h : Online.Log}
    (prior : h.lookup (pinRequest s) = some p.points) : (q.ticket u s p b later).ready h := by
  intro j a hit
  change Online.Context.inner s p = .inner j a ∨ Online.Context.inner s p = .bridge j a at hit
  simp only [Online.Context.inner.injEq,reduceCtorEq,or_false] at hit
  obtain ⟨rfl,rfl⟩ := hit
  exact prior

def Stage.coins (stage : Stage) (f : Channel.Table) (b : Block) : stage.Coins :=
  (workFields stage.fits stage.size (stream f b stage.more)).1

variable {d : Security.Digest} {sel : Select} {l : Speculation.RawLog}
    {h : Online.Log} {c : Codec} {f : Channel.Table}

private def zeroList {A : Type} [Zero A] : (n : ℕ) → Messages A n
  | 0 => ()
  | n+1 => (0,zeroList n)

def zeroPads : Pads := ⟨0,zeroList _,0,0,zeroList _⟩

theorem Round.recorded (later : stage ≠ .init) (walk : Walk (dispatch d sel) l h c)
    (safe : Labeled sel) (hit : Recognized d sel l h b (q.ticket u s p b later))
    (seen : ∀ i : Fin (stage.more+1), l.lookup (FieldStream.key b i.val) =
      some (f (FieldStream.key b i.val))) :
    h.lookup (q.key u s p b) = some (Round.parse b q (stage.coins f b)) := by
  have used := present.mpr ⟨_,Log.mem_of_lookup (seen 0),family_key ..⟩
  have names : UniqueAt sel l h b (q.key u s p b) := safe.unique (s := s) (p := p)
    (m := Round.hide b q u) zeroPads rfl
  obtain ⟨y,read,eq⟩ := walk.assigned names hit used
  let t := Entry.table (Raw.history (Online.raw h))
  let e := Round.split b q
  have same : stream f b stage.more = stream (applyTable (install e identity b y) t) b stage.more :=
    Walk.stream_eq (plan := schedule d sel) walk eq seen
  have assigned := reveals e (Round.locality b q) stage.limit (c := identity) (b := b)
    (fun _ => rfl) y t
  rw [← same] at assigned
  exact read.trans (congrArg some (congrArg Prod.fst assigned).symm)

end Ironwood.Boundary.Simulator
