import Boundary.Compression.OuterRoute
import Boundary.Compression.OuterArrive

/-! One outer round. The probe sees only the header. The close
sees the endpoint pairs and the bounded nonce, and recovers its
parent by its probe label. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Lane
open Drift Folding Security FieldStream Speculation Ironwood.Inner
open Ironwood.Outer
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 6500

variable {s : Shape} {D : Type} {O : D → Type} {n : ℕ}
    (r : Lane s O) (lt : n < s.depth) (x : State GF128 s (n+1))

def mix := Split.fold s (by have := r.fit; omega) n

def probes (next : Block → Wire.Header GF128 s → Points GF128 s n → Flow) :=
  collect (Format.header s).blocks fun ws =>
    let h := fun b => (Format.header s).parse ws b
    r.toRoute.ask (fun b => .probes x (h b).packet (label b))
      (fun _ => by rw [r.probe]; intro eq; contradiction)
      (fun _ => Split.probes s n) (fun _ => (r.short n lt).1) fun b p => next b (h b) p

def finish (b : Block) (h : Wire.Header GF128 s) (p : Points GF128 s n)
    (next : Reply GF128 s n → Coins GF128 s n → Flow) :=
  collect (Format.pairs s n r.positive).blocks fun ws =>
    let e := fun c => (Format.pairs s n r.positive).parse ws c
    r.toRoute.ask (fun c => .close x h.packet (label b) p (e c) (Format.attempt s c))
      (fun _ => by rw [r.close]; intro eq; contradiction)
      (fun _ => r.mix (n := n)) (fun _ => (r.short n lt).2) fun c v => next (e c) v

def round (next : State GF128 s n → Flow) :=
  r.probes lt x fun b h p => r.finish lt x b h p fun e c => next (advance x h.packet p e c)

variable {g : Context} {cv : Digest} {m : RawLog} {X : Type} {z : X}

def probeBlock (f : Channel.Table) (cv : Digest) (h : Wire.Header GF128 s) :=
  (Format.header s).block f cv h 0

theorem probe_run {h : Wire.Header GF128 s} {next : Block → Wire.Header GF128 s → Points GF128 s n → Flow}
    {go : Digest → Points GF128 s n → Game (Option X)}
    (pos : Live g cv (r.probes lt x next)) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (Squeeze.game (Split.probes s n) 0 go cv
      ((Format.header s).bytes h) (some 0))) m = (g.raw,some z)) :
    let b := probeBlock g.table cv h
    let p := (Split.probes s n).read g.table b
    (r.localLog g.ideal).lookup (.probes x h.packet (label b)) = some p ∧
    Trail g (Bridge.resume g.table b) (next b h p)
      (fun f => Bridge.resume f b = Bridge.resume g.table b) ∧
    ∃ l, Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (go (Bridge.resume g.table b) p)) l = (g.raw,some z) := by
  intro b p
  unfold probes at pos
  obtain ⟨l,atBlock,pass⟩ := (Format.header s).arrive (Split.probes s n)
    (start := fun _ => cv) pos.trail (fun _ _ => rfl) ok run
  obtain ⟨look,after⟩ := r.toRoute.read _ _ _ _ atBlock pass.seen (by
    intro f _
    rw [r.probe,direct_matches])
  simp only [Format.read] at after
  refine ⟨?_,after.weaken (fun _ h => h.2),_,pass.consistent,pass.run⟩
  let get (u : Wire.Header GF128 s) : Option (Points GF128 s n) :=
    (r.localLog g.ideal).lookup (.probes x u.packet (label b))
  have visible : get ((Format.header s).parse (Frame.full ((Format.header s).toFields h))
      ((Format.header s).block g.table cv h 0)) = some p := look
  rw [Format.read] at visible
  exact visible

variable (b : Block) (h : Wire.Header GF128 s) (p : Points GF128 s n)

theorem close_eq (f : Channel.Table) (e : Reply GF128 s n) (i : Nonce s) :
    (Format.pairs s n r.positive).block f (Bridge.resume f b) e (BitVec.ofNat 64 i.val) =
      closing e i f b := by
  unfold Format.block Frame.family closing
  rw [← Format.pair_bytes s r.positive e]
  rfl

theorem finish_run {e : Reply GF128 s n} {i : Nonce s} {next : Reply GF128 s n → Coins GF128 s n → Flow}
    {go : Digest → Coins GF128 s n → Game (Option X)}
    (pos : Trail g (Bridge.resume g.table b) (r.finish lt x b h p next)
      (fun f => Bridge.resume f b = Bridge.resume g.table b))
    (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (Squeeze.game r.mix s.workBits go
      (Bridge.resume g.table b) ((Format.pairs s n r.positive).bytes e)
      (some (BitVec.ofNat 64 i.val)))) m = (g.raw,some z)) :
    let d := closing e i g.table b
    let c := (r.mix (n := n)).read g.table d
    (r.localLog g.ideal).lookup (.close x h.packet (label b) p e i) = some c ∧
    c.1.val = 0 ∧ Live g (Bridge.resume g.table d) (next e c) ∧
    ∃ l, Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (go (Bridge.resume g.table d) c)) l = (g.raw,some z) := by
  intro d c
  unfold finish at pos
  obtain ⟨l,atBlock,pass⟩ := (Format.pairs s n r.positive).arrive r.mix
    (start := fun f => Bridge.resume f b) pos (fun _ h => h) ok run
  have read := (Format.pairs s n r.positive).read g.table (Bridge.resume g.table b) e
    (BitVec.ofNat 64 i.val)
  have attempt : Format.attempt s ((Format.pairs s n r.positive).block g.table
      (Bridge.resume g.table b) e (BitVec.ofNat 64 i.val)) = i :=
    Format.nonce s _ r.positive r.fit i
  obtain ⟨look,after⟩ := r.toRoute.read _ _ _ _ atBlock pass.seen (by
    intro f agree
    simp only [r.close,read,attempt]
    exact ⟨b,rfl,(r.close_eq b f e i).symm.trans agree.2⟩)
  let get (u : Reply GF128 s n) (j : Nonce s) : Option (Coins GF128 s n) :=
    (r.localLog g.ideal).lookup (.close x h.packet (label b) p u j)
  let block := (Format.pairs s n r.positive).block g.table (Bridge.resume g.table b)
    e (BitVec.ofNat 64 i.val)
  have visible : get ((Format.pairs s n r.positive).parse
      (Frame.full ((Format.pairs s n r.positive).toFields e)) block)
      (Format.attempt s block) = some ((r.mix (n := n)).read g.table block) := look
  unfold block at visible
  rw [read,attempt] at visible
  simp only [read] at after
  rw [r.close_eq] at visible after pass
  exact ⟨visible,(Split.tag _ _ _ _ _).mpr pass.tag,after.live,_,pass.consistent,pass.run⟩

end Ironwood.Boundary.Simulator.Flow.Lane
