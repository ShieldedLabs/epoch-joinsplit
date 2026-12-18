import Boundary.Compression.OuterRound

/-! The outer verifier consumes the fixed fold fields and nonces in
wire order. Rejected tags, singular projections and short inputs all
stop at the operation that failed. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner
open Ironwood.Outer
open scoped Classical
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6600

structure WireIn where
  bytes : ByteArray
  offset : ℕ

namespace WireIn
open Verifier.Recovery (fieldAt value)
open Drift.Data (readLE)

def take (w : WireIn) (n : ℕ) : Option ((Fin n → GF128) × WireIn) :=
  if h : w.offset+16*n ≤ w.bytes.size then
    some (fun i => Verifier.Recovery.value (fieldAt w.bytes (w.offset+16*i.val) (by omega)),
      ⟨w.bytes,w.offset+16*n⟩)
  else none

def nonce (w : WireIn) (n : ℕ) : Option (Fin n × WireIn) := do
  if h : w.offset+4 ≤ w.bytes.size then
    let i := readLE w.bytes w.offset 4 h
    if small : i < n then return (⟨i,small⟩,⟨w.bytes,w.offset+4⟩)
    else none
  else none

def message {A : Type} {bits : ℕ} (w : WireIn) (a : Format A bits) :=
  (w.take (a.blocks*4+a.tail)).map fun (y,v) => (a.fromFields y,v)

end WireIn

namespace Lane
variable {s : Shape} {D : Type} {O : D → Type} (r : Lane s O)
    {X : Type} {n : ℕ} (x : State GF128 s (n+1))

abbrev Then (s : Shape) (n : ℕ) (X : Type) :=
  Digest → WireIn → State GF128 s n → Game (Option X)

def endGame (h : Wire.Header GF128 s) (p : Points GF128 s n)
    (cv : Digest) (w : WireIn) (go : Then s n X) : Game (Option X) :=
  let a := Format.pairs s n r.positive
  match w.message a with
  | none => .done none
  | some (e,v) =>
    match v.nonce (2^(s.workBits+7)) with
    | none => Squeeze.game (r.mix (n := n)) s.workBits (fun _ _ => .done none) cv (a.bytes e) none
    | some (i,u) =>
      Squeeze.game (r.mix (n := n)) s.workBits (fun d c =>
        if c.2.1 = 1 then .done none else go d u (advance x h.packet p e c))
        cv (a.bytes e) (some (BitVec.ofNat 64 i.val))

def oneGame (cv : Digest) (w : WireIn) (go : Then s n X) : Game (Option X) :=
  let a := Format.header s
  match w.message a with
  | none => .done none
  | some (h,v) => Squeeze.game (Split.probes s n) 0 (fun d p =>
      r.endGame x h p d v go) cv (a.bytes h) (some 0)

def sequence (next : State GF128 s 0 → Flow) :
    (n : ℕ) → n ≤ s.depth → State GF128 s n → Flow
  | 0,_,a => next a
  | j+1,le,a => r.round le a (sequence next j (Nat.le_of_succ_le le))

def game (go : Then s 0 X) : (n : ℕ) → Then s n X
  | 0 => go
  | j+1 => fun cv w a => r.oneGame a cv w (game go j)

variable {g : Context} {cv : Digest} {w : WireIn} {l : RawLog} {z : X} {lt : n < s.depth}

theorem one_run {next : State GF128 s n → Flow} {go : Then s n X}
    (pos : Live g cv (r.round lt x next)) (ok : Sampling.Consistent g.table l)
    (run : Drift.Table.play g.table (Raw.program (r.oneGame x cv w go)) l = (g.raw,some z)) :
    ∃ (m : Wire.Named GF128 s n) (p : Points GF128 s n) (c : Coins GF128 s n)
        (d : Digest) (v : WireIn) (k : RawLog),
      let h := m.toHeader.packet
      let y := advance x h p m.endpoints c
      (r.localLog g.ideal).lookup (.probes x h m.origin) = some p ∧
      (r.localLog g.ideal).lookup (.close x h m.origin p m.endpoints m.nonce) = some c ∧
      c.1.val = 0 ∧ c.2.1 ≠ 1 ∧ Live g d (next y) ∧ Sampling.Consistent g.table k ∧
      Drift.Table.play g.table (Raw.program (go d v y)) k = (g.raw,some z) := by
  dsimp only [oneGame] at run
  split at run
  · cases (show (none : Option X) = some z from congrArg Prod.snd run)
  rename_i h v _
  unfold round at pos
  obtain ⟨probe,trail,j,good,more⟩ := r.probe_run lt x pos ok run
  dsimp only [endGame] at more
  split at more
  · cases (show (none : Option X) = some z from congrArg Prod.snd more)
  rename_i e u _
  split at more
  · obtain ⟨_,falseEq,_⟩ := Squeeze.accepted _ _ _ good more
    contradiction
  rename_i i t _
  let b := probeBlock g.table cv h
  let p := (Split.probes s n).read g.table b
  obtain ⟨close,tag,after,k,good',done⟩ :=
    r.finish_run lt x b h p (e := e) (i := i) trail good more
  split at done
  · cases (show (none : Option X) = some z from congrArg Prod.snd done)
  exact ⟨⟨⟨h,e,i⟩,label b⟩,p,_,_,t,k,probe,close,tag,by assumption,after,good',done⟩

theorem replay {next : State GF128 s 0 → Flow} {go : Then s 0 X}
    {a : State GF128 s n} {le : n ≤ s.depth}
    (pos : Live g cv (r.sequence next n le a)) (ok : Sampling.Consistent g.table l)
    (run : Drift.Table.play g.table (Raw.program (r.game go n cv w a)) l = (g.raw,some z)) :
    ∃ (ms : Wire.Rounds GF128 s n) (y : State GF128 s 0) (d : Digest) (v : WireIn) (k : RawLog),
      (Online.foldVerifier O s n a ms).replay (r.localLog g.ideal) = some y ∧
      (a.ok → y.ok) ∧ (Wire.linear a → Wire.linear y) ∧
      y.count = (if n = 0 then a.count else s.fresh 0) ∧
      Live g d (next y) ∧ Sampling.Consistent g.table k ∧
      Drift.Table.play g.table (Raw.program (go d v y)) k = (g.raw,some z) := by
  induction n generalizing cv w l with
  | zero => exact ⟨(),a,cv,w,l,rfl,id,id,rfl,pos,ok,run⟩
  | succ n ih =>
    rw [sequence] at pos
    rw [game] at run
    obtain ⟨m,p,c,d,v,k,probe,close,tag,_,live,good,tail⟩ := r.one_run a pos ok run
    obtain ⟨ms,y,f,u,j,played,gated,linear,size,after,stable,done⟩ := ih live good tail
    refine ⟨(m,ms),y,f,u,j,?_,fun good => gated ⟨good,tag⟩,
      fun lin => linear (Wire.stays_linear a lin _ _ _ _),?_,after,stable,done⟩
    · simp only [Online.foldVerifier,Algo.replay,Option.bind_some,probe,close]
      exact played
    · rw [size]
      split
      · subst n; rfl
      · rfl

end Lane
end Ironwood.Boundary.Simulator.Flow
