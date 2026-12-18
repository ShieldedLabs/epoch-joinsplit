import Boundary.Compression.Burst

/-! The raw bridge fragment. Failed response challenges stop before
the answer pair is absorbed. A failed work tag reads just the head.
The wire nonce is two bytes. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Ironwood.Inner Speculation
open Ironwood.Composition (Plan)
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

namespace Crossing

structure Input where
  cv : Digest
  plan : Plan
  x : GF128
  y : GF128
  mu : GF128
  i : UInt32

variable (a : Input)
abbrev Next := Digest → Composition.Batch → GF128 → Game Bool

def finish (u : GF128) (ad : GF128 × GF128) (w : Fin 2696 → GF128) (z : Batch 0) (k : Next) :=
  let res := (Bridge.alphaSplit z).1
  if res.1 = 0 ∧ res.2 ≠ 0 then
    k (z 0).1 ⟨⟨a.plan,u,a.x,a.y⟩,ad.1,ad.2,Weights.place w,a.mu⟩ res.2
  else .done false

def game (k : Next) : Game Bool :=
  burst a.cv [] 0 0 fun r : Batch 0 =>
    let u := (Bridge.responseSplit r).1
    if u = 0 then .done false else
    burst (r 0).1 (Entry.fields [a.x,a.y]) 0 0 fun t : Batch 0 =>
    burst (t 0).1 [] 0 0 fun w : Batch 674 =>
      if a.i.toNat ≥ 2^16 then .done false else
      burst (w 0).1 (Entry.fields [a.mu]) 8 (a.i.toBitVec.setWidth 64) fun z : Batch 0 =>
      finish a u (Bridge.mixingSplit t).1 (Bridge.weightsSplit w).1 z k

private theorem guard_cost {p : Prop} [Decidable p] {x y : Game Bool} {q : ℕ}
    (a : x.within q) (b : y.within q) : (if p then x else y).within q := by
  split <;> assumption

private theorem guard_play {p : Prop} [Decidable p] {x y : Game Bool} {f : Channel.Table}
    {m l : RawLog} {r : RawLog × Bool} (a : Drift.Table.play f (Raw.program x) m = (l,false))
    (b : Drift.Table.play f (Raw.program y) m = r) :
    Drift.Table.play f (Raw.program (if p then x else y)) m = if p then (l,false) else r := by
  split <;> assumption

attribute [local irreducible] burst

theorem within (k : Next) {q : ℕ} (bound : ∀ cv v alpha, (k cv v alpha).within q) :
    (game a k).within (678+q) := by
  rw [show 678+q = 1+(1+(675+(1+q))) by omega]
  unfold game
  refine burst_cost (n := 0) (q := 1+(675+(1+q))) _ _ _ _ _ (by decide) ?_
  intro r
  dsimp only
  refine guard_cost trivial ?_
  refine burst_cost (n := 0) (q := 675+(1+q)) _ _ _ _ _ (by simp [fields_len]) ?_
  intro t
  refine burst_cost (n := 674) (q := 1+q) _ _ _ _ _ (by decide) ?_
  intro w
  refine guard_cost trivial ?_
  refine burst_cost (n := 0) (q := q) _ _ _ _ _ (by simp [fields_len]) ?_
  intro z
  exact guard_cost (bound _ _ _) trivial

variable (f : Channel.Table) (m : RawLog)

def start := Bridge.respond a.cv
def j := Bridge.mix f (start a) a.x a.y
def wKey := Bridge.weights f (j a f)
def trial := Bridge.mask f (wKey a f) a.mu a.i
def u := (Bridge.responseSplit (stream f (start a) 0)).1
def ad := (Bridge.mixingSplit (stream f (j a f) 0)).1
def w := (Bridge.weightsSplit (stream f (wKey a f) 674)).1
def result := (Bridge.alphaSplit (stream f (trial a f) 0)).1
def v : Composition.Batch :=
  ⟨⟨a.plan,u a f,a.x,a.y⟩,(ad a f).1,(ad a f).2,Weights.place (w a f),a.mu⟩

def first := recorded f m (start a) 0
def second := recorded f (first a f m) (j a f) 0
def third := recorded f (second a f m) (wKey a f) 674
def fourth := recorded f (third a f m) (trial a f) 0

def play (k : Next) :=
  if u a f = 0 then (first a f m,false) else
  if a.i.toNat ≥ 2^16 then (third a f m,false) else
  if (result a f).1 = 0 ∧ (result a f).2 ≠ 0 then
    Drift.Table.play f (Raw.program (k (Bridge.resume f (trial a f)) (v a f) (result a f).2)) (fourth a f m)
  else (fourth a f m,false)

theorem play_eq (k : Next) (ok : Sampling.Consistent f m) :
    Drift.Table.play f (Raw.program (game a k)) m = play a f m k := by
  unfold game play u
  rw [burst_play _ _ _ _ _ f (by decide) (b := start a) rfl ok]
  refine guard_play rfl ?_
  have c₁ : Sampling.Consistent f (first a f m) := Channel.consistent f ok _
  have c₂ : Sampling.Consistent f (second a f m) := Channel.consistent f c₁ _
  have c₃ : Sampling.Consistent f (third a f m) := Channel.consistent f c₂ _
  have pair : Channel.block ⟨Bridge.resume f (start a),Entry.fields [a.x,a.y],[]⟩ 0 0 =
      j a f := Prod.ext rfl (Bridge.pack_pair ..)
  have mu : Channel.block ⟨Bridge.resume f (wKey a f),Entry.fields [a.mu],[]⟩ 8
      (a.i.toBitVec.setWidth 64) = trial a f := Prod.ext rfl (Bridge.tag_one ..)
  erw [burst_play _ _ _ _ _ f (by simp [fields_len]) pair c₁,
    burst_play _ _ _ _ _ f (by decide) (b := wKey a f) rfl c₂]
  refine guard_play rfl ?_
  erw [burst_play _ _ _ _ _ f (by simp [fields_len]) mu c₃]
  unfold finish
  dsimp only
  by_cases yes : (result a f).1 = 0 ∧ (result a f).2 ≠ 0
  · erw [ite_eq_left yes,ite_eq_left yes]
    rfl
  erw [ite_eq_right yes,ite_eq_right yes]
  rfl

variable {f m a}

theorem accepted {k : Next} {l : RawLog} (ok : Sampling.Consistent f m)
    (run : Drift.Table.play f (Raw.program (game a k)) m = (l,true)) :
    u a f ≠ 0 ∧ a.i.toNat < 2^16 ∧ (result a f).1 = 0 ∧ (result a f).2 ≠ 0 ∧
    Drift.Table.play f (Raw.program (k (Bridge.resume f (trial a f)) (v a f) (result a f).2))
      (fourth a f m) = (l,true) := by
  rw [play_eq _ _ _ _ ok,play] at run
  split at run
  · simp at run
  rename_i active
  split at run
  · simp at run
  rename_i small
  split at run
  · rename_i passed
    exact ⟨active,lt_of_not_ge small,passed.1,passed.2,run⟩
  simp at run

theorem replays {g : Context} {k : Next} {d : Draft} {next : Continue}
    (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (game a k)) m = (g.raw,true))
    (pos : Live g a.cv (bridge g.stamp g.pin next d))
    (plan : d (label (start a)) = a.plan) (origin : a.plan.origin = label (start a)) :
    BridgePlayed g (start a) (v a g.table) a.i (result a g.table).2 ∧
    Live g (Bridge.resume g.table (trial a g.table)) (next (v a g.table) (result a g.table).2) ∧
    Drift.Table.play g.table (Raw.program (k (Bridge.resume g.table (trial a g.table))
      (v a g.table) (result a g.table).2)) (fourth a g.table m) = (g.raw,true) := by
  obtain ⟨nz,_,pass,active,after⟩ := accepted ok run
  have last : fourth a g.table m <+: g.raw := by
    have pre := extends_log g.table (Raw.program (k (Bridge.resume g.table (trial a g.table))
      (v a g.table) (result a g.table).2)) (fourth a g.table m)
    rw [after] at pre
    exact pre
  have h₃ : third a g.table m <+: g.raw := (Channel.log_prefix _ _ _).trans last
  have h₂ : second a g.table m <+: g.raw := (Channel.log_prefix _ _ _).trans h₃
  have h₁ : first a g.table m <+: g.raw := (Channel.log_prefix _ _ _).trans h₂
  have reads : BridgeReads g (start a) (v a g.table) a.i (result a g.table).2 :=
    ⟨origin,Logged.of_recorded ok h₁,rfl,nz,Logged.of_recorded (g.consistent.before h₁) h₂,
     rfl,Logged.of_recorded (g.consistent.before h₂) h₃,rfl,
     Logged.of_recorded (g.consistent.before h₃) last,Prod.ext pass rfl,active⟩
  exact ⟨(reads.replays plan pos).1,(reads.replays plan pos).2,after⟩

end Crossing
end Ironwood.Boundary.Simulator.Flow
