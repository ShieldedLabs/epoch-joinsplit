import Boundary.Projection

/-! A replay is a bounded tree of requests to the existing index.
Only the interpreter can access the table. Every ask costs a probe,
including duplicates and misses. -/
noncomputable section
namespace Ironwood.Boundary.Inventory.Forward
open DriftLab Folding Security FieldStream Ironwood.Inner Ironwood.Outer Binary
open Simulator Simulator.Flow Simulator.Flow.Project
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500

structure Plan (n : ℕ) (A : Type) where
  game : Game A
  cap : game.within n

variable {A B : Type} {n m : ℕ} (f : Channel.Table)

def run (p : Plan n A) := Project.eval f p.game

def measure : Game A → A × ℕ
  | .done x => (x,0)
  | .ask k g => let (x,r) := measure (g (f k)); (x,r+1)

theorem measured (p : Plan n A) :
    (measure f p.game).1 = run f p ∧ (measure f p.game).2 ≤ n := by
  obtain ⟨g,h⟩ := p
  change (measure f g).1 = Project.eval f g ∧ (measure f g).2 ≤ n
  induction g generalizing n with
  | done => exact ⟨rfl,Nat.zero_le _⟩
  | ask k g ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨eq,le⟩ := ih (f k) (h _)
      simp only [measure, Project.eval, eq, Nat.succ_le_succ_iff, le, and_self]

namespace Plan
def ret (a : A) : Plan n A := ⟨.done a,trivial⟩
def ask (k : Key) : Plan 1 Answer := ⟨.ask k Game.done,fun _ => trivial⟩
def bind (p : Plan n A) (k : A → Plan m B) : Plan (n+m) B :=
  ⟨Front.chain (fun a => (k a).game) p.game, Front.chain_cost p.cap (fun a => (k a).cap)⟩
def map (p : Plan n A) (g : A → B) : Plan n B := p.bind (m := 0) fun a => ret (g a)
def next (p : Plan n (Option A)) (k : A → Plan m (Option B)) : Plan (n+m) (Option B) :=
  p.bind fun a => (a.map k).getD (ret none)
def widen (p : Plan n A) (le : n ≤ m) : Plan m A := ⟨p.game, Squeeze.weaken p.cap le⟩

@[simp] theorem ret_eq (a : A) : run f (ret (n := n) a) = a := rfl
@[simp] theorem ask_eq (k : Key) : run f (ask k) = f k := rfl
@[simp] theorem bind_eq (p : Plan n A) (k : A → Plan m B) :
    run f (p.bind k) = run f (k (run f p)) := Project.chain ..
@[simp] theorem map_eq (p : Plan n A) (g : A → B) :
    run f (p.map g) = g (run f p) := bind_eq ..
@[simp] theorem next_eq (p : Plan n (Option A)) (k : A → Plan m (Option B)) :
    run f (p.next k) = (run f p).bind (fun a => run f (k a)) := by
  rw [next,bind_eq]; cases run f p <;> rfl
@[simp] theorem widen_eq (p : Plan n A) (le : n ≤ m) : run f (p.widen le) = run f p := rfl
end Plan

def counters (b : Block) (n : ℕ) : Plan n (Fin n → Answer) :=
  ⟨FieldStream.read b 0 n Game.done, FieldStream.read_cost b 0 n _ (q := 0) (fun _ => trivial)⟩

@[simp] theorem counters_eq (b : Block) (n : ℕ) :
    run f (counters b n) = fun j => f (key b j.val) := by
  dsimp only [run,counters]
  rw [← Project.play f _ (Project.empty f),FieldStream.read_eq f _ _ _ _ (Project.empty f)]
  simp only [Raw.program, Table.play, zero_add]

def spine (d : Digest) : (xs : List Chain.Step) → Plan xs.length Digest
  | [] => .ret d
  | b::bs => ((Plan.ask (d,b.1,0,64,b.2)).bind fun a => spine a.1 bs).widen (by simp [Nat.add_comm])

@[simp] theorem spine_eq (d : Digest) (xs : List Chain.Step) :
    run f (spine d xs) = Chain.run f d xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons b bs ih => simp only [spine,Plan.widen_eq,Plan.bind_eq,Plan.ask_eq,ih]; rfl

def absorb : (n : ℕ) → Digest → (Fin n → Chunk) → Plan n Digest
  | 0,d,_ => .ret d
  | n+1,d,x => ((Plan.ask (absorbKey d (x 0))).bind fun a =>
      absorb n a.1 (Fin.tail x)).widen (by omega)

theorem absorb_eq (d : Digest) (x : Fin n → Chunk) :
    run f (absorb n d x) = (absorbPath f n d x).1 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp only [absorb,Plan.widen_eq,Plan.bind_eq,Plan.ask_eq,ih]; rfl

def frame (a : Format A m) (d : Digest) (x : A) (i : BitVec 64) : Plan a.blocks Block :=
  let y := a.toFields x
  (absorb a.blocks d (Frame.full y)).map fun cv =>
    Channel.block ⟨cv,Frame.suffix (Frame.last y),[]⟩ m i

@[simp] theorem frame_eq (a : Format A m) (d : Digest) (x : A) (i : BitVec 64) :
    run f (frame a d x i) = a.block f d x i := by
  simp only [frame,Plan.map_eq,absorb_eq,Format.block,Frame.family,Frame.prepare f _ _ a.fit]
  rfl

end Ironwood.Boundary.Inventory.Forward
