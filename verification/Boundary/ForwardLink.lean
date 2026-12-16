import Boundary.ForwardPlan

/-! The two links use only the next root, anchor values, position
draw and disclosure length. The bound uses the worst sibling count. -/
noncomputable section
namespace Ironwood.Boundary.Inventory.Forward
open DriftLab Folding Security FieldStream Ironwood.Inner Ironwood.Outer Binary
open Simulator Simulator.Flow Simulator.Flow.Project
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable (f : Channel.Table) (s : Outer.Schedule) (b : Shape)

def windowCost := Opening.count s (s.logN*s.queries) / 4 + 1

def window (d : Digest) (w : WireIn) (n : ℕ) (short : n ≤ s.logN*s.queries) :
    Plan (windowCost s) (Option (Digest × WireIn)) :=
  match w.take (Opening.count s n) with
  | none => .ret none
  | some (x,v) =>
    match v.nonce (2^32) with
    | none => .ret none
    | some (i,t) =>
      ((frame (Format.forMix _) d x (BitVec.ofNat 64 i.val)).bind fun k =>
        (Plan.ask (key k 0)).map fun a => some (a.1,t)).widen (by
          change Opening.count s n / 4 + 1 ≤ Opening.count s (s.logN*s.queries) / 4 + 1
          unfold Opening.count; omega)

@[simp] theorem window_eq (d : Digest) (w : WireIn) (n : ℕ) (h : n ≤ s.logN*s.queries) :
    run f (window s d w n h) = disclosure f s d w n := by
  unfold window disclosure
  cases w.take (Opening.count s n) with
  | none => rfl
  | some a =>
    obtain ⟨x,v⟩ := a
    dsimp only [bind,Option.bind_some]
    cases v.nonce (2^32) with
    | none => rfl
    | some z => simp only [Plan.widen_eq,Plan.bind_eq,frame_eq,Plan.map_eq,Plan.ask_eq]; rfl

abbrev sampleCost := b.anchors / 4 + (9 + windowCost s)

def positions (width : s.logN ≤ 64) (d : Digest) (w : WireIn) (y : Fin b.anchors → GF128) :
    Plan (sampleCost s b) (Option (Digest × WireIn)) :=
  match w.nonce (2^32) with
  | none => .ret none
  | some (i,u) =>
    (frame (Format.vector b.anchors) d y (BitVec.ofNat 64 i.val)).bind fun k =>
    (counters k 9).bind fun r =>
      match Verifier.Query.draw width s.queries r with
      | none => .ret none
      | some (e,p) =>
        if h : p.card = s.queries then
          window s e u (Opening.siblings (p.orderEmbOfFin h).toEmbedding) (Opening.short _)
        else .ret none

@[simp] theorem positions_eq (width : s.logN ≤ 64) (d : Digest) (w : WireIn)
    (y : Fin b.anchors → GF128) :
    run f (positions s b width d w y) = sample f (b := b) width d w y := by
  unfold positions sample
  cases w.nonce (2^32) with
  | none => rfl
  | some a =>
    obtain ⟨i,u⟩ := a
    have eq (k : Block) : (fun j : Fin 9 => f (key k j.val)) = (Counters.group f).1 k := rfl
    erw [Plan.bind_eq,frame_eq,Plan.bind_eq,counters_eq,eq]
    dsimp only [bind,Option.bind_some]
    cases Verifier.Query.draw width s.queries ((Counters.group f).1
      ((Format.vector b.anchors).block f d y (BitVec.ofNat 64 i.val))) with
    | none => rfl
    | some a =>
      obtain ⟨e,p⟩ := a
      dsimp only [Option.bind_some]
      by_cases h : p.card = s.queries
      · rw [dite_eq_left h,dite_eq_left h]; exact window_eq ..
      · rw [dite_eq_right h,dite_eq_right h]; rfl

def jump (width : s.logN ≤ 64) (d : Digest) (w : WireIn) :
    Plan (1 + sampleCost s b) (Option (Digest × WireIn × Project.EntryData b)) :=
  match w.digest with
  | none => .ret none
  | some (root,t) =>
    let k := anchor ⟨d,root⟩
    match t.take b.anchors with
    | none => .ret none
    | some (y,u) =>
      (Plan.ask (key k 0)).bind fun a =>
        (positions s b width a.1 u y).map fun z => z.map fun (e,v) => (e,v,⟨k,y⟩)

@[simp] theorem jump_eq (width : s.logN ≤ 64) (d : Digest) (w : WireIn) :
    run f (jump s b width d w) = Project.link f s b width d w := by
  unfold jump Project.link
  cases w.digest with
  | none => rfl
  | some a =>
    obtain ⟨root,t⟩ := a
    dsimp only [bind,Option.bind_some]
    cases t.take b.anchors with
    | none => rfl
    | some z =>
      simp only [Plan.bind_eq,Plan.ask_eq,Plan.map_eq,positions_eq,Option.bind_some,
        Option.map_eq_bind,Bridge.resume]
      rfl

end Ironwood.Boundary.Inventory.Forward
