import Boundary.ForwardPlan

/-! Each close supplies both the next chaining value and the fold scalar.
Only the last third-stage probe needs its other field coordinates. -/
noncomputable section
namespace Ironwood.Boundary.Inventory.Forward
open DriftLab Folding Security FieldStream Ironwood.Inner Ironwood.Outer Binary
open Simulator Simulator.Flow Simulator.Flow.Project
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable (f : Channel.Table) {s : Shape} {n : ℕ}

def moveCost (s : Shape) (n : ℕ) := (s.anchors+1)/4 + (1 + (s.fresh n * 2)/4)

def move (pos : 0 < s.workBits) (n : ℕ) (d : Digest) (w : WireIn) :
    Plan (moveCost s n) (Option (Project.Move s n × WireIn)) :=
  match w.message (Format.header s) with
  | none => .ret none
  | some (h,u) =>
    match u.message (Format.pairs s n pos) with
    | none => .ret none
    | some (e,v) =>
      match v.nonce (2^(s.workBits+7)) with
      | none => .ret none
      | some (i,t) =>
        (frame (Format.header s) d h 0).bind fun b =>
        (Plan.ask (key b 0)).bind fun a =>
        (frame (Format.pairs s n pos) a.1 e (BitVec.ofNat 64 i.val)).map fun close =>
          some (⟨h,b,e,close⟩,t)

theorem move_eq (pos : 0 < s.workBits) (d : Digest) (w : WireIn) :
    run f (move pos n d w) = Project.one f pos n d w := by
  unfold move Project.one
  cases w.message (Format.header s) with
  | none => rfl
  | some a =>
    obtain ⟨h,u⟩ := a
    dsimp only [bind,Option.bind_some]
    cases u.message (Format.pairs s n pos) with
    | none => rfl
    | some a =>
      obtain ⟨e,v⟩ := a
      dsimp only [Option.bind_some]
      cases v.nonce (2^(s.workBits+7)) with
      | none => rfl
      | some a =>
        obtain ⟨i,t⟩ := a
        erw [Plan.bind_eq,frame_eq,Plan.bind_eq,Plan.ask_eq,Plan.map_eq,frame_eq]
        change some (Project.Move.mk h (Lane.probeBlock f d h) e
          (Project.block f (Channel.empty (Bridge.resume f (Lane.probeBlock f d h)))
            ((Format.pairs s n pos).bytes e) s.workBits (BitVec.ofNat 64 i.val)), t) = _
        rw [Format.pair_bytes]
        rfl

variable {M : ℕ → Type} {extra : ℕ → ℕ}
abbrev Update (s : Shape) (M : ℕ → Type) (extra : ℕ → ℕ) :=
  ∀ {j}, Project.Move s j → GF128 → M (j+1) → Plan (extra j) (M j)

def foldCost (s : Shape) (extra : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => moveCost s j + (1 + (extra j + foldCost s extra j))

def folds (step : Update s M extra) (pos : 0 < s.workBits) :
    (j : ℕ) → Digest → WireIn → M j → Plan (foldCost s extra j) (Option (Digest × WireIn × M 0))
  | 0,d,w,a => .ret (some (d,w,a))
  | j+1,d,w,a =>
    (move pos j d w).next fun (m,t) =>
    (Plan.ask (key m.close 0)).bind fun r =>
    (step m (Verifier.Recovery.value r.2.1) a).bind fun z =>
    folds step pos j r.1 t z

theorem folds_eq (step : Update s M extra)
    (update : ∀ {j}, Project.Move s j → M (j+1) → M j)
    (eq : ∀ {j} (m : Project.Move s j) a, run f (step m (m.scalar f) a) = update m a)
    (pos : 0 < s.workBits) (d : Digest) (w : WireIn) (a : M n) :
    run f (folds step pos n d w a) = Project.stage f update pos n d w a := by
  induction n generalizing d w with
  | zero => rfl
  | succ n ih =>
    erw [folds,Plan.next_eq,move_eq,Project.stage]
    cases Project.one f pos n d w with
    | none => rfl
    | some pair =>
      obtain ⟨m,t⟩ := pair
      simp only [bind,Option.bind_some,Plan.bind_eq,Plan.ask_eq]
      erw [eq m a,ih]
      rfl

abbrev path (s : Shape) := Binary.Path GF128 s.depth
def advancePath (s : Shape) : Update s (path s) (fun _ => 0) :=
  fun _ r p => .ret (Binary.Path.push p r)

theorem path_eq (pos : 0 < s.workBits) (d : Digest) (w : WireIn) (a : path s n) :
    run f (folds (advancePath s) pos n d w a) = Project.stage f (Project.push f) pos n d w a :=
  folds_eq f (advancePath s) (Project.push f) (fun _ _ => rfl) pos d w a

open Third (shape)

def probeCost : ℕ → ℕ
  | 0 => (Split.probes shape 0).more + 1
  | _+1 => 0

def fresh : {j : ℕ} → Project.Move shape j → GF128 → Plan (probeCost j) (Recent j)
  | 0,m,r =>
    let spec := Split.probes shape 0
    (counters m.probe (spec.more+1)).map fun answers =>
      let p := (spec.iso answers).1
      ⟨5,fun i => ⟨p i,(1-r)*(m.reply i).1+r*(m.reply i).2⟩⟩
  | _+1,_,_ => .ret ()

def advanceLast : Update shape Pending probeCost := fun m r a =>
  (fresh m r).map fun recent =>
    ⟨a.path.push r,fun i => (a.anchors i).advance (m.header.slopes i) r,recent⟩

theorem last_eq (pos : 0 < shape.workBits) (d : Digest) (w : WireIn) (a : Pending n) :
    run f (folds advanceLast pos n d w a) = Project.stage f (track f) pos n d w a := by
  refine folds_eq f advanceLast (track f) ?_ pos d w a
  intro j m x
  rw [advanceLast,Plan.map_eq]
  cases j with
  | zero => erw [fresh,Plan.map_eq,counters_eq]; rfl
  | succ j => rfl

def pins := Split.points shape.m shape.depth shape.anchors
def initialPins (a : Project.EntryData shape) : Plan (pins.more+1) (Pending shape.depth) :=
  (counters a.key (pins.more+1)).map fun answers =>
    ⟨.start,fun i => ⟨(pins.iso answers).1 i,a.values i⟩,()⟩

theorem pins_eq (a : Project.EntryData shape) :
    run f (initialPins a) = Project.start f a := by
  rw [initialPins,Plan.map_eq,counters_eq]
  rfl

end Ironwood.Boundary.Inventory.Forward
