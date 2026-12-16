import Boundary.ProjectFold
import Boundary.ProjectLink

/-! The third stage also carries the 27 anchor evaluations. Only the
last probe contributes fresh equations to the terminal linear system.
A successful replay determines its unique solution before the final
nonce, position draw, opening or running-claim check. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Project
open DriftLab Folding Security FieldStream Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 840000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500

open Third (shape)
variable (f : Channel.Table) {n : ℕ}

def Recent : ℕ → Type
  | 0 => Σ k, Fin k → Evaluation GF128 7 0
  | _+1 => Unit

structure Pending (n : ℕ) where
  path : Binary.Path GF128 shape.depth n
  anchors : Fin shape.anchors → Evaluation GF128 shape.m n
  recent : Recent n

def save : {n : ℕ} → State GF128 shape n → Recent n
  | 0, x => ⟨x.count,x.fresh⟩
  | _+1, _ => ()

def pending (x : State GF128 shape n) : Pending n := ⟨x.path,x.anchors,save x⟩

def start (a : EntryData shape) : Pending shape.depth :=
  ⟨.start,fun i => ⟨a.points f i,a.values i⟩,()⟩

def probe : {n : ℕ} → Move shape n → Recent n
  | 0, m =>
    let r := m.scalar f
    let p := (Split.probes shape 0).read f m.probe
    ⟨5,fun i => ⟨p i,(1-r)*(m.reply i).1+r*(m.reply i).2⟩⟩
  | _+1, _ => ()

def track (m : Move shape n) (a : Pending (n+1)) : Pending n :=
  ⟨push f m a.path,fun i => (a.anchors i).advance (m.header.slopes i) (m.scalar f),probe f m⟩

theorem track_eq {D : Type} {O : D → Type} (lane : Lane shape O)
    (m : Move shape n) (x : State GF128 shape (n+1)) :
    track f m (pending x) = pending (m.next f lane x) := by
  have e : probe f m = save (m.next f lane x) := by
    cases n with
    | zero => simp only [probe,save,Move.next,advance,Move.scalar,challenge]; rfl
    | succ => rfl
  rw [track,pending,pending,e]
  simp only [push,Move.scalar,Move.next,advance,challenge]
  rfl

def Solves (a : Pending 0) (t : Terminal.Tail GF128) (col : Last.Column) :=
  let p : Σ k, Fin k → Evaluation GF128 7 0 := a.recent
  (Terminal.split col).2 = t ∧ (∀ i, (a.anchors i).holds col) ∧ ∀ i, (p.2 i).holds col

theorem unique (x : Pipe.C) (t : Terminal.Tail GF128) (col : Last.Column)
    (recov : Terminal.reconstruct x t = some col) :
    ∀ c, Solves (pending x) t c ↔ c = col := by
  have ok := (Terminal.reconstruct_iff x t col).mp recov
  intro c
  constructor
  · intro held
    exact Option.some.inj (((Terminal.reconstruct_iff x t c).mpr ⟨ok.1,held⟩).symm.trans recov)
  · rintro rfl
    exact ok.2

theorem terminal {X : Type} {x : Pipe.C} {cv root : Digest} {w : WireIn}
    {go : Last.End X} {z : X}
    (h : eval f (Last.game (Format.vector 96) x root go cv w) = some z) :
    ∃ t v, w.take 96 = some (t,v) ∧ x.count = 5 ∧ ∃ u col, z = go u col ∧
      ∀ c, Solves (pending x) t c ↔ c = col := by
  dsimp only [Last.game] at h
  split at h
  · contradiction
  rename_i t v taken
  split at h
  · rw [Query.game,receive] at h
    contradiction
  rename_i col solved
  refine ⟨t,v,taken,((Terminal.reconstruct_iff x t col).mp solved).1.1,?_⟩
  rw [Query.game,receive] at h
  split at h
  · contradiction
  rw [chain,Query.proceed.eq_def] at h
  split at h
  · contradiction
  dsimp only [ordered] at h
  split at h
  · unfold Last.authenticate at h
    obtain ⟨a,u,_,_,done⟩ := opening f h
    dsimp only [Last.check] at done
    rw [receive] at done
    split at done
    · exact ⟨_,col,(Option.some.inj done).symm,unique x t col solved⟩
    · exact nomatch (show none = some z from done)
  · exact nomatch (show none = some z from h)

end Ironwood.Boundary.Simulator.Flow.Project
