import Boundary.Compression.TaggedGame

/-! Run a deterministic table reader and the raw channel in lockstep.
An accepting prefix also specifies where every alternative continuation
starts, with the same log and the same output. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Forward
open Drift Security FieldStream Speculation Ironwood.Inner
open scoped Classical
set_option maxHeartbeats 670000
set_option maxRecDepth 5200

abbrev Send (A : Type) := Digest → A → Game Bool
abbrev Part (A : Type) := Send A → Game Bool
abbrev Result (A : Type) := Option (Digest × A)
variable {A B : Type} {f : Channel.Table} {g : Part A} {out : Result A}

def run (f : Channel.Table) (g : Game Bool) (m : RawLog) := Drift.Table.play f (Raw.program g) m

def Reads (f : Channel.Table) (g : Part A) (out : Result A) :=
  ∀ {k m l}, Sampling.Consistent f m → run f (g k) m = (l,true) →
    ∃ d x p, out = some (d,x) ∧ Sampling.Consistent f p ∧ run f (k d x) p = (l,true) ∧
      ∀ k', run f (g k') m = run f (k' d x) p

theorem give (d : Digest) (a : A) : Reads f (fun k => k d a) (some (d,a)) :=
  fun {_ m _} ok hit => ⟨d,a,m,rfl,ok,hit,fun _ => rfl⟩

theorem refuse : Reads f (fun _ : Send A => .done false) none := by
  intro k m l _ hit
  cases (show false = true from congrArg Prod.snd hit)

def seq (a : Result A) (next : Digest → A → Result B) :=
  a.bind fun y => next y.1 y.2

theorem Reads.seq {prog : Digest → A → Part B} {res : Digest → A → Result B}
    (h : Reads f g out) (tail : ∀ d x, Reads f (prog d x) (res d x)) :
    Reads f (fun k => g (fun d x => prog d x k)) (Forward.seq out res) := by
  intro k m l ok hit
  obtain ⟨d,x,p,head,prior,rest,eq⟩ := h ok hit
  obtain ⟨v,y,q,last,c,play,same⟩ := tail d x prior rest
  rw [head]
  exact ⟨v,y,q,last,c,play,fun k' => (eq _).trans (same k')⟩

theorem Reads.transform (h : Reads f g out) (change : A → B) :
    Reads f (fun k => g (fun d x => k d (change x)))
      (Forward.seq out (fun d x => some (d,change x))) :=
  h.seq fun d x => give d (change x)

open Tagged (good block)

def sample (f : Channel.Table) (s : Stage) (t : Channel.State) (i : UInt16) :
    Result (Fin s.count → GF128) :=
  let b := block s t i
  if good s (f (key b 0)) then some (Bridge.resume f b,(s.coins f b).2) else none

theorem draw (s : Stage) (t : Channel.State) (i : UInt16) :
    Reads f (Tagged.draw s (block s t i)) (sample f s t i) := by
  intro k m l ok hit
  rw [run,Tagged.draw_eq _ _ _ _ ok] at hit
  unfold sample
  dsimp only
  split at hit
  · rename_i work
    rw [ite_eq_left work]
    refine ⟨_,_,_,rfl,Channel.consistent _ ok _,hit,?_⟩
    intro k'
    rw [run,Tagged.draw_eq _ _ _ _ ok,ite_eq_left work]
    rfl
  · simp at hit

theorem segment (s : Stage) (cv : Digest) (xs : Channel.Bytes) (i : UInt16)
    {t : Channel.State} (eq : Channel.absorb f (Channel.empty cv) xs = t) :
    Reads f (Tagged.game s cv xs i) (sample f s t i) := by
  intro k m l ok hit
  have same (k : Tagged.Next s) : run f (Tagged.game s cv xs i k) m =
      run f (Tagged.draw s (block s t i) k) (Channel.log f m t.calls) := by
    subst t
    exact Channel.receive_eq f (fun a => Tagged.draw s (block s a i) k) (Channel.empty cv) xs ok
  rw [same] at hit
  obtain ⟨d,x,p,h,c,u,next⟩ := draw s t i (Channel.consistent _ ok _) hit
  exact ⟨d,x,p,h,c,u,fun k' => (same k').trans (next k')⟩

theorem short (s : Stage) (cv : Digest) (xs : Channel.Bytes) (i : UInt16) (fit : xs.length ≤ 56) :
    Reads f (Tagged.game s cv xs i) (sample f s ⟨cv,xs,[]⟩ i) := by
  apply segment
  rw [Channel.chunk _ _ _ (by simp [Channel.empty]; omega)]
  rfl

end Ironwood.Boundary.Simulator.Flow.Forward
