import Boundary.Compression

/-!
# Sufficient condition for an implementation

A successful execution exposes its ordered compression calls. Rejection can
stop anywhere. Compare on one fixed table, starting from any consistent log.
The extractor gets only the first-answer history, never the table.
-/
noncomputable section
namespace Ironwood.Boundary.Compression
open Drift Security
open scoped BigOperators Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

abbrev Accepts := Channel.Table → Public → Proof → List Key → Prop

def failure (accepts : Accepts) (e : Extractor) (u : Setup) (a : Security.Game (Public × Proof)) : ℝ :=
  𝔼 f : (∀ i, Raw.O i),
    let (m,x,π) := Drift.Table.play f (Raw.program a) []
    indicator (∃ calls, accepts f x π calls ∧
      ¬ extracts e u x π (Raw.history (Channel.log f m calls)))

def Refines (accepts : Accepts) (v : Verify) (u : Setup) : Prop :=
  ∀ f x π calls, accepts f x π calls → ∀ m, Sampling.Consistent f m →
    Drift.Table.play f (Raw.program (v u x π)) m = (Channel.log f m calls,true)

private theorem bind_play {X Y : Type} (f : Channel.Table) (p : Algo Raw.O X)
    (k : X → Algo Raw.O Y) (m : Log Raw.O) :
    let z := Drift.Table.play f p m
    Drift.Table.play f (p.bind k) m = Drift.Table.play f (k z.2) z.1 := by
  induction p generalizing m with
  | done => rfl
  | query i next ih =>
    simp only [Algo.bind,Drift.Table.play]
    split <;> apply ih

private theorem consistent {X : Type} (f : Channel.Table) (p : Security.Game X)
    (m : Log Raw.O) (ok : Sampling.Consistent f m) :
    Sampling.Consistent f (Drift.Table.play f (Raw.program p) m).1 := by
  induction p generalizing m with
  | done => exact ok
  | ask k next ih =>
    rw [Sampling.ask f _ _ _ ok]
    exact ih _ _ (Sampling.kept f ok _)

private theorem mono {T : Type} {s t : Finset T} {g h : T → ℝ} (eq : s = t)
    (le : ∀ f, g f ≤ h f) : (𝔼 f ∈ s, g f) ≤ 𝔼 f ∈ t, h f := by
  subst t
  exact Finset.expect_le_expect (fun f _ => le f)

theorem transfer {accepts : Accepts} {v : Verify} {e : Extractor} {u : Setup} {q : ℕ}
    (sound : Knowledge v u q e) (matchRun : Refines accepts v u)
    (a : Security.Game (Public × Proof)) (cap : a.within q) :
    failure accepts e u a ≤ knowledgeError q := by
  refine le_trans ?_ (sound a cap)
  rw [← Raw.combined v u a (fun l x π ok => ok = true ∧ ¬extracts e u x π l),
    Algo.prob,Drift.Table.law,failure]
  apply mono
  · ext; simp
  intro f
  have ok := consistent f a [] (by intro i y h; contradiction)
  simp only [Raw.run,bind_play]
  obtain ⟨m,x,π,eq⟩ := show ∃ m x π, Drift.Table.play f (Raw.program a) [] = (m,x,π) from
    ⟨_,_,_,rfl⟩
  rw [eq] at ok ⊢
  dsimp only at ok ⊢
  unfold indicator
  split
  · rename_i bad
    obtain ⟨calls,pass,miss⟩ := bad
    rw [matchRun f x π calls pass m ok]
    simp [Drift.Table.play,Function.uncurry,miss]
  · simp only [Function.uncurry]
    split <;> simp

end Ironwood.Boundary.Compression
