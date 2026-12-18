import Review.Sender.Attempt

/-! One fresh stamp covers the inner, bridge and folding calls together.
The entry key has already been consumed when the first fold starts.
Every raw compression call keeps its shared lookup behavior. -/
noncomputable section
namespace Review.Attempt
open Drift Ironwood Boundary Check Composition OuterProof Outer Online
open FiatShamir.Blake3 (Digest)
open Outer.Family (slice)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
variable (L : Layout) (I : Circuit) (w : Word) (make : InnerProgram)
  (unique : Sender.unique (fun _ => True) make.run)
attribute [local irreducible] Tree.build

include unique in
theorem once (tree : FirstTree) (a : Stamp) :
    OuterProof.once (fun k => branch k.1 = some a) (send L I w make (finish L I w) tree a).run := by
  unfold send
  refine ⟨rfl,fun points => ?_⟩
  dsimp only [Algo.bind]
  refine stageBind _ _ _ _ (by exact nofun) (fun i => ⟨rfl,nofun⟩) unique ?_
  rintro ⟨m,z⟩
  refine stageBind _ _ _ _ (by exact nofun) (fun i => ⟨⟨rfl,nofun⟩,nofun⟩)
    (Batching.once _ _ _ Batching.distinct) ?_
  intro r
  unfold finish
  apply scopedBind (.first a) _ _ _ (by exact nofun)
  · apply Sender.uniqueRounds _ _ fullDistinct.1
    intro k i h _
    refine ⟨⟨⟨rfl,?_⟩,nofun⟩,nofun⟩
    simp only [ne_eq,Sigma.mk.injEq,heq_eq_eq,true_and]
    rintro rfl
    cases h
  rintro (_|y)
  · trivial
  apply returnMap
  apply laterOnce full fullDistinct w tree a _ <;> intros <;>
    exact ⟨⟨⟨⟨rfl,nofun⟩,nofun⟩,nofun⟩,nofun⟩

variable (x : Security.Public) (h : Online.Log)

include unique in
theorem challenges (pay : Digest → Online.Log → Option Reference.Proof → ℝ)
    (bounded : ∀ d l y, pay d l y ∈ Set.Icc 0 1) :
    |(𝔼 d, (prove L I w make x d).run.expect h (pay d)) -
      (𝔼 d, independent (prove L I w make x d).run h (pay d))| ≤ (h.length : ℝ) / 2^256 := by
  have bound := trialBound x w h (fun t a => (send L I w make (finish L I w) t a).run)
    (fun _ a => pay a.state) (fun _ a => bounded a.state) (by
      intro t a l fresh
      apply replaceOnce _ _ _ (once L I w make unique t a)
      intro k used _
      cases e : l.lookup k with
      | none => rfl
      | some y => exact (fresh _ (Drift.Log.mem_of_lookup e) used).elim)
  have run (d : Digest) :
      (prove L I w make x d).run = (firstTree w).bind (fun t =>
        (send L I w make (finish L I w) t (Reference.stamp x ⟨d,t.digest⟩)).run) := by
    simp only [prove,Check.useAlgo,Check.bind,Bind.bind,Algo.bind_assoc,Algo.bind]
  simp only [run,Algo.expect_bind,firstTree,commit,rawThen]
  rw [commute,commute]
  exact bound

end Review.Attempt
