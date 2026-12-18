import Review.Protocol.OuterView
import Review.Simulation.PriorCharge

/-! The initial table comes from any bounded typed oracle computation.
Its output can select every public parameter of the attempt. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary OuterProof Commitment Privacy.RS Privacy.RS.Concrete Finset
open Fields (Outcome)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 700000
attribute [local irreducible] Finset.expect

private theorem unit (o : Query.Sender) (c : Concrete.Claim) (ids : Trials)
    (input : Security.Public) (l : Online.Log) (observe : Digest → Outcome → Algo Online.Oracle Bool)
    (x : Composition.Word) {q : ℕ} (cap : ∀ d y, Reference.maxCalls (observe d y) ≤ q) :
    |real o c ids input l observe x - simulate o c ids input l observe| ≤ 1 := by
  unfold real simulate
  refine (OuterProof.average _ _ (fun _ => 1) ?_).trans (Fintype.expect_const _).le
  intro d
  refine (OuterProof.average _ _ (fun _ => 1) ?_).trans (Fintype.expect_const _).le
  intro z
  split
  · exact fixedPlan (Online.raw l) c x (plan o (Honest.scalar d) c z) _
      (watchMixed o c z ids input d l _ (cap d)) (fun _ _ => Forest.maskedUnit _ _ _ _ _)
  simp

/-- Prior queries and later observation share a budget. No safety
condition is imposed on the table obtained from those prior queries. -/
theorem adaptive {A : Type} (start : Algo Online.Oracle A)
    (o : A → Query.Sender) (c : A → Concrete.Claim) (ids : Trials)
    (input : A → Security.Public) (x : A → Composition.Word)
    (observe : A → Digest → Outcome → Algo Online.Oracle Bool)
    (valid : ∀ a m, (c a).lhs (x a + scatter m) = (c a).rhs)
    {q : ℕ} (budget : Reference.maxCalls start + q ≤ 2^63)
    (cap : ∀ a d y, Reference.maxCalls (observe a d y) ≤ q) :
    |start.expect [] (fun l a => real (o a) (c a) ids (input a) l (observe a) (x a)) -
     start.expect [] (fun l a => simulate (o a) (c a) ids (input a) l (observe a))| ≤
      95 / 2^128 + Raw.fee (Reference.maxCalls start) := by
  refine Prefix.priorCharge start _ _ le_rfl (by positivity) ?_
    (fun l a => unit _ _ _ _ l _ _ (cap a))
  intro l clean len a safe
  have sub : (Online.raw l).length ≤ l.length := List.length_filterMap_le _ _
  exact privacy _ _ _ _ l _ _ (valid a) (Outer.Family.clean l clean .raw) safe
    ((Nat.add_le_add_right (sub.trans len) q).trans budget) (cap a)

end Review.Protocol.Transcript
