import Review.RecoveryPrivacy
import Review.Availability

/-! Restrict the observer to releases passing the public rank test.
The reconstructed proof exposes exactly the openings used by the test,
even after insertion of the two local search histories. -/
noncomputable section
namespace Review.Prefix.Rank
open DriftLab Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw
open Commitment
open Outer Binary Folding Privacy.RS.Concrete in
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

def release (out : Option Reference.Proof) :=
  out.filter fun p => decide (Guard.Allowed p.stages)

def only (after : Follow) : Follow := fun id out =>
  (release out).elim (.done false) fun p => after id (some p)

def result (pass : Bool) (ok : Prop) := if pass then ok else ¬ok

def select (pass : Bool) : Follow := fun _ out =>
  .done (out.elim false fun p => decide (result pass (Guard.Allowed p.stages)))

abbrev denied := select false

def portion (pass : Bool) :=
  if pass then 1 - Tests.positionLoss else Tests.positionLoss

private theorem mixedNonneg {q : ℕ} {f : History → ℝ} (ok : Mixed q f) (r : History) :
    0 ≤ f r := by
  obtain ⟨u,D,_,law⟩ := ok
  rw [law]
  apply expect_nonneg
  intro i _
  induction D i generalizing r with
  | done y => cases y <;> simp [Algo.expect]
  | query j next ih =>
    rw [Algo.expect]
    split
    · apply ih
    · exact expect_nonneg fun a _ => ih a _

private theorem empty {A : Type} (p : Algo FiatShamir.Blake3.Answer A) (r : History) :
    p.expect r (fun _ _ => 0) = 0 := by
  induction p generalizing r with
  | done => rfl
  | query i next ih =>
    rw [Algo.expect]
    split
    · apply ih
    · simp only [ih,Fintype.expect_const]

variable (x : Security.Public) (id : Digest) (I : Circuit) (L : Layout)
  (w : Word) (s : Path) (t : Batching.Tape) (after : Follow)
  (o : Query.Sender) (z : Query.Draws Query.OOD.count)
  (cap : ∀ p, Reference.maxCalls (after id (some p)) ≤ 2^63)

include cap in
theorem limited (p : Reference.Proof) :
    Reference.maxCalls (only after id (some p)) ≤ 2^63 := by
  unfold only
  cases release (some p)
  · simp [Reference.maxCalls]
  · apply cap

include cap in
private theorem noRelease (bad : ¬ o.FullRank) (d : Concrete.View) (a : OuterProof.Tree 20)
    (b : OuterProof.Tree 18) (e : OuterProof.Tree 17) (r : History) :
    watchPath x id [] I L s t (publish (only after)) o z d a b e r = 0 := by
  unfold watchPath
  apply le_antisymm
  · apply Guard.watch_le _ _ _ _ _ _ _ _ _ _ _ _ le_rfl
    intro p eq l u
    have refused : release (some (s.proof I z.weights z.alpha t d.1 p)) = none := by
      have ng : ¬Guard.Allowed (s.proof I z.weights z.alpha t d.1 p).stages := mt eq.mp bad
      simp [release,ng]
    have stop : publish (only after) z.alpha id (some (s.proof I z.weights z.alpha t d.1 p)) =
        .done false := by
      unfold publish
      split
      · simp [only,refused]
      · rfl
    revert u
    rw [stop]
    simp [Post.run,Algo.expect]
  · exact mixedNonneg (watchMixed _ _ _ _ _ _ _ _ (fun _ =>
      publishCap id (only after) (limited id after cap) _ _) _ _ _ _) _

theorem charge (h : Online.Log) (pass : Bool) :
    trees x id h I L w s t (publish (select pass)) o z ≤
      (if result pass o.FullRank then 1 else 0) := by
  unfold trees
  dsimp only
  apply Guard.oracle_le; intro r₁ a
  apply Guard.oracle_le; intro r₂ b
  apply Guard.oracle_le; intro r₃ e
  unfold watchPath
  apply Guard.watch_le _ _ _ _ _ _ _ _ _ _ _ _ (by split <;> simp)
  intro p eq l u
  have same (μ : F) : publish (select pass) z.alpha id (some (s.proof I z.weights z.alpha t μ p)) =
      .done (if z.alpha ≠ 0 then decide (result pass o.FullRank) else false) := by
    unfold publish
    split
    · change Algo.done (decide (result pass (Guard.Allowed p.2.stages))) = _
      simp [eq]
    · rfl
  revert u
  rw [same]
  by_cases ok : result pass o.FullRank <;> simp [Post.run,Algo.expect,ok]
  split <;> simp

include cap in
theorem path (parent : Privacy.Trees.Parent)
    (holds : ∀ m, (s.claim I L).claim.holds (w + scatter m)) :
    |(𝔼 v, 𝔼 α, masked x id [] I L w s t (only after) v α) -
      pathSim x id I L s t (only after) parent| ≤ 1635 / 2^128 := by
  rw [maskedMean _ _ _ _ _ _ _ _ _ parent,pathSim]
  apply uniform
  intro k
  let key := controls parent k
  by_cases good : Query.Sender.Eligible key.samples
  · let ε := fun y => 1 / (2:ℝ)^128 + loss (key.sender y) (s.claim I L)
    refine (OuterProof.average _ _ ε ?_).trans ?_
    · intro y
      exact pathPrivacy _ _ _ _ _ _ _ _ _ holds (publishCap id _ (limited id after cap))
    unfold ε
    rw [expect_add_distrib,Fintype.expect_const]
    exact (add_le_add_right (Tests.regular key _ good) _).trans (by norm_num)
  · have zero (y : Winners) := noRelease x id I L s t after (key.sender y)
    have none (y : Winners) (z : Query.Draws Query.OOD.count) :
        watchPath x id [] I L s t (publish (only after)) ((controls parent k).sender y) z =
          fun _ _ _ _ _ => 0 := by
      funext d a b e r
      exact zero y z cap good d a b e r
    simp only [trees,simulated,withSim,none,empty,Fintype.expect_const]
    norm_num

theorem portion_eq (pass : Bool) :
    portion pass = 𝔼 s : Choices, if result pass (Query.Sender.Eligible s.1) then (1:ℝ) else 0 := by
  unfold portion
  rw [Tests.positionLoss_eq]
  have test (a : Prop) : (if pass then 1 - Tests.miss a else Tests.miss a) =
      (if result pass a then (1:ℝ) else 0) := by
    cases pass <;> by_cases ok : a <;> simp [Tests.miss,result,ok]
  simp_rw [← test]
  split
  · simp only [expect_sub_distrib,Fintype.expect_const]
  · rfl

theorem rankLoss (h : Online.Log) (pass : Bool) :
    (𝔼 v, 𝔼 α, masked x id h I L w s t (select pass) v α) ≤ portion pass := by
  let parent : Privacy.Trees.Parent := fun a _ => a
  rw [maskedMean _ _ _ _ _ _ _ _ _ parent,portion_eq]
  apply expect_le_expect
  intro k _
  apply expect_le univ_nonempty
  intro y _
  apply expect_le univ_nonempty
  intro z _
  apply expect_le univ_nonempty
  intro m _
  exact charge _ _ _ _ _ _ _ ((controls parent k).sender y) z h pass

end Review.Prefix.Rank
