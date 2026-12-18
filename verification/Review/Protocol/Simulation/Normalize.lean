import Review.Protocol.Simulation.Released

/-! The sampler returns refusal on its missing publication mass. Scoring
only publications gives a lower bound on each Boolean outcome. Applying
that bound to both answers avoids a second charge for refusal. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open OuterProof (full average)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 370000
attribute [local irreducible] Finset.expect full Batching.nonces released SearchTape.draw

open Prefix.Rank

variable {A : Type} (start : Algo Online.Oracle A) (h : Online.Log)

private theorem total (f g : Online.Log → A → ℝ) (ok : ∀ h a, f h a + g h a = 1) :
    start.expect h f + start.expect h g = 1 := by
  induction start generalizing h with
  | done => apply ok
  | query i next ih =>
    simp only [Algo.expect]
    split
    · apply ih
    · simp only [← expect_add_distrib,ih,Fintype.expect_const]

private theorem totalMean {I : Type} [Fintype I] [Nonempty I] {f g : I → ℝ}
    (ok : ∀ i, f i + g i = 1) : (𝔼 i, f i) + 𝔼 i, g i = 1 := by
  rw [← expect_add_distrib]
  exact (expect_congr rfl (fun i _ => ok i)).trans (Fintype.expect_const _)

private def flip (p : Algo Online.Oracle Bool) := p.bind (fun b => .done (!b))

private theorem calls (p : Algo Online.Oracle Bool) :
    Reference.maxCalls (flip p) = Reference.maxCalls p := by
  unfold flip
  induction p with
  | done => rfl
  | query k next ih => simp only [Algo.bind,Reference.maxCalls,ih]

private theorem both (p : Algo Online.Oracle Bool) :
    Prefix.yes h p + Prefix.yes h (flip p) = 1 := by
  unfold Prefix.yes flip
  rw [Algo.expect_bind]
  apply total
  intro l b
  cases b <;> simp [Algo.expect]

private theorem runTotal (d : Digest) (s : Sampler Message h) (after : Follow) :
    s.run d after + s.run d (fun d y => flip (after d y)) = 1 := by
  apply totalMean
  intro i
  cases s.draw i with
  | none => apply both
  | some z => rcases z with ⟨m,l⟩; apply both

private theorem runLe (d : Digest) (s : Sampler Message h) (after : Follow) :
    s.published d after ≤ s.run d after := by
  unfold Sampler.published Sampler.run
  apply expect_le_expect
  intro i _
  cases s.draw i with
  | none => exact (OuterProof.boundedDraws _ _ _ (by intro _ b; cases b <;> simp)).1.1
  | some z => rcases z with ⟨m,l⟩; exact le_rfl

variable {C : R1CS.ChipCircuit} (kernel : Certified C)
    (placement : A → Placement.Checked) (input : A → Security.Public)
    (witness : A → R1CS.Witness C.numWords)
    (observe : A → Follow) (parent : Privacy.Trees.Parent)

private def simulated (dims : Dimensions C) :=
  start.expect [] fun h a => 𝔼 d,
    (sampler (binary dims (input a)) (input a) d h parent (placement a)).run d (observe a)

variable (valid : ∀ a, (placement a).Satisfies C.toInstance kernel.certificate.publicSize
      (input a) (witness a)) (q : ℕ) (budget : Reference.maxCalls start + q ≤ 2^63)
    (cap : ∀ a d out, Reference.maxCalls (observe a d out) ≤ q)

include valid budget cap in
private theorem upper :
    realView kernel.dimensions start placement input witness observe -
      simulated start placement input observe parent kernel.dimensions ≤ 977 / 2^128 := by
  refine le_trans (sub_le_sub_left ?_ _) (abs_le.mp
    (releasedBound kernel start placement input witness observe parent valid q budget cap)).2
  apply Algo.expect_mono
  intro h a
  apply expect_le_expect
  intro d _
  rw [sampled]
  apply runLe

include valid budget cap in
theorem normalized :
    |realView kernel.dimensions start placement input witness observe -
      simulated start placement input observe parent kernel.dimensions| ≤ 977 / 2^128 := by
  let other := fun a d y => flip (observe a d y)
  have bound := upper start kernel placement input witness other parent valid q budget
    (fun a d y => (calls _).le.trans (cap a d y))
  have real : realView kernel.dimensions start placement input witness observe +
      realView kernel.dimensions start placement input witness other = 1 := by
    apply total
    intro h a
    iterate 3 apply totalMean; intro _
    apply total
    intro l y
    exact both l _
  have ideal : simulated start placement input observe parent kernel.dimensions +
      simulated start placement input other parent kernel.dimensions = 1 := by
    apply total
    intro h a
    apply totalMean
    intro d
    exact runTotal h d _ _
  exact abs_le.mpr ⟨by linarith only [bound,real,ideal],
    upper start kernel placement input witness observe parent valid q budget cap⟩

theorem zeroKnowledge (kernel : Certified C) :
    ZeroKnowledge kernel.dimensions kernel.certificate.publicSize := by
  -- Raw compression supplies the three trees. The indexed-leaf parent
  -- parameter of the field plan is unused in this experiment.
  let parent : Privacy.Trees.Parent := fun _ _ => 0
  refine ⟨fun p x h d => sampler (binary kernel.dimensions x) x d h parent p,?_⟩
  intro A start placement input witness observe covers valid q budget cap
  exact normalized start kernel placement input witness observe parent
    (fun a => (placement a).of_cover kernel (input a) (witness a) (covers a) (valid a))
    q budget cap

end Review.Protocol.Recovery
