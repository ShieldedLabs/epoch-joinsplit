import Review.PathDraw

/-! One unguarded Recovery attempt with no prior calls. The observer
can query the populated oracle after release or refusal. The simulator
scores only releases, so we charge all real refusals. -/
noncomputable section
namespace Review.Prefix
open DriftLab Ironwood Boundary OuterProof Fields Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] full Finset.expect Batching.nonces released SearchTape.draw
attribute [local irreducible] Review.prove Attempt.prove InnerSender.send independent

theorem distance {A : Type} (p : Algo Online.Oracle A) (h : Online.Log)
    (f g b : Online.Log → A → ℝ) (ok : ∀ l y, |f l y - g l y| ≤ b l y) :
    |p.expect h f - p.expect h g| ≤ p.expect h b := by
  induction p generalizing h with
  | done a => exact ok h a
  | query i next ih =>
    simp only [Algo.expect]
    split
    · apply ih
    · exact OuterProof.average _ _ _ fun i => ih i _

variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
    {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)

def observation :=
  RecoveryObserver.view dims (.done ()) (fun _ => p) (fun _ => x) (fun _ => w)
    (fun _ => after) Algo.expect

def releases :=
  𝔼 id, 𝔼 m, 𝔼 r, seen (Review.prove dims p x w r m id) []
    fun l proof => yes l (after id (some proof))

theorem reorderThree {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (f : A → B → D → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 d, f a b d) = 𝔼 d, 𝔼 b, 𝔼 a, f a b d := by
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem refusal :
    |observation x p after dims w - releases x p after dims w| ≤ 289 / 2^128 := by
  unfold observation RecoveryObserver.view releases
  rw [Algo.expect]
  conv_lhs => arg 1; rhs; rw [reorderThree]
  apply uniform
  intro r
  apply uniform
  intro m
  let I := binary dims x
  let word := p.rsWord w r + scatter m
  let make := InnerSender.send I (p.rsBits w) r.1
  have order := InnerSender.order I (p.rsBits w) r.1
  let f := fun id l (out : Option Reference.Proof) => out.elim 0 (fun a => yes l (after id (some a)))
  have bound (id l a) : yes l (after id a) ∈ Set.Icc (0:ℝ) 1 :=
    (boundedDraws _ _ _ (by intro _ y; cases y <;> simp)).1
  have swap := Attempt.challenges p.layout I word make order.unique x [] f (by
    rintro id l (_|a)
    · simp [f]
    · exact bound id l (some a))
  simp only [List.length_nil,Nat.cast_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at swap
  unfold Review.prove seen
  erw [← swap]
  refine (OuterProof.average _ _ (fun d => (Attempt.prove p.layout I word make x d).run.expect [] refused) ?_).trans ?_
  · intro d
    apply distance
    rintro l (_|a)
    · change |yes l (after d none) - 0| ≤ 1
      rw [sub_zero,abs_of_nonneg (bound d l none).1]
      exact (bound d l none).2
    · simp only [f,Option.elim_some,yes,sub_self,abs_zero,refused,le_refl]
  · refine (Attempt.refusal p.layout I word make order.unique x []).trans ?_
    have loss := order.loss
    norm_num [Sender.unitLoss] at loss
    simp only [List.length_nil,Nat.cast_zero,zero_div,add_zero]
    exact (add_le_add_left loss _).trans (by norm_num)

def simulator (parent : Privacy.Trees.Parent) :=
  let I := binary dims x
  𝔼 id, sample I fun s t => pathSim x id [] I p.layout s t after parent

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
    (cap : ∀ id proof, Reference.maxCalls (after id (some proof)) ≤ 2^63)

include covers sat in
theorem releaseLaw :
    let I := binary kernel.dimensions x
    releases x p after kernel.dimensions w =
      𝔼 id, sample I fun s t => 𝔼 v, 𝔼 α,
        masked x id [] I p.layout (s.word I p w) s t after v α := by
  intro I
  unfold releases
  apply expect_congr rfl
  intro id _
  simp only [fun m => prepare x id [] (fun l proof => yes l (after id (some proof))) p w m kernel covers sat]
  exact draw I x id [] p w after

include covers sat cap in
theorem releaseBound (parent : Privacy.Trees.Parent) :
    |releases x p after kernel.dimensions w - simulator x p after kernel.dimensions parent| ≤
      1 / 2^128 + testLoss := by
  rw [releaseLaw x p after w kernel covers sat]
  unfold simulator
  apply uniform
  intro id
  let I := binary kernel.dimensions x
  have pos : 0 ≤ testLoss := by
    unfold testLoss Fields.failure Fields.loss
    repeat' apply expect_nonneg; intro _ _
    split <;> norm_num
  apply sampleBound _ (by positivity)
  intro s nz t
  exact pathBound x id I p.layout (s.word I p w) s t after parent
    (valid p s kernel x w covers sat nz) (cap id)

include covers sat cap in
theorem recoveryPrivacy (parent : Privacy.Trees.Parent) :
    |observation x p after kernel.dimensions w - simulator x p after kernel.dimensions parent| ≤
      9216 / 100000 := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (refusal x p after kernel.dimensions w)
    (releaseBound x p after w kernel covers sat cap parent)).trans ?_)
  have loss := Tests.testLoss_le.trans (add_le_add_right Tests.positionLoss_le _)
  linarith only [loss]

end Review.Prefix
