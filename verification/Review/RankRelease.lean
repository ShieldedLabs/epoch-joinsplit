import Review.RankPath

/-! Compare the joint event of release and a positive observation.
The same rank predicate filters the simulated and the real proof. -/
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
attribute [local irreducible] Review.prove Attempt.prove InnerSender.send independent
variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
    {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)

theorem onSuccess (stop : ∀ id, after id none = .done false) :
    observation x p after dims w = releases x p after dims w := by
  have eq := RecoveryObserver.replace dims (.done ()) (fun _ => p) (fun _ => x)
    (fun _ => w) (fun _ => after)
  simp only [Reference.maxCalls,Nat.cast_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at eq
  unfold observation releases
  rw [eq,RecoveryObserver.view,Algo.expect,reorderThree]
  apply expect_congr rfl
  intro id _
  apply expect_congr rfl
  intro m _
  apply expect_congr rfl
  intro r _
  unfold seen
  apply congrArg
  funext h out
  cases out
  · simp [stop,Algo.expect]
  · rfl

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)

include covers sat in
theorem releasedPrivacy (parent : Privacy.Trees.Parent)
    (cap : ∀ id a, Reference.maxCalls (after id (some a)) ≤ 2^63) :
    |observation x p (only after) kernel.dimensions w -
      simulator x p (only after) kernel.dimensions parent| ≤ 1635 / 2^128 := by
  rw [onSuccess _ _ _ _ _ (fun _ => rfl),releaseLaw _ _ _ w kernel covers sat]
  unfold simulator
  apply uniform
  intro id
  apply sampleBound _ (by norm_num)
  intro s nz t
  exact path _ _ _ _ _ _ s t _ (cap id) Cache.empty parent (valid p s kernel x w covers sat nz)

theorem sample_le {b : ℝ} (pos : 0 ≤ b) (I : Circuit)
    (f : Path → Batching.Tape → ℝ) (ok : ∀ s t, f s t ≤ b) :
    sample I f ≤ b := by
  unfold sample
  apply expect_le univ_nonempty
  intro y _
  have aux {Q A : Type} {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
      (q : Algo O A) (pay : Log O → A → ℝ) (le : ∀ l a, pay l a ≤ b) : logged q pay ≤ b := by
    induction q generalizing pay with
    | done => apply le
    | query i next ih =>
      rw [logged]
      exact expect_le univ_nonempty fun a _ => ih a _ (fun l x => le _ x)
  unfold released
  apply aux
  rintro l (_|r)
  · exact pos
  rw [Option.elim_some]
  apply expect_le univ_nonempty
  intro u _
  split
  · apply expect_le univ_nonempty
    intro ad _
    apply Guard.search_le pos
    apply ok
  · exact pos

include covers sat in
theorem rankCharge :
    observation x p denied kernel.dimensions w ≤ Tests.positionLoss := by
  rw [onSuccess _ _ _ _ _ (fun _ => rfl),releaseLaw _ _ _ w kernel covers sat]
  have pos : 0 ≤ Tests.positionLoss := by
    unfold Tests.positionLoss Tests.miss
    apply expect_nonneg
    intro _ _
    split <;> simp
  apply expect_le univ_nonempty
  intro id _
  apply sample_le pos
  intro s t
  simpa only [portion,Bool.false_eq_true,ite_false] using
    rankLoss x id (binary kernel.dimensions x) p.layout (s.word (binary kernel.dimensions x) p w) s t [] false

end Review.Prefix.Rank
