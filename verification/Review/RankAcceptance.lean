import Review.RankRelease

/-! Withhold on failed rank without a retry. Every other published
proof runs on the same Recovery verifier and populated oracle. -/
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
attribute [local irreducible] Attempt.prove InnerSender.send independent
variable (x : Security.Public) (p : Placement.Checked) (after : Follow)
    {C : R1CS.ChipCircuit} (dims : Dimensions C) (w : R1CS.Witness C.numWords)

def failure :=
  𝔼 r, 𝔼 m, 𝔼 id,
    (Review.prove dims p x w r m id >>= fun proof =>
      Check.need (release (some proof)) >>= fun q => check (key dims) p.layout x q).run.expect []
      (fun _ out => if out.isSome then 0 else 1)

private theorem add {A : Type} (q : Algo Online.Oracle A) (h : Online.Log) (f g : Online.Log → A → ℝ) :
    q.expect h (fun l a => f l a + g l a) = q.expect h f + q.expect h g := by
  induction q generalizing h with
  | done => rfl
  | query i next ih =>
    simp only [Algo.expect]
    split
    · apply ih
    · simp only [ih,expect_add_distrib]

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
include covers sat in
private theorem splitFailure :
    failure x p kernel.dimensions w =
      (𝔼 r, 𝔼 m, 𝔼 id, (Review.prove kernel.dimensions p x w r m id).run.expect [] refused) +
      observation x p denied kernel.dimensions w := by
  unfold failure observation RecoveryObserver.view
  rw [Algo.expect]
  simp only [← expect_add_distrib]
  apply expect_congr rfl
  intro r _
  apply expect_congr rfl
  intro m _
  apply expect_congr rfl
  intro id _
  rw [← add]
  let I := binary kernel.dimensions x
  let make := InnerSender.send I (p.rsBits w) r.1
  have ok := Attempt.correct kernel p x w covers sat r m make (InnerSender.honest I (p.rsBits w) r.1)
  dsimp only [Bind.bind,Check.bind]
  apply Algo.expect_bind_of_replay (Review.prove kernel.dimensions p x w r m id).run
  rintro h (_|proof) hit
  · simp [Algo.expect,refused,denied,select]
  obtain ⟨out,pass⟩ := Attempt.replay p.layout (p.rsWord w r + scatter m) make kernel.dimensions x
    ok id ([] ++ h) proof hit
  have eq := Algo.expect_of_replay (check (key kernel.dimensions) p.layout x proof).run _ (some out)
    pass (fun _ y => if y.isSome then 0 else 1)
  change (Check.need (release (some proof)) >>= fun q =>
    check (key kernel.dimensions) p.layout x q).run.expect _ _ = _
  by_cases allowed : Guard.Allowed proof.stages
  · simp only [release,Option.filter,allowed,decide_true,ite_true,denied,select,result,refused,
      Option.elim_some,Algo.expect,not_true,decide_false,Bool.false_eq_true,ite_false,zero_add]
    exact eq
  · simp only [release,Option.filter,allowed,decide_false,Bool.false_eq_true,ite_false,denied,select,result,
      refused,Option.elim_some,Algo.expect,not_false_eq_true,decide_true,ite_true,zero_add]
    rfl

include covers sat in
theorem acceptance : failure x p kernel.dimensions w ≤ 9216 / 100000 := by
  rw [splitFailure x p w kernel covers sat]
  refine le_trans (add_le_add (b := 289 / (2:ℝ)^128) ?_ (rankCharge x p w kernel covers sat)) ?_
  · apply expect_le univ_nonempty
    intro r _
    apply expect_le univ_nonempty
    intro m _
    let I := binary kernel.dimensions x
    let order := InnerSender.order I (p.rsBits w) r.1
    refine (Attempt.refusal p.layout I (p.rsWord w r + scatter m)
      (InnerSender.send I (p.rsBits w) r.1) order.unique x []).trans ?_
    have loss := order.loss
    norm_num [Sender.unitLoss] at loss
    simp only [List.length_nil,Nat.cast_zero,zero_div,add_zero]
    exact (add_le_add_left loss _).trans (by norm_num)
  · exact (add_le_add_left (by norm_num) Tests.positionLoss).trans Tests.rounded

end Review.Prefix.Rank
