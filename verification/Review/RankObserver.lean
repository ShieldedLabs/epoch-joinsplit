import Review.RankAcceptance

/-! The observer sees the session identifier even on refusal. Erasing the
proof everywhere gives a witness-independent reference experiment. -/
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

def erased : Follow := fun d _ => after d none

theorem center (h : Online.Log) :
    executed x p (guarded after) dims w h - (𝔼 d, yes h (after d none)) =
      executed x p (only after) dims w h - executed x p (only (erased after)) dims w h := by
  have base : executed x p (erased after) dims w h = 𝔼 d, yes h (after d none) := by
    simp only [executed,erased,hiddenQueries,yes,
      Fintype.expect_const]
  rw [← base]
  simp only [executed,← expect_sub_distrib,expectDiff]
  apply expect_congr rfl
  intro r _
  apply expect_congr rfl
  intro m _
  apply expect_congr rfl
  intro d _
  apply congrArg
  funext l out
  unfold guarded only erased
  cases release out <;> simp

variable (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w)
variable (cap : ∀ id out, Reference.maxCalls (after id out) ≤ 2^63)

include covers sat cap in
private theorem centered (parent : Privacy.Trees.Parent) :
    |(observation x p (guarded after) kernel.dimensions w - 𝔼 d, yes [] (after d none)) -
      (simulator x p (only after) kernel.dimensions parent -
       simulator x p (only (erased after)) kernel.dimensions parent)| ≤ 3270 / 2^128 := by
  have law : observation x p (guarded after) kernel.dimensions w - (𝔼 d, yes [] (after d none)) =
      observation x p (only after) kernel.dimensions w -
        observation x p (only (erased after)) kernel.dimensions w :=
    center x p after kernel.dimensions w []
  rw [law,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add
    (releasedPrivacy x p after w kernel covers sat parent (fun d a => cap d (some a)))
    (releasedPrivacy x p (erased after) w kernel covers sat parent (fun d _ => cap d none))).trans ?_)
  norm_num

variable {A : Type} (start : Algo Online.Oracle A) (observe : A → Follow)

def session := RecoveryObserver.view dims start (fun _ => p) (fun _ => x) (fun _ => w)
  (fun a => guarded (observe a)) Algo.expect

theorem delay :
    session x p dims w start observe =
      observation x p (guarded fun d out => start.bind fun a => observe a d out) dims w := by
  unfold session observation RecoveryObserver.view
  rw [Algo.expect,← OuterProof.commute]
  apply expect_congr rfl
  intro r _
  rw [← OuterProof.commute]
  apply expect_congr rfl
  intro m _
  rw [← OuterProof.commute]
  apply expect_congr rfl
  intro d _
  simpa only [Algo.expect_bind,guarded] using exchangeQueries (Review.prove dims p x w r m d).run
    [] start (fun a out => guarded (observe a) d out) (fun b => if b then 1 else 0)

include covers sat in
theorem indistinguishable (w' : R1CS.Witness C.numWords)
    (sat' : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w')
    (budget : ∀ d out, Reference.maxCalls (start.bind fun a => observe a d out) ≤ 2^63) :
    |session x p kernel.dimensions w start observe -
      session x p kernel.dimensions w' start observe| ≤ 6540 / 2^128 := by
  let parent : Privacy.Trees.Parent := fun a _ => a
  let f : Follow := fun d out => start.bind fun a => observe a d out
  have a := centered x p f w kernel covers sat budget parent
  have b := centered x p f w' kernel covers sat' budget parent
  rw [abs_sub_comm] at b
  have diff := (abs_sub_le _ _ _).trans (add_le_add a b)
  rw [sub_sub_sub_cancel_right] at diff
  rw [delay,delay]
  exact diff.trans (by norm_num)

end Review.Prefix.Rank
