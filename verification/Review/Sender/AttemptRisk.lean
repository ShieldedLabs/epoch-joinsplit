import Review.Sender.AttemptDraws

/-! Conditional completeness on the shared typed oracle. Charge the
actual inner program's refusal probability, three field losses for
the bridge and 255 for the outer folds. Count the prior log once. -/
noncomputable section
namespace Review.Attempt
open Drift Ironwood Boundary Check Composition OuterProof Outer Online
open FiatShamir.Blake3 (Digest)
open Outer.Family (slice)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
open Finset Sender
attribute [local irreducible] Tree.build Finset.expect

variable (L : Layout) (I : Circuit) (w : Word) (make : InnerProgram)

private theorem finishLoss (tree : FirstTree) (a : Stamp) (pin : EntryPin) (m : InnerProof)
    (r : Batching.Result) (h : Online.Log) :
    loss (finish L I w tree a pin m r) h ≤ 255 * unitLoss := by
  unfold finish
  refine stageLoss _ _ _ _ (d := 247 * unitLoss) (by exact nofun)
    (fun y => (plain First.shape).ready y.exit) ?_ ?_
  · intro pay cap ok
    refine (startRisk Routes.Closed (plain First.shape) full.first (by decide) fullEnough.1
      _ _ _ _ _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 247) unitPos) cap ok).trans ?_
    simp only [Test.failure,plain,not_true_eq_false,ite_false]
    norm_num [First.schedule,First.shape,unitLoss]
  intro y good l
  rw [mapLoss]
  exact laterLoss full fullEnough w tree a (pin,y) l good

private theorem innerLoss (pay : InnerProof × Plan → ℝ) {b : ℝ}
    (pos : 0 ≤ b) (ok : ∀ z, pay z ≤ b) :
    risk make pay ≤ risk make (fun _ => 0) + b := by
  unfold risk
  induction make.run with
  | done y =>
    cases y with
    | none => exact le_add_of_nonneg_right pos
    | some z => simpa only [mean,Option.elim_some,zero_add] using ok z
  | query k f ih =>
    simp only [mean]
    refine (expect_le_expect fun i _ => ih i).trans ?_
    rw [expect_add_distrib,Fintype.expect_const]

private theorem entryLoss (a : Stamp) (h : Online.Log)
    (f : EntryPin → Check Online.Oracle Reference.Proof) {b : ℝ}
    (rest : ∀ p l, loss (f p) l ≤ b) : loss (useAlgo (entry w a) >>= f) h ≤ b := by
  unfold loss
  dsimp only [entry,Check.useAlgo,Bind.bind,Check.bind,Algo.bind]
  rw [independent,ite_eq_right (show branch (.first a) ≠ none from nofun)]
  exact expect_le univ_nonempty fun _ _ => rest _ _

private theorem sendLoss (tree : FirstTree) (a : Stamp) (h : Online.Log) :
    loss (send L I w make (finish L I w) tree a) h ≤ risk make (fun _ => 0) + 258 * unitLoss := by
  apply entryLoss
  intro pin l
  refine stageLoss _ _ _ _ (d := 258 * unitLoss) (by exact nofun) (fun _ => True) ?_ ?_
  · intro pay _ ok
    exact innerLoss _ _ (mul_nonneg (by norm_num) unitPos) (fun z => ok z trivial)
  rintro ⟨m,z⟩ _ l
  refine stageLoss _ _ _ _ (d := 255 * unitLoss) (by exact nofun) (fun _ => True) ?_ ?_
  · intro pay _ ok
    refine (Batching.bound _ _ _ (mul_nonneg (by norm_num) unitPos)
      (fun r => ok r trivial)).trans ?_
    exact le_of_eq (by ring)
  exact fun r _ => finishLoss L I w tree a _ m r

theorem independentRefusal (x : Security.Public) (h : Online.Log) (d : Digest) :
    independent (prove L I w make x d).run h refused ≤
      risk make (fun _ => 0) + 258 / 2^128 := by
  rw [← mul_one_div]
  dsimp only [prove,firstTree,commit]
  exact rawLoss _ _ _ fun _ _ => sendLoss L I w make _ _ _

theorem refusal (unique : Sender.unique (fun _ => True) make.run)
    (x : Security.Public) (h : Online.Log) :
    (𝔼 d, (prove L I w make x d).run.expect h refused) ≤
      risk make (fun _ => 0) + 258 / 2^128 + (h.length : ℝ) / 2^256 := by
  have diff := challenges L I w make unique x h (fun _ => refused) (by
    intro _ _ y
    cases y <;> simp [refused])
  refine (sub_le_iff_le_add'.mp (abs_le.mp diff).2).trans (add_le_add_left ?_ _)
  apply expect_le univ_nonempty
  intro d _
  exact independentRefusal L I w make x h d

theorem complete {C : R1CS.ChipCircuit} (d : Dimensions C) (x : Security.Public)
    (unique : Sender.unique (fun _ => True) make.run)
    (ok : Correct L (binary d x) w make) (h : Online.Log) :
    (𝔼 id, (prove L (binary d x) w make x id >>= fun p => check (key d) L x p).run.expect h
      (fun _ out => if out.isSome then 0 else 1)) ≤
      risk make (fun _ => 0) + 258 / 2^128 + (h.length : ℝ) / 2^256 := by
  refine le_trans ?_ (refusal L (binary d x) w make unique x h)
  apply expect_le_expect
  intro id _
  apply le_of_eq
  apply Algo.expect_bind_of_replay (prove L (binary d x) w make x id).run
  rintro t (_|p) hit
  · rfl
  obtain ⟨out,accepted⟩ := replay L w make d x ok id (h ++ t) p hit
  exact Algo.expect_of_replay (check (key d) L x p).run _ (some out) accepted
    (fun _ y => if y.isSome then 0 else 1)

end Review.Attempt
