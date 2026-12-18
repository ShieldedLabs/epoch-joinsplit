import Review.Proof.Backward
import Review.Knowledge

/-! The outer argument alone. The prover chooses the first commitment and
the equation, including the target. The decoder sees neither the equation
nor the prover's messages. It must recover a table satisfying the equation
and agreeing with the first commitment as frozen at first exposure. -/
noncomputable section
namespace Review.OuterProof
open Ironwood Boundary Outer Outer.Family Online DriftLab Check
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5000

structure Statement where
  first : Stamp
  claim : Claim

structure Proof where
  second : Stamp
  third : Stamp
  stages : Stages

def verifier (x : Statement) (p : Proof) : Check Online.Oracle Exits := do
  let points ← atKey (.first x.first) (ask (O := Online.Reply (.first x.first)) .entry)
  verifyStages x.first p.second p.third points x.claim p.stages

def valid (x : Statement) (h : Online.Log) (w : Composition.Word) :=
  x.claim.holds w ∧ First.schedule.cutoff <
    (Finset.univ.filter fun i : First.Position =>
      one h x.first i = some (fun j => encode (w j) i.val)).card

structure Observation where
  exits : Exits
  history : Commitment.History

private theorem outer_le (h : Online.Log) : Online.bound h ≤ Composition.ceiling h.length := by
  have nonneg {Q : Type} {O : Q → Type} (r : Q → ℝ) (pos : ∀ i, 0 ≤ r i)
      (l : DriftLab.Log O) : 0 ≤ DriftLab.Log.weightedCount r l := by
    induction l with
    | nil => exact le_refl 0
    | cons e l ih => exact add_nonneg (pos e.input) ih
  apply le_trans _ (Composition.bound_le h)
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  cases i with
  | inner a p => exact nonneg Composition.rate (fun _ => by unfold Composition.rate; positivity) _
  | bridge a p => exact nonneg Composition.price (fun k => by cases k <;> norm_num [Composition.price]) _
  | _ => exact le_refl 0

private theorem control {s : Setup} (ok : Online.Valid s) {X : Type}
    (run : Algo Online.Oracle X) (bad : Online.Log → X → Prop)
    (cover : ∀ h out, run.replay h = some out → bad h out →
      Commitment.Safe Commitment.LaneCodec.iv (raw h) → hits h < 1 → Online.Failure s h) :
    run.prob bad ≤ Composition.ceiling (Reference.maxCalls run) := by
  let event := fun h => ∃ out, run.replay h = some out ∧ bad h out
  have bound := Online.knowledge_of_safe ok (bad := event)
    (fun h safe early ⟨out,seen,miss⟩ => cover h out seen miss safe early) run
  have budget := Reference.spend run []
  rw [List.length_nil,zero_add] at budget
  refine le_trans ?_ (bound.trans ((run.expect_mono _ _ _ (fun l _ => outer_le l)).trans budget))
  exact run.prob_le_of_replay fun _ out seen miss => ⟨out,seen,miss⟩

private theorem agreement (x : Statement) (h : Online.Log) (w : Composition.Word)
    (hw : (RS.entryView (one h x.first) RS.primary).valid x.claim w) : valid x h w := by
  refine ⟨hw.1,lt_of_lt_of_le hw.2 (Finset.card_le_card ?_)⟩
  intro i hi
  have eq := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change (one h x.first i).map (Binary.Path.start (F := Inner.GF128)).apply = some (fun j => RS.primary.encode (w j) i) at eq
  have start : (one h x.first i).map (Binary.Path.start (F := Inner.GF128)).apply = one h x.first i := by
    cases one h x.first i <;> rfl
  exact start.symm.trans (eq.trans (congrArg some (funext fun j =>
    (encode_eq (s := First.schedule) (by decide) (by decide) (w j) i).symm)))

theorem knowledge :
    ∃ extract : Observation → Composition.Word,
      Cost Observation.history (exitInputs Observation.exits) extract (2^54) ∧
      FailureBound (fun x p => (verifier x p).run) fun x z h =>
        valid x h (extract ⟨z,raw h⟩) := by
  have cost : Cost Observation.history (exitInputs Observation.exits) (Backward.table Observation.history Observation.exits)
      Backward.price := by
    apply Backward.cost <;> apply Cost.input <;>
      simp only [exitInputs,Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto
  refine ⟨_,cost.pad ((Nat.le_add_right _ _).trans Backward.small),?_⟩
  intro adversary run failure
  apply control (Setup.valid Setup.standard)
  intro h out seen miss safe early
  unfold run at seen
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at seen
  obtain ⟨⟨x,p⟩,_,verified⟩ := seen
  rw [Algo.replay_bind,Option.bind_eq_some_iff] at verified
  obtain ⟨_|z,ok,eq⟩ := verified
  · cases eq
    exact False.elim miss
  cases eq
  change Pass h (verifier x p) z at ok
  simp only [verifier,pass_bind,pass_key,pass_ask] at ok
  obtain ⟨points,entry,played⟩ := ok
  obtain ⟨i,j,k,accepted,saved⟩ := stages_ok entry played
  let t := p.stages.transcript x.first p.second p.third x.claim i j k
  refine ⟨t,accepted,?_⟩
  rintro ⟨w,found,hw⟩
  apply miss
  change valid x h (Online.backward Setup.standard z (z.trees (Commitment.treeLog (raw h))))
  rw [Reference.recover_table safe early saved found]
  exact agreement x h w hw

end Review.OuterProof
