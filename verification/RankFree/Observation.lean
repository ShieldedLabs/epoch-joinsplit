import RankFree.Complete
import Review.Outer.Observer
import Review.Challenges.OnlineDraw

/-! From the actual Recovery sender to independent challenge draws.
The first observer can choose the statement, witness and placement. The
second sees the trial identifier and any publication, and may query the
same oracle even after a refusal. Only the comparison game scores refusals
as zero. This step retains the witness on both sides. -/
noncomputable section
namespace Review.LinkShear.Recovery
open Drift Ironwood Boundary Outer Online Finset
open OuterProof (independent average boundedDraws priorBound independentDistance refused)
open Sender (plain unitLoss)
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

private theorem project (p : Check Online.Oracle Receipt) (h : Online.Log) :
    independent (p >>= fun y => pure y.1).run h refused =
      independent p.run h (Honest.penalty (plain Third.shape)) := by
  change independent (p.run.bind _) h _ = _
  induction p.run generalizing h with
  | done y =>
    cases y with
    | none => rfl
    | some z =>
      change (0 : ℝ) = Honest.penalty (plain Third.shape) h (some z)
      simp [Honest.penalty, plain]
  | query k g ih => simp only [Algo.bind, independent, ih]

variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

attribute [local irreducible] InnerSender.send attempt Finset.expect

theorem observerAt (p : Placement.Checked) (x : Security.Public)
    (w : R1CS.Witness C.numWords) (r : Privacy.Bridge.Seeds) (m : Privacy.RS.Masks)
    (h : Online.Log) (score : Digest → Online.Log → Option Message → ℝ)
    (bounded : ∀ d l out, score d l out ∈ Set.Icc 0 1) :
    |(𝔼 d, (sender dims p x w r m d).run.expect h (score d)) -
     (𝔼 d, Fields.seen (sender dims p x w r m d) h fun l z => score d l (some z))| ≤
      466 / 2^128 + (h.length : ℝ) / 2^256 := by
  let I := binary dims x
  let word := p.rsWord w r + scatter m
  let inner := InnerSender.send I (p.rsBits w) r.1
  have order := InnerSender.order I (p.rsBits w) r.1
  have bound : risk inner (fun _ => 0) ≤ 31 * unitLoss := by
    simpa only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_ofNat] using order.loss
  have swap := Honest.freshBound (fun d => (sender dims p x w r m d).run)
    (fun d => OuterProof.returnMap _ Prod.fst _ (oncePerKey p.layout I word inner x order.unique d))
    h score bounded
  rw [add_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add swap ?_)
  refine (average _ _ (fun _ => 466 / 2^128) ?_).trans (Fintype.expect_const _).le
  intro d
  refine le_trans (b := independent (sender dims p x w r m d).run h refused) ?_ ?_
  · apply independentDistance
    rintro l (_|z)
    · simpa only [refused,Option.elim_none,sub_zero,abs_of_nonneg (bounded d l none).1] using
        (bounded d l none).2
    · simp only [Option.elim_some,sub_self,abs_zero,refused,le_refl]
  unfold sender prove
  rw [project]
  refine (attemptLoss p.layout I word inner (plain Third.shape) (Sender.plainBound _) le_rfl x d h).trans ?_
  unfold unitLoss at *
  linarith only [bound]

variable {A : Type} (start : Algo Online.Oracle A) (placement : A → Placement.Checked)
  (input : A → Security.Public) (witness : A → R1CS.Witness C.numWords)
  (observe : A → Digest → Option Message → Algo Online.Oracle Bool)

def realView :=
  start.expect [] fun h a => 𝔼 r, 𝔼 m, 𝔼 d,
    (sender dims (placement a) (input a) (witness a) r m d).run.expect h fun l out =>
      (observe a d out).expect l fun _ yes => if yes then 1 else 0

def releasedView :=
  start.expect [] fun h a => 𝔼 r, 𝔼 m, 𝔼 d,
    Fields.seen (sender dims (placement a) (input a) (witness a) r m d) h fun l z =>
      (observe a d (some z)).expect l fun _ yes => if yes then 1 else 0

/-- Charge the public trial identifier only once, across every stage.
Both games retain all compression calls and the shared history. -/
theorem observerBound :
    |realView dims start placement input witness observe -
     releasedView dims start placement input witness observe| ≤
      466 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  unfold realView releasedView
  refine (priorBound _ _ _ _ (466 / 2^128) ?_).trans (by simp)
  intro h a
  refine (average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro r
  refine (average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro m
  refine observerAt dims (placement a) (input a) (witness a) r m h
    (fun d l out => (observe a d out).expect l fun _ yes => if yes then 1 else 0) ?_
  intro d l out
  exact (boundedDraws _ _ _ (by intro _ yes; cases yes <;> simp)).1

end Review.LinkShear.Recovery
