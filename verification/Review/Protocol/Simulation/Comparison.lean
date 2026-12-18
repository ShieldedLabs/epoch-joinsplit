import Review.Protocol.Simulation.Disclosure
import Review.Protocol.Availability
import Review.Simulation.PathDraw

/-! The sender already performs its own scalar checks. Apply the field
privacy theorem on good tapes, charging the entire exceptional set once.
No identification of the two implementations of the tests is needed. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open OuterProof (full average)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
attribute [local irreducible] Finset.expect full Batching.nonces released SearchTape.draw

open Drift.Folding Outer Commitment Fields.Tests
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

private theorem allTapes (o : Query.Sender) (f g : Digest → TapeDraw → ℝ)
    (unit : ∀ d z, |f d z - g d z| ≤ 1)
    (pass : |(𝔼 d, 𝔼 z, if Protocol.release o z then f d z else 0) -
      (𝔼 d, 𝔼 z, if Protocol.release o z then g d z else 0)| ≤ 95 / 2^128) :
    |(𝔼 d, 𝔼 z, f d z) - 𝔼 d, 𝔼 z, g d z| ≤
      95 / 2^128 + 𝔼 z : TapeDraw, miss (Protocol.Pass o z) := by
  let good := fun d z => if Protocol.release o z then f d z - g d z else 0
  have cut : |𝔼 d, 𝔼 z, good d z| ≤ 95 / 2^128 := by
    simp only [← expect_sub_distrib] at pass
    have eq (d z) : good d z = (if Protocol.release o z then f d z else 0) -
        (if Protocol.release o z then g d z else 0) := by
      unfold good; split <;> simp
    simp only [eq]
    exact pass
  have bad : |𝔼 d, 𝔼 z, (f d z - g d z - good d z)| ≤ 𝔼 z : TapeDraw, miss (Protocol.Pass o z) := by
    refine (abs_expect_le ..).trans (expect_le univ_nonempty ?_)
    intro d _
    refine (abs_expect_le ..).trans (expect_le_expect ?_)
    intro z _
    by_cases h : Protocol.Pass o z
    · simp [good,Protocol.release,miss,h]
    · simpa [good,Protocol.release,miss,h] using unit d z
  simp only [expect_sub_distrib] at bad
  rw [abs_le] at cut bad ⊢
  constructor <;> linarith only [cut.1,cut.2,bad.1,bad.2]

variable (x : Security.Public) (h : Online.Log) (I : Circuit) (L : Layout)
  (w : Word) (s : Prefix.Path) (t : Batching.Tape) (after : Follow)
  (k : Controls) (y : Winners) (d : Digest)

def actual (z : TapeDraw) :=
  𝔼 m, trees x d h I L (w + scatter m) s t after (k.sender y) z

def synthetic (z : TapeDraw) :=
  let c := s.claim I L
  let o := k.sender y
  𝔼 m, withSim (Online.raw h) (plan o (Honest.scalar d) c z).tape (c.dummy + scatter m)
    (watchPath x d h I L s t after o z)

variable {q : ℕ} (cap : ∀ d out, Reference.maxCalls (after d (some out)) ≤ q)

include cap in
theorem unit (z : TapeDraw) :
    |actual x h I L w s t after k y d z - synthetic x h I L s t after k y d z| ≤ 1 :=
  fixedPlan (Online.raw h) (s.claim I L) w (plan (k.sender y) (Honest.scalar d) (s.claim I L) z)
    (watchPath x d h I L s t after (k.sender y) z) (mixedPath _ _ _ _ _ _ _ _ _ _ (cap d))
    (fun _ _ => Forest.maskedUnit _ _ _ _ _)

private theorem splitId (pay : Digest → ℝ) :
    (𝔼 d, pay d) = 𝔼 t, 𝔼 a : F, pay (LaneCodec.bits a,t) :=
  (Honest.uniform pay).trans (expect_comm _ _ _)

include cap in
theorem tapes (prior : Prefix.Cache h q)
    (valid : ∀ m, (s.claim I L).claim.holds (w + scatter m)) :
    |(𝔼 y, 𝔼 d, 𝔼 z, actual x h I L w s t after k y d z) -
      𝔼 y, 𝔼 d, 𝔼 z, synthetic x h I L s t after k y d z| ≤ 510 / 2^128 := by
  refine (average _ _ (fun y => 95 / 2^128 + 𝔼 z : TapeDraw, miss (Protocol.Pass (k.sender y) z)) ?_).trans ?_
  · intro y
    refine allTapes (k.sender y) _ _ (fun d z => unit _ _ _ _ _ _ _ _ _ _ _ cap z) ?_
    rw [splitId,splitId]
    unfold actual trees synthetic
    simp only [Honest.scalar,Equiv.symm_apply_apply]
    apply Prefix.uniform
    intro b
    exact rawPrivacy (Online.raw h) (s.claim I L) w (k.sender y) 0 (fun a z =>
      watchPath x (LaneCodec.bits a,b) h I L s t after (k.sender y) z)
      (fun m => (Equation.claim_iff _ _).mp (valid m)) prior.clean prior.safe prior.budget
      (fun _ z => mixedPath _ _ _ _ _ _ _ _ _ z (cap _))
  rw [expect_add_distrib,Fintype.expect_const]
  have aux := refusal k
  unfold Bound at aux
  rw [← univ_product_univ,expect_product,Nat.cast_ofNat] at aux
  exact (add_le_add_right aux _).trans (by norm_num)

end Review.Protocol.Recovery
