import Mathlib.Algebra.Order.Ring.Pow
import Review.FoldRisk
import Review.Terminal

/-! Each full work search has at least 128 blocks of as many trials
as there are tags. A block fails with probability at most one half. -/
noncomputable section
namespace Review.Sender
open DriftLab Binary Folding Ironwood Boundary Check Online Outer Inner Finset
open Review.OuterProof
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1000000

def unitLoss : ℝ := 1 / 2^128
theorem unitPos : 0 ≤ unitLoss := by unfold unitLoss; positivity

theorem searchLoss {m n : ℕ} [NeZero m] (enough : m * 128 ≤ n) :
    risk.miss m n ≤ unitLoss := by
  have pos : 0 ≤ 1 - 1 / (m : ℝ) := by simpa [risk.miss] using risk.miss_nonneg m 1
  have small : 1 - 1 / (m : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have big : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    have h := one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1 / m by positivity] :
      (-2:ℝ) ≤ 1 / m) m
    rw [mul_one_div,div_self (by exact_mod_cast NeZero.ne m : (m:ℝ) ≠ 0)] at h
    norm_num only at h
    exact h
  have half : (1 - 1 / (m : ℝ)) ^ m ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left big (pow_nonneg pos m)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg pos (by positivity)) (by nlinarith [sq_nonneg (1 / (m:ℝ))])
  refine (pow_le_pow_of_le_one pos small enough).trans ?_
  rw [pow_mul]
  unfold unitLoss
  simpa only [one_div,inv_pow] using pow_le_pow_left₀ (pow_nonneg pos m) half 128

variable {s : Schedule} {b : Shape}

theorem startRisk {D : Type} (O : D → Type) [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (test : Test b) (ids : List (Nonce b)) (depth : 0 < b.depth)
    (enough : 2^b.workBits * 128 ≤ ids.length)
    (claim : Binary.Sum GF128 b.m b.depth) (points : Pins GF128 b)
    (y : Fin b.anchors → GF128) (t : Table GF128 b.m b.depth)
    (pay : Result b b.depth → ℝ) {d : ℝ} (pos : 0 ≤ d) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ z, test.ready z.exit → pay z ≤ d) :
    risk (rounds O ids b.depth (Folding.start claim points y) t) pay ≤
      b.depth * (unitLoss + unitLoss) + test.failure points + d := by
  have c : cost b ids ≤ unitLoss + unitLoss := add_le_add_left (searchLoss enough) _
  have aux {n : ℕ} (x : State GF128 b n) (nz : Commitment.Projection.coefficient x.path ≠ 0)
      (t : Table GF128 b.m n) (pay : Result b n → ℝ) (cap : ∀ z, pay z ≤ 1)
      (ok : ∀ z, test.ready z.exit → pay z ≤ d) (hn : 0 < n) :
      risk (rounds O ids n x t) pay ≤
        n * (unitLoss + unitLoss) + test.failure (fun i => (x.pins i).point) + d := by
    cases n with
    | zero => cases hn
    | succ n =>
      exact (roundsRisk O test ids x t nz pay pos cap ok).trans
        (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left c (by positivity)) _) _)
  exact aux (Folding.start claim points y) one_ne_zero t pay cap ok depth

private theorem queryLoss {Q A : Type} {O : Q → Type} [∀ q, Fintype (O q)]
    [Fintype A] [Nonempty A] {m : ℕ} [NeZero m]
    (key : Link.Trial → Q) (decode : ∀ i, O (key i) ≃ Fin m × A)
    (ids : List Link.Trial) (pay : Link.Trial × A → ℝ) {d : ℝ} (pos : 0 ≤ d)
    (many : 2^queryBits * 128 ≤ ids.length) (size : m ≤ 2^queryBits)
    (ok : ∀ z, pay z ≤ d) :
    risk (Search.find key decode ids) pay ≤ unitLoss + d :=
  (risk.find key decode ids pay pos (fun _ => expect_le univ_nonempty fun _ _ => ok _)).trans
    (add_le_add_left (searchLoss ((Nat.mul_le_mul_right _ size).trans many)) _)

theorem terminalRisk (u : TableAt Third.schedule) (tree : Tree Third.schedule.logN)
    (r : Stage Third.schedule) (ids : List Link.Trial)
    (many : 2^queryBits * 128 ≤ ids.length) (ok : solve.ready r.exit) :
    risk (terminal u tree r ids) (fun _ => 0) ≤ unitLoss := by
  dsimp only [Test.ready,solve] at ok
  erw [terminal,risk.bind,risk.guard _ ok,risk.bind]
  conv_rhs => rw [← add_zero unitLoss]
  refine queryLoss _ _ _ _ le_rfl many le_rfl ?_
  rintro ⟨_,_,_⟩
  exact le_rfl

theorem nextRisk [Nonempty (Sample s)] (layout : Split s b) (u : TableAt s)
    (tree : Tree s.logN) (r : Stage s) (ids : List Link.Trial) (nonces : List (Nonce b))
    (many : 2^queryBits * 128 ≤ ids.length) (nz : Commitment.Projection.coefficient r.exit.path ≠ 0)
    (test : Test b) (depth : 0 < b.depth) (enough : 2^b.workBits * 128 ≤ nonces.length)
    {loss d : ℝ} (avg : (𝔼 p, test.failure p) ≤ loss) (pos : 0 ≤ d)
    (pay : Next s b → ℝ) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ z, test.ready z.result.exit → pay z ≤ d) :
    risk (next layout u tree r ids nonces) pay ≤
      unitLoss + (unitLoss + (b.depth * (unitLoss + unitLoss) + loss + d)) := by
  rw [next,risk.bind,risk.guard _ nz,risk.bind,risk.ask]
  let c := b.depth * (unitLoss + unitLoss)
  have nn : 0 ≤ c := mul_nonneg (by positivity) (add_nonneg unitPos unitPos)
  calc
    _ ≤ 𝔼 p : Pins GF128 b, (unitLoss + (unitLoss + (c + test.failure p + d))) := by
      apply expect_le_expect
      intro p _
      have h := add_nonneg (add_nonneg nn (test.nonneg p)) pos
      rw [risk.bind,positions]
      refine queryLoss _ _ _ _ (add_nonneg unitPos h) many le_rfl ?_
      rintro ⟨i,posn,tape⟩
      rw [risk.bind,weights]
      refine queryLoss _ _ _ _ h many (by decide) ?_
      rintro ⟨j,w⟩
      simp only [risk.bind,risk.pure]
      exact startRisk _ test nonces depth enough _ _ _ _ _ pos (fun _ => cap _) (fun z hz => ok _ hz)
    _ ≤ _ := by
      simp only [expect_add_distrib,Fintype.expect_const]
      exact add_le_add_right (add_le_add_right (add_le_add_left (add_le_add_right avg _) _) _) _

end Review.Sender
