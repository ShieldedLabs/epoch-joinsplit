import Review.Sender.Risk
import Review.Outer.TerminalRank

/-! Loss in a folding stage. The last probe test may depend on the
entry points, so average over those points only at the stage boundary. -/
noncomputable section
namespace Review.Sender
open Drift Binary Folding Ironwood Outer Inner Boundary Finset Drift.Projection
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {s : Shape} {n : ℕ} {D : Type} (O : D → Type)
  [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

structure Test (s : Shape) where
  valid : State GF128 s 0 → Prop
  good : Pins GF128 s → Points GF128 s 0 → Prop
  final : ∀ (x : State GF128 s 1) a p e c,
    good (fun i => (x.pins i).point) p → valid (advance x a p e c)

def plain (s : Shape) : Test s := ⟨fun _ => True,fun _ _ => True,by intros; trivial⟩
def solve : Test Third.shape := ⟨Terminal.regular,regularAt,regularAdvance⟩

def Test.ready (test : Test s) (x : State GF128 s 0) :=
  test.valid x ∧ coefficient x.path ≠ 0

def Test.failure (test : Test s) (p : Pins GF128 s) :=
  𝔼 z, if ¬test.good p z then (1 : ℝ) else 0

theorem Test.nonneg (test : Test s) (p : Pins GF128 s) : 0 ≤ test.failure p := by
  apply expect_nonneg
  intro _ _
  split <;> simp

theorem plainBound (s : Shape) : (𝔼 p, (plain s).failure p) ≤ 0 := by
  simp [Test.failure,plain]

theorem solveBound : (𝔼 p, solve.failure p) ≤ 224 / 2^128 := irregular

private theorem scalar {W : Type} [Fintype W] [Nonempty W] (pay : GF128 × W → ℝ)
    {b : ℝ} (pos : 0 ≤ b) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ r w, r ≠ 1 → pay (r,w) ≤ b) :
    (𝔼 z, pay z) ≤ 1 / 2^128 + b := by
  rw [← univ_product_univ,expect_product]
  calc
    _ ≤ 𝔼 r : GF128, ((if r = 1 then (1:ℝ) else 0) + b) := by
      apply expect_le_expect
      intro r _
      apply expect_le univ_nonempty
      intro w _
      split
      · exact (cap _).trans (le_add_of_nonneg_right pos)
      · simp only [zero_add]
        exact ok _ _ (by assumption)
    _ = _ := by
      rw [expect_add_distrib,Fintype.expect_const,expect_eq_sum_div_card]
      norm_num [card_gf128]

def cost (s : Shape) (ids : List (Nonce s)) :=
  risk.miss (2^s.workBits) ids.length + 1 / 2^128

theorem costNonneg (s : Shape) (ids : List (Nonce s)) : 0 ≤ cost s ids :=
  add_nonneg (risk.miss_nonneg _ _) (by positivity)

omit [∀ d, Nonempty (O d)] in
private theorem closeRisk (ids : List (Nonce s)) (x : State GF128 s (n+1))
    (a : Packet GF128 s) (p : Points GF128 s n) (e : Folding.Reply GF128 s n)
    (pay : Nonce s × GF128 × Weights GF128 n (s.fresh n) → ℝ)
    {b : ℝ} (pos : 0 ≤ b) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ i r w, r ≠ 1 → pay (i,r,w) ≤ b) :
    risk (work O ids x a p e) pay ≤ cost s ids + b := by
  unfold cost work
  rw [add_assoc]
  let _ : Nonempty (Weights GF128 n (s.fresh n)) := by cases n <;> simp only [Weights] <;> infer_instance
  let _ : Fintype (Weights GF128 n (s.fresh n)) := by cases n <;> simp only [Weights] <;> infer_instance

  refine risk.find _ _ _ _ (by positivity) (fun i => scalar _ pos (fun z => cap _) (ok i))

theorem roundsRisk (test : Test s) (ids : List (Nonce s)) (x : State GF128 s (n+1))
    (t : Table GF128 s.m (n+1)) (nz : coefficient x.path ≠ 0)
    (pay : Result s (n+1) → ℝ) {b : ℝ} (pos : 0 ≤ b) (cap : ∀ z, pay z ≤ 1)
    (ok : ∀ z, test.ready z.exit → pay z ≤ b) :
    risk (rounds O ids (n+1) x t) pay ≤
      (n+1 : ℕ) * cost s ids + test.failure (fun i => (x.pins i).point) + b := by
  induction n with
  | zero =>
    rw [rounds,risk.bind,risk.ask,Nat.cast_one,one_mul]
    unfold Test.failure
    rw [← Fintype.expect_const (ι := Points GF128 s 0) (cost s ids),
      ← Fintype.expect_const (ι := Points GF128 s 0) b,← expect_add_distrib,
      ← expect_add_distrib]
    apply expect_le_expect
    intro p _
    rw [risk.bind,add_assoc]
    refine closeRisk O _ _ _ _ _ _ (add_nonneg ?_ pos) (fun _ => risk.le_one _ cap) ?_
    · split <;> simp
    intro i r w ne
    simp only [rounds,risk.bind,risk.pure]
    split
    · exact (cap _).trans (le_add_of_nonneg_right pos)
    · rename_i h
      simp only [zero_add]
      apply ok
      refine ⟨test.final x (Wire.header x t).packet p (answer p t) (0,r,w) (not_not.mp h),?_⟩
      exact mul_ne_zero nz (sub_ne_zero.mpr (Ne.symm ne))
  | succ n ih =>
    conv_rhs => rw [Nat.cast_succ,add_mul,one_mul,add_comm _ (cost s ids),
      add_assoc (cost s ids),add_assoc (cost s ids)]
    rw [rounds,risk.bind,risk.ask]
    apply expect_le univ_nonempty
    intro p _
    rw [risk.bind]
    refine closeRisk O _ _ _ _ _ _ (add_nonneg (add_nonneg
      (mul_nonneg (by positivity) (costNonneg _ _)) (test.nonneg _)) pos)
      (fun _ => risk.le_one _ cap) ?_
    intro i r w ne
    simp only [risk.bind,risk.pure]
    refine ih _ _ ?_ _ (fun _ => cap _) (fun z h => ok _ h)
    exact mul_ne_zero nz (sub_ne_zero.mpr (Ne.symm ne))

end Review.Sender
