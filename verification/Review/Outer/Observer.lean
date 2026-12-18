import Review.Outer.Refusal

/-! Public experiment for a single attempt. The observer retains its
initial state and can make further adaptive calls on the populated oracle,
including after a refusal. Only the oracle interpreter accesses the log. -/
noncomputable section
namespace Review.OuterProof
open Drift Ironwood Boundary Online Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

variable {A M : Type}

theorem independentDistance (p : Algo Online.Oracle A) (h : Online.Log)
    (f g b : Online.Log → A → ℝ) (step : ∀ l y, |f l y - g l y| ≤ b l y) :
    |independent p h f - independent p h g| ≤ independent p h b := by
  induction p generalizing h with
  | done a => exact step h a
  | query k next ih =>
    simp only [independent]
    split
    · split
      · exact ih _ _
      · exact average _ _ _ fun i => ih i _
    · exact average _ _ _ fun i => ih i _

theorem priorBound (p : Algo Online.Oracle A) (h : Online.Log)
    (f g : Online.Log → A → ℝ) (c : ℝ)
    (step : ∀ l y, |f l y - g l y| ≤ c + l.length / (2:ℝ)^256) :
    |p.expect h f - p.expect h g| ≤ c + (h.length + Reference.maxCalls p : ℕ) / (2:ℝ)^256 := by
  induction p generalizing h with
  | done a => simpa only [Algo.expect,Reference.maxCalls,Nat.add_zero] using step h a
  | query k next ih =>
    have bound (i : Online.Oracle k) (l : Online.Log) (len : l.length ≤ h.length + 1) :
        |(next i).expect l f - (next i).expect l g| ≤
          c + (h.length + Reference.maxCalls (.query k next) : ℕ) / (2:ℝ)^256 := by
      refine (ih i l).trans (add_le_add_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ?_) (by positivity)) _)
      rw [Reference.maxCalls]
      have := le_sup (f := fun i => Reference.maxCalls (next i)) (mem_univ i)
      omega
    simp only [Algo.expect]
    split
    · exact bound _ _ (by omega)
    · exact (average _ _ (fun _ => _) (fun i => bound i _ (by simp))).trans (Fintype.expect_const _).le

variable [Fintype M] [Nonempty M]
  (start : Algo Online.Oracle A) (publicInput : A → Security.Public)
  (word : A → M → Composition.Word) (claim : A → M → Stamp → EntryPin → Boundary.Claim)
  (observe : A → Digest → Option (Statement × Proof) → Algo Online.Oracle Bool)

/-- The two independent coins are private masking randomness and the
public trial identifier. The observer learns only the latter directly. -/
def realView :=
  start.expect [] fun h a => 𝔼 m, 𝔼 d,
    (prove full (word a m) (claim a m) (publicInput a) d).run.expect h fun l out =>
      (observe a d out).expect l fun _ yes => if yes then 1 else 0

/-- Count only positive observations on release. This is a joint
probability, with no conditioning or resampling. -/
def releasedView :=
  start.expect [] fun h a => 𝔼 m, 𝔼 d,
    independent (prove full (word a m) (claim a m) (publicInput a) d).run h fun l out =>
      out.elim 0 fun z => (observe a d (some z)).expect l fun _ yes => if yes then 1 else 0

theorem observerAt (w : Composition.Word) (claim : Stamp → EntryPin → Boundary.Claim)
    (x : Security.Public) (h : Online.Log) (score : Digest → Online.Log → Option (Statement × Proof) → ℝ)
    (bounded : ∀ d l out, score d l out ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 d, (prove full w claim x d).run.expect h (score d)) -
      (𝔼 d, independent (prove full w claim x d).run h fun l out =>
        out.elim 0 fun z => score d l (some z))| ≤ 255 / 2^128 + (h.length : ℝ) / 2^256 := by
  have swap := challengesBound w claim x h score bounded
  rw [add_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add swap ?_)
  refine (average _ _ (fun _ => 255 / 2^128) ?_).trans (Fintype.expect_const _).le
  intro d
  refine le_trans ?_ (independentRefusal w claim x h d)
  apply independentDistance
  rintro l (_|z)
  · simpa only [refused,Option.elim_none,sub_zero,abs_of_nonneg (bounded d l none).1] using
      (bounded d l none).2
  · simp only [Option.elim_some,sub_self,abs_zero,refused,le_refl]

/-- Only the sender's structured queries change. Both observer phases
and the raw commitment computations retain the shared oracle. -/
theorem observerBound :
    |realView start publicInput word claim observe -
      releasedView start publicInput word claim observe| ≤
      255 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  unfold realView releasedView
  refine (priorBound _ _ _ _ (255 / 2^128) ?_).trans (by simp)
  intro h a
  refine (average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro m
  let score := fun d l out => (observe a d out).expect l fun _ yes => if yes then 1 else 0
  have bounded (d l out) : score d l out ∈ Set.Icc (0:ℝ) 1 :=
    (boundedDraws _ _ _ (by intro _ yes; cases yes <;> simp)).1
  exact observerAt _ _ _ h score bounded

end Review.OuterProof
