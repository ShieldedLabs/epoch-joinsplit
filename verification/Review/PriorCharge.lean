import Review.Trial
import Review.RawPrivacy

/-! Before sender inputs are chosen, only compression calls can affect
the commitment safety bound. Charge these calls on the same online log,
including branches where the first phase chooses its next query adaptively. -/
noncomputable section
namespace Review.Prefix
open DriftLab Ironwood Boundary OuterProof Outer Commitment Finset
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 155000
attribute [local irreducible] Finset.expect

private def potential (h : Online.Log) := Raw.bad LaneCodec.iv (Online.raw h) - cost (Online.raw h)

private theorem drift (h : Online.Log) (clean : h.Clean) (k : Request)
    (miss : h.lookup k = none) :
    (𝔼 a : Online.Oracle k, potential (h ++ [⟨k,a⟩])) ≤ potential h := by
  obtain ⟨b,i⟩ := k
  by_cases eq : b = Online.Context.raw
  · subst b
    simp only [potential,Online.raw,Family.same]
    exact guard_drift LaneCodec.iv _ (Family.clean h clean _) i
      ((Family.lookup h .raw i).trans miss)
  simp only [potential,Online.raw,fun a : Online.Reply b i => Family.other h a eq,
    Fintype.expect_const,le_refl]

variable {A : Type} (start : Algo Online.Oracle A) (real ideal : Online.Log → A → ℝ)

theorem priorCharge {n : ℕ} (limit : Reference.maxCalls start ≤ n) {ε : ℝ} (pos : 0 ≤ ε)
    (ok : ∀ l : Online.Log, l.Clean → l.length ≤ n → ∀ a,
      Safe LaneCodec.iv (Online.raw l) → |real l a - ideal l a| ≤ ε)
    (unit : ∀ l a, |real l a - ideal l a| ≤ 2) :
    |start.expect [] real - start.expect [] ideal| ≤ ε + 2 * Raw.fee n := by
  let bound := fun h => ε + 2 * (potential h + Raw.fee n)
  suffices aux : ∀ h : Online.Log, h.Clean → h.length + Reference.maxCalls start ≤ n →
      |start.expect h real - start.expect h ideal| ≤ bound h by
    have zero : potential [] = 0 := by
      change Raw.bad LaneCodec.iv [] - cost [] = 0
      simp [Raw.bad,Forest.safeNil,Commitment.cost]
    simpa only [bound,zero,zero_add] using aux [] .empty (by simpa using limit)
  clear limit
  induction start with
  | done a =>
    intro h clean cap
    have len : h.length ≤ n := by simpa [Reference.maxCalls] using cap
    have le : cost (Online.raw h) ≤ Raw.fee n := by
      have small : (Online.raw h).length ≤ h.length := List.length_filterMap_le _ _
      dsimp only [Commitment.cost,Raw.fee]
      gcongr
      all_goals exact small.trans len
    simp only [Algo.expect,bound,potential,Raw.bad]
    split
    · rename_i safe
      exact (ok h clean len a safe).trans (by linarith)
    · exact (unit h a).trans (by linarith)
  | query i next ih =>
    intro h clean cap
    rw [Reference.maxCalls] at cap
    have size (y : Online.Oracle i) : h.length + 1 + Reference.maxCalls (next y) ≤ n := by
      have := le_sup (f := fun y => Reference.maxCalls (next y)) (mem_univ y)
      omega
    simp only [Algo.expect]
    cases hit : h.lookup i with
    | some a => exact ih a h clean (by have := size a; omega)
    | none =>
      have step (y : Online.Oracle i) := ih y (h ++ [⟨i,y⟩]) (.fresh y clean hit)
        (by simp only [List.length_append,List.length_singleton]; exact size y)
      refine le_trans (b := 𝔼 y : Online.Oracle i, bound (h ++ [⟨i,y⟩])) ?_ ?_
      · exact OuterProof.average _ _ _ (fun y => step y)
      simp only [bound,expect_add_distrib,← mul_expect,Fintype.expect_const]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add_left (drift h clean i hit) _) (by norm_num)) _

end Review.Prefix
