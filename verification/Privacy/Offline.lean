import Privacy.MaskSupport
import Privacy.Replay
import Privacy.Degree
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The one-polynomial bound used twice in the crossing argument. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Drift.Probability Ironwood.Inner
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

private theorem zeros (p : MvPolynomial (Fin n) K) (h : p ≠ 0) :
    (Draw.uniform (Fin n → K)).prob (fun c => MvPolynomial.eval c p = 0) ≤
      (p.totalDegree : ℝ) / Fintype.card K := by
  have z := (NNRat.cast_le (K := ℝ)).mpr (MvPolynomial.schwartz_zippel_totalDegree h Finset.univ)
  have cast (a : ℕ) : (((a : ℚ≥0)^n : ℚ≥0) : ℝ) = (a : ℝ)^n := by
    rw [← Nat.cast_pow, NNRat.cast_natCast, Nat.cast_pow]
  simpa [Draw.prob,Draw.mean_uniform,Finset.sum_boole,Fintype.card_fun,cast] using z

/-- A nonzero polynomial is enough to bound the probability of a missed condition. -/
theorem rareZeros {d : ℕ} {test : (Fin n → F) → F}
    (cost : Degree d test) (possible : ∃ z, test z ≠ 0) :
    (Draw.uniform (Fin n → F)).prob (fun z => test z = 0) ≤ (d:ℝ) / 2^128 := by
  obtain ⟨pol,deg,identity⟩ := cost
  obtain ⟨point,nonzero⟩ := possible
  have nz : pol ≠ 0 := by
    intro h
    apply nonzero
    rw [← identity,h,map_zero]
  have err := zeros pol nz
  rw [show Fintype.card F = 2^128 from card_gf128,Nat.cast_pow,Nat.cast_ofNat] at err
  have size : (pol.totalDegree : ℝ) ≤ d := by exact_mod_cast deg
  simp_rw [← identity]
  exact err.trans (div_le_div_of_nonneg_right size (by positivity))

end Ironwood.Privacy.RS.Offline
