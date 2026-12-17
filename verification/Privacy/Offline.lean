import Privacy.MaskSupport
import Privacy.Replay
import Privacy.Degree
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Two facts used by the sender proof. Interpolation at opened leaves and a one-polynomial
Schwartz–Zippel bound used twice in the crossing argument. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Drift.Core Polynomial Concrete Ironwood.Inner
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {view : Word →ₗ[F] View}

/-- The actual openings always count, even without any cross-stage deductions. -/
theorem count_openings (c : Coins s) (stage : Stage view s.logN s.shape.depth)
    (opened : ∀ j, stage.opened ((addr _).symm (c.sample j))) :
    s.queries ≤ stage.knownLeaves.card := by
  let f := (addr _).symm ∘ c.sample
  have sub : Finset.univ.image f ⊆ stage.knownLeaves := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,stage.opened_known (opened j)⟩
  simpa only [Finset.card_image_of_injective _ ((addr _).symm.injective.comp c.sample.injective),
    Finset.card_univ,Fintype.card_fin,f] using Finset.card_le_card sub

/-- Fix all field messages. At any remaining leaf, reading this lane
must determine its polynomial among differences of degree at most d.
This is an interpolation condition on all words, independent of the masks. -/
def Interpolates (c : Coins s) (t : Input s) (j : Fin (2^s.shape.depth))
    (stage : Stage view s.logN s.shape.depth) (d : ℕ) : Prop :=
  ∀ v, view v = 0 → (lane c t v j).natDegree ≤ d →
    ∀ i, ¬stage.Known i → (lane c t v j).eval (c.code.points (addr _ i)) = 0 →
      lane c t v j = 0

variable {c : Coins s} {t : Input s} {j : Fin (2^s.shape.depth)}
  {stage : Stage view s.logN s.shape.depth} {d : ℕ}

/-- The standard certificate needs only interpolation at distinct points. -/
theorem of_known (count : d ≤ stage.knownLeaves.card)
    (enc : stage.encode = leaves c.code t) : Interpolates c t j stage d := by
  intro v hv bound i hidden zero
  let point := c.code.points ∘ addr s.logN
  have inj : Function.Injective point := c.code.points.injective.comp (addr _).injective
  have outside : i ∉ stage.knownLeaves := fun h => hidden (Finset.mem_filter.mp h).2
  by_contra nz
  have limit : ((insert i stage.knownLeaves).image point).card ≤ (lane c t v j).natDegree := by
    apply card_le_degree_of_subset_roots
    intro y hy
    apply (mem_roots nz).mpr
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact zero
    · have eq := (Finset.mem_filter.mp h).2 v hv
      rw [enc] at eq
      exact congrFun eq ((Ironwood.Coding.index _).symm j)
  rw [Finset.card_image_of_injective _ inj,Finset.card_insert_of_notMem outside] at limit
  exact Nat.not_succ_le_self _ (limit.trans (bound.trans count))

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
