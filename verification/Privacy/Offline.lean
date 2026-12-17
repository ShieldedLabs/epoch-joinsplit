import Privacy.Bijection
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Offline certification in the public-coin model. The line parameter
is used only in the proof. A uniform weight vector stays uniform after
translation along any fixed direction. The lower coefficients on a line
may depend arbitrarily on the instance and the other challenges. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Drift.Core Polynomial
open scoped Classical

variable {K : Type} [Field K]

/-- The coefficient at the degree budget may vanish. -/
structure Top (p : K[X]) (d : ℕ) (a : K) : Prop where
  degree : p.natDegree ≤ d
  coeff : p.coeff d = a

namespace Top

theorem affine (a b : K) : Top (C a * X + C b) 1 a := by
  constructor
  · exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le a X).trans (by simp)) (by simp)
  · simp

theorem constant (a : K) : Top (C a) 0 a := ⟨by simp,by simp⟩

theorem mul {p q : K[X]} {i j : ℕ} {a b : K}
    (hp : Top p i a) (hq : Top q j b) : Top (p*q) (i+j) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.degree hq.degree),
    by rw [coeff_mul_add_eq_of_natDegree_le hp.degree hq.degree,hp.coeff,hq.coeff]⟩

variable {ι : Type} [DecidableEq ι]

private theorem prod (s : Finset ι) (p : ι → K[X]) (d : ι → ℕ) (a : ι → K)
    (h : ∀ i, Top (p i) (d i) (a i)) :
    Top (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact ⟨by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih

/-- Give each sumcheck coordinate budget one and every other coordinate
budget zero. The top determinant ignores every application offset in
the sumcheck coordinates. This also applies to the small leaf minors. -/
theorem det [Fintype ι] (A : Matrix ι ι K[X]) (d : ι → ℕ) (B : Matrix ι ι K)
    (h : ∀ i j, Top (A i j) (d i) (B i j)) :
    Top A.det (∑ i, d i) B.det := by
  have term (σ : Equiv.Perm ι) :=
    prod Finset.univ (fun i => A i (σ i)) d (fun i => B i (σ i)) (fun i => h i (σ i))
  rw [← Matrix.det_transpose A,← Matrix.det_transpose B,Matrix.det_apply,Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  constructor
  · apply natDegree_sum_le_of_forall_le
    exact fun σ _ => (natDegree_smul_le _ _).trans (term σ).degree
  · rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun σ _ => by rw [AddMonoidAlgebra.coeff_smul_apply,(term σ).coeff]

end Top

section Openings
variable {L H : Type} [AddCommGroup L] [Module K L] [AddCommGroup H] [Module K H]

/-- For each set of t positions let B be the invertible evaluation on
degrees below t and A the evaluation on the rest. U is the fixed tap map.
The normalized expression extends to z = 0 independently of B and A. -/
theorem normalize (B : L ≃ₗ[K] L) (A U : H →ₗ[K] L) (l : L) (h : H)
    {z : K} (hz : z ≠ 0) :
    z • B.symm (B (z⁻¹ • (l + U h)) + A h) = l + U h + z • B.symm (A h) := by
  rw [map_add, B.symm_apply_apply,smul_add,smul_inv_smul₀ hz]

/-- A degree-t combination with t distinct opened roots simultaneously
certifies movement at every hidden position. -/
theorem moves (q : K[X]) (S : Finset K) (nz : q ≠ 0) (deg : q.natDegree ≤ S.card)
    (opened : ∀ x ∈ S, q.eval x = 0) {x : K} (hidden : x ∉ S) : q.eval x ≠ 0 := by
  intro e
  have size : (insert x S).card ≤ q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro y hy
    apply (mem_roots nz).mpr
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact e
    · exact opened y h
  rw [Finset.card_insert_of_notMem hidden] at size
  exact Nat.not_succ_le_self _ (size.trans deg)

end Openings

variable [Fintype K] {n : ℕ}

private theorem zeros (p : MvPolynomial (Fin n) K) (h : p ≠ 0) :
    (Draw.uniform (Fin n → K)).prob (fun c => MvPolynomial.eval c p = 0) ≤
      (p.totalDegree : ℝ) / Fintype.card K := by
  have z := (NNRat.cast_le (K := ℝ)).mpr (MvPolynomial.schwartz_zippel_totalDegree h Finset.univ)
  have cast (a : ℕ) : (((a : ℚ≥0)^n : ℚ≥0) : ℝ) = (a : ℝ)^n := by
    rw [← Nat.cast_pow, NNRat.cast_natCast, Nat.cast_pow]
  simpa [Draw.prob,Draw.mean_uniform,Finset.sum_boole,Fintype.card_fun,cast] using z

private theorem roots (p : K[X]) (h : p ≠ 0) :
    (Draw.uniform K).prob (fun s => p.eval s = 0) ≤ (p.natDegree : ℝ) / Fintype.card K := by
  unfold Draw.prob
  rw [Draw.mean_uniform,Finset.sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_degree_of_subset_roots
    (p := p) (Z := Finset.univ.filter (fun s => p.eval s = 0))
    (fun _ hx => (mem_roots h).mpr (Finset.mem_filter.mp hx).2)

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype W]

/-- For fixed nondegenerate challenges, average along parallel lines.
The same direction works through every base point. -/
private theorem along (u : W) (bad : W → Prop) (k : ℕ) (a : K) (ha : a ≠ 0)
    (line : ∀ w, ∃ p : K[X], Top p k a ∧ ∀ s : K, bad (w + s • u) → p.eval s = 0) :
    (Draw.uniform W).prob bad ≤ (k : ℝ) / Fintype.card K := by
  let f := fun w => if bad w then (1:ℝ) else 0
  have shift (s : K) : (Draw.uniform W).mean f =
      (Draw.uniform W).mean (fun w => f (w + s • u)) :=
    Tape.permutation (Equiv.addRight (s • u)) f
  have eq : (Draw.uniform W).mean f =
      (Draw.uniform W).mean (fun w => (Draw.uniform K).mean (fun s => f (w + s • u))) := by
    rw [Draw.mean_comm]
    simp_rw [← shift,Draw.mean_const]
  change (Draw.uniform W).mean f ≤ _
  rw [eq]
  refine le_trans ((Draw.uniform W).mean_mono ?_) ((Draw.uniform W).mean_const _).le
  intro w _
  obtain ⟨p,hp,fail⟩ := line w
  have nz : p ≠ 0 := fun e => ha (by rw [← hp.coeff,e,coeff_zero])
  exact ((Draw.uniform K).prob_mono (P := fun s => bad (w + s • u))
    (Q := fun s => p.eval s = 0) (fun s _ => fail s)).trans
    ((roots p nz).trans (by gcongr; exact hp.degree))

/-- One nonzero specialization of the common top coefficient suffices.
The real experiment draws c and w independently, with no runtime check.
The implication only needs to hold off the zero set of the top. -/
theorem failure (bad : (Fin n → K) → W → Prop) (u : W) (k : ℕ)
    (P : MvPolynomial (Fin n) K) (point : Fin n → K)
    (once : MvPolynomial.eval point P ≠ 0)
    (line : ∀ c, MvPolynomial.eval c P ≠ 0 → ∀ w, ∃ p : K[X],
      Top p k (MvPolynomial.eval c P) ∧ ∀ s : K, bad c (w + s • u) → p.eval s = 0) :
    (Draw.uniform (Fin n → K)).mean (fun c => (Draw.uniform W).prob (bad c)) ≤
      ((P.totalDegree : ℝ) + k) / Fintype.card K := by
  have nz : P ≠ 0 := fun e => once (by rw [e,map_zero])
  rw [add_div]
  refine le_trans ?_ (add_le_add (zeros P nz) (le_refl _))
  unfold Draw.prob
  rw [← (Draw.uniform (Fin n → K)).mean_const ((k : ℝ) / Fintype.card K), ← Draw.mean_add]
  apply Draw.mean_mono
  intro c _
  split
  · exact (Draw.prob_le_one _ (bad c)).trans (le_add_of_nonneg_right (by positivity))
  · rename_i good
    rw [zero_add]
    exact along u (bad c) k _ good (line c good)

open Concrete Ironwood.Inner
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Average unconditionally. On exceptional tapes the observer's
advantage costs at most one. Neither sender branches on the rank. -/
theorem privacy (plan : (Fin n → F) → Masks → Plan) (c : Claim)
    (x : Ironwood.Composition.Word) (valid : c.form x = c.target)
    (l : Log (Trees.Oracle F)) (D : (Fin n → F) → Masks → View → Trees.Observer F)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ z w y, Trees.Limited b (D z w y))
    (u : Masks) (k : ℕ) (P : MvPolynomial (Fin n) F) (point : Fin n → F)
    (once : MvPolynomial.eval point P ≠ 0)
    (line : ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w, ∃ p : Polynomial F,
      Top p k (MvPolynomial.eval z P) ∧
        ∀ s : F, ¬(plan z (w + s • u)).Check c → p.eval s = 0) :
    let avg := fun f : (Fin n → F) → Masks → ℝ =>
      (Draw.uniform (Fin n → F)).mean fun z => (Draw.uniform Masks).mean (f z)
    |avg (fun z w => (plan z w).tape.real l (D z w) x) -
     avg (fun z w => (plan z w).tape.simulateFrom l (D z w) c.dummy)| ≤
      ((a:ℝ) + b + (P.totalDegree + (k:ℝ))) / 2^128 := by
  let bad := fun z w => ¬(plan z w).Check c
  have err := failure bad u k P point once line
  rw [show Fintype.card F = 2^128 from card_gf128, Nat.cast_pow, Nat.cast_ofNat] at err
  let eps := ((a:ℝ) + b) / 2^128
  let dz := Draw.uniform (Fin n → F)
  let dw := Draw.uniform Masks
  dsimp only
  rw [add_div]
  refine le_trans ?_ (add_le_add (le_refl _) err)
  change _ ≤ eps + dz.mean (fun z => dw.prob (bad z))
  rw [← dz.mean_const eps, ← Draw.mean_add, ← Draw.mean_sub]
  refine le_trans (dz.abs_mean_le _) ?_
  apply Draw.mean_mono
  intro z _
  rw [← dw.mean_const eps, Draw.prob, ← Draw.mean_add, ← Draw.mean_sub]
  refine le_trans (dw.abs_mean_le _) ?_
  apply Draw.mean_mono
  intro w _
  split
  · have bound : |(plan z w).tape.real l (D z w) x -
        (plan z w).tape.simulateFrom l (D z w) c.dummy| ≤ 1 := by
      unfold Tape.real Tape.simulateFrom
      apply Tape.average
      intro r
      unfold Tape.realAt Tape.idealAt
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _),
         (sub_le_self _ (evalProb_nonneg _ _ _)).trans (evalProb_le_one _ _ _)⟩
    exact bound.trans (le_add_of_nonneg_left (by unfold eps; positivity))
  · rename_i good
    rw [add_zero]
    exact (not_not.mp good).privacy l (D z w) x valid prior (cap z w)

end Ironwood.Privacy.RS.Offline
