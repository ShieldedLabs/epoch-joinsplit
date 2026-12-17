import Privacy.Bijection
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Degree accounting for a fixed set of sampled positions. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Concrete
open scoped Classical

variable {n : ℕ}

/-- Only the entries need degree bounds. No determinant expansion enters
the offline test. -/
def Degree (d : ℕ) (f : (Fin n → F) → F) : Prop :=
  ∃ p : MvPolynomial (Fin n) F, p.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x p = f x

namespace Degree
variable {f g : (Fin n → F) → F} {d e : ℕ} {I : Type}

theorem constant (c : F) : Degree (n := n) d (fun _ => c) :=
  ⟨.C c,by simp,by simp⟩

theorem mul (hf : Degree d f) (hg : Degree e g) : Degree (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hp,a⟩ := hf
  obtain ⟨q,hq,b⟩ := hg
  exact ⟨p*q,(MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add hp hq),by simp [a,b]⟩

theorem sub (hf : Degree d f) (hg : Degree d g) : Degree d (fun x => f x - g x) := by
  obtain ⟨p,hp,a⟩ := hf
  obtain ⟨q,hq,b⟩ := hg
  exact ⟨p-q,(MvPolynomial.totalDegree_sub ..).trans (max_le hp hq),by simp [a,b]⟩

theorem sum (s : Finset I) (a : (Fin n → F) → I → F)
    (h : ∀ i, Degree d (fun x => a x i)) : Degree d (fun x => ∑ i ∈ s, a x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _
  | insert i s hi ih =>
    obtain ⟨p,hp,b⟩ := h i
    obtain ⟨q,hq,c⟩ := ih
    exact ⟨p+q,(MvPolynomial.totalDegree_add ..).trans (max_le hp hq),by simp [b,c,hi]⟩

theorem prod (s : Finset I) (a : (Fin n → F) → I → F) (k : I → ℕ)
    (h : ∀ i, Degree (k i) (fun x => a x i)) :
    Degree (∑ i ∈ s, k i) (fun x => ∏ i ∈ s, a x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact constant _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih

theorem det [Fintype I] [DecidableEq I] (a : (Fin n → F) → Matrix I I F) (k : I → ℕ)
    (h : ∀ i j, Degree (k i) (fun x => a x i j)) : Degree (∑ i, k i) (fun x => (a x).det) := by
  simp_rw [← Matrix.det_transpose (a _),Matrix.det_apply',Matrix.transpose_apply]
  apply sum
  intro σ
  simpa only [Nat.zero_add] using mul (d := 0) (constant ((Equiv.Perm.sign σ : ℤ) : F))
    (prod Finset.univ (fun x i => a x i (σ i)) k fun i => h i (σ i))

theorem apply [Fintype I] [DecidableEq I] (a : (Fin n → F) → (I → F) →ₗ[F] F)
    (x : (Fin n → F) → I → F) (ha : ∀ i, Degree d (fun z => a z (Pi.single i 1)))
    (hx : ∀ i, Degree e (fun z => x z i)) :
    Degree (e+d) (fun z => a z (x z)) := by
  have eq (z) : a z (x z) = ∑ i, x z i * a z (Pi.single i 1) := by
    have ex : (∑ i, x z i • Pi.single i (1:F)) = x z := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    exact ((congrArg (a z) ex).symm.trans (by rw [map_sum]; simp))
  simp_rw [eq]
  exact sum _ _ fun i => (hx i).mul (ha i)

end Degree

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Only permute the fields. Mixing them could raise individual degrees. -/
def order : Fin 2248 ≃ (Index ⊕ Unit) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sum,wire_size,Fintype.card_unit])

def pack : (Wire × F) ≃ₗ[F] Masks :=
  ((LinearEquiv.refl F Wire).prodCongr (LinearEquiv.funUnique Unit F F).symm).trans
    ((LinearEquiv.sumArrowLequivProdArrow Index Unit F F).symm.trans
       (LinearEquiv.piCongrLeft F (fun _ => F) order.symm))

def matrix (p : Plan) := LinearMap.toMatrix' (pack.toLinearMap.comp p.square)

/-- Cramer's numerator, so no division at a singular challenge. -/
def direction (p : Plan) : Masks := (matrix p).cramer (pack (0,1))

/-- Degree on the mask space. Stages start after 0, 4 and 8 folds.
Only a folded reading uses the extra basis scalar. -/
def stageCost {s : Ironwood.Outer.Schedule} {lanes : ℕ} (start : ℕ) (link : Bool) :
    StageIndex s lanes → ℕ
  | .inl (_,j) => if link && j.val == 0 then start+s.shape.depth+1 else start
  | .inr (.inl _) => 20
  | .inr (.inr ⟨i,.inl _⟩) =>
    let f := start+s.shape.depth-1-i.val
    if f = 0 then 2 else 2*f+19
  | .inr (.inr ⟨_,.inr _⟩) => 19

def budget : Index ⊕ Unit → ℕ :=
  Sum.elim (Sum.elim (stageCost 0 true) (Sum.elim (stageCost 4 true)
    (Sum.elim (stageCost 8 false) (fun _ => 13)))) (fun _ => 0)

theorem budget_total : ∑ i, budget (order i) = 13001 := by
  rw [Fintype.sum_equiv order _ budget (fun _ => rfl)]
  simp only [budget,StageIndex,Index,RoundIndex,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,Fintype.sum_sigma,stageCost,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_bool,smul_eq_mul]
  decide +kernel

variable {plan : (Fin n → F) → Plan}

def Entries (plan : (Fin n → F) → Plan) : Prop :=
  ∀ i j, Degree (budget (order i)) fun z => matrix (plan z) i j

theorem Entries.determinant (e : Entries plan) :
    Degree 13001 (fun z => (matrix (plan z)).det) := by
  rw [← budget_total]
  exact Degree.det (fun z => matrix (plan z)) _ e

theorem Entries.numerator (e : Entries plan) (j : Fin 2248) :
    Degree 13001 (fun z => direction (plan z) j) := by
  simp only [direction,Matrix.cramer_apply]
  rw [← budget_total]
  apply Degree.det
  intro i k
  simp only [Matrix.updateCol_apply]
  by_cases h : k = j
  · simp only [h,ite_true]; exact Degree.constant _
  · simp only [h,ite_false]; exact e i k

end Ironwood.Privacy.RS.Offline
