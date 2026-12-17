import Privacy.Wire
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Degree accounting for a fixed set of sampled positions. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Concrete
open scoped Classical

variable {n : ℕ}

/-- Only entries need degree bounds. The determinant expansion stays in Lean. -/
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

end Degree

end Ironwood.Privacy.RS.Offline
