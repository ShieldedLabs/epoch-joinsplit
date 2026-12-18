import Privacy.Weights
import Ironwood.Inner.Packet

/-! Flatten a stage evaluation in the sender's bit order. A suffix of
zero coefficients leaves a common factor from the high point coordinates.
Only the low coordinates participate in the rank argument. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open DriftLab.Binary Ironwood.Coding Ironwood.Commitment.Address
open scoped Classical

namespace Evaluation
variable {d m n : ℕ}

def value (x : Fin d → F) (f : ℕ → F) :=
  DriftLab.Coding.mle x (fun u => f (index d u).val)

theorem position (i : Bits n) (j : Bits m) :
    (index (n+m) (Fin.append i j)).val = flat i j := by
  have h := Ironwood.Commitment.Address.append i j
  simpa [flat] using h

theorem table (q : Point F m n) (t : Table F m n) (f : ℕ → F)
    (h : ∀ i j, t i j = f (flat i j)) :
    eval q t = value (Fin.append q.1 q.2) f := by
  unfold value DriftLab.Coding.mle
  rw [← Equiv.sum_comp (Fin.appendEquiv n m), Fintype.sum_prod_type]
  simp [eval,weight,basis,Fin.prod_univ_add,Fin.appendEquiv,position,h]

theorem head (x : Fin (d+1) → F) (f : ℕ → F) :
    value x f = (1-x 0) * value (Fin.tail x) (fun a => f (2*a)) +
      x 0 * value (Fin.tail x) (fun a => f (2*a+1)) := by
  unfold value DriftLab.Coding.mle
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Bool),
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp [Fin.consEquiv,basis,Fin.prod_univ_succ,Fin.tail_def,cons_index,Finset.mul_sum,mul_assoc]

theorem combine (x : Fin d → F) (f g : ℕ → F) (r : F) :
    value x (fun a => (1-r)*f a + r*g a) = (1-r)*value x f + r*value x g := by
  simp only [value,DriftLab.Coding.mle,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem low (x : Fin n → F) (y : Fin m → F) (f : ℕ → F)
    (small : ∀ a, 2^n ≤ a → f a = 0) :
    value (Fin.append x y) f = basis y (fun _ => false) * value x f := by
  have z : (index m (fun _ => false)).val = 0 := by
    change (∑ j : Fin m, (finTwoEquiv.symm false).val * 2^j.val) = 0
    exact Finset.sum_eq_zero fun _ _ => zero_mul _
  unfold value
  rw [Ironwood.Inner.split_mle,Finset.sum_eq_single (fun _ => false)]
  · simp only [position,flat,z,zero_mul,zero_add]
  · intro j _ ne
    have nz : (index m j).val ≠ 0 :=
      fun e => ne ((index m).injective (Fin.ext (e.trans z.symm)))
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    rw [position,flat,small,mul_zero]
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nz)).trans (Nat.le_add_right _ _)
  · simp

/-- The retained coordinates agree with the point on the wire. -/
def Matches (x : Fin n → F) (q : Fin d → F) : Prop :=
  ∃ h : n ≤ d, (∀ j, q (Fin.castLE h j) = x j) ∧ ∀ j, n ≤ j.val → q j ≠ 1

theorem Matches.zero {x : Fin n → F} {q : Fin d → F} (h : Matches x q) (f : ℕ → F)
    (small : ∀ a, 2^n ≤ a → f a = 0) (eq : value q f = 0) : value x f = 0 := by
  obtain ⟨le,first,last⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨⟨u,y⟩,rfl⟩ := (Fin.appendEquiv n m).surjective q
  change value (Fin.append u y) f = 0 at eq
  rw [low u y f small] at eq
  have e : u = x := by
    funext j
    exact (Fin.append_left u y j).symm.trans (first j)
  rw [← e]
  apply (mul_eq_zero.mp eq).resolve_left
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have v := last (Fin.natAdd n j) (by simp)
  change Fin.append u y (Fin.natAdd n j) ≠ 1 at v
  rw [Fin.append_right] at v
  exact sub_ne_zero.mpr v.symm

end Evaluation
end Ironwood.Privacy.RS.Query
