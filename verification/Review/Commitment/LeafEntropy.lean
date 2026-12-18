import Review.Commitment.Masking

/-! The constant coefficient in each of the first three lanes is
masked. Varying these masks shifts the corresponding evaluations at
every position by three independent field elements. -/
noncomputable section
namespace Review.Root
open Drift Binary Ironwood Boundary OuterProof Commitment Finset Privacy.RS Composition
open Privacy.RS.Concrete (scatter S₁)
open FiatShamir.Blake3 (Digest Block Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 550000
open Privacy.Mask Drift.Address

private def lane (i : Fin 3) : Bits 4 := (Drift.Coding.index 4).symm ⟨i.val,by omega⟩
private def zero : Bits 16 := fun _ => false

private theorem reservedLane (i : Fin 3) : marked 13 (flat (lane i) zero) := by
  have hz : Drift.Coding.index 16 zero = 0 := by
    apply Fin.ext
    change (∑ j : Fin 16, (finTwoEquiv.symm false).val * 2 ^ j.val) = 0
    simp [show (finTwoEquiv.symm false).val = 0 by rfl]
  rw [flat,lane,Equiv.apply_symm_apply,hz]
  unfold marked
  fin_cases i <;> decide

private def values (a : Secret) (pair : Bits 4 × Bits 16) : F :=
  if h : (Drift.Coding.index 4 pair.1).val < 3 ∧ pair.2 = zero then
    a ⟨(Drift.Coding.index 4 pair.1).val,h.1⟩ else 0

attribute [local irreducible] Weights.slot

private def shift (a : Secret) : Masks := fun j => values a (Weights.slot.symm j).val

private theorem scatter_apply (a : Masks) (i : Bits 4) (b : Bits 16) :
    Concrete.scatter a i b = Privacy.Mask.scatter (F := F) (k := 13)
      (fun j : Addresses 16 4 13 => a (Weights.slot j)) i b := rfl

private theorem shifted (a : Secret) (i : Fin 3) (b : Bits 16) :
    Concrete.scatter (shift a) (lane i) b = if b = zero then a i else 0 := by
  rw [scatter_apply]
  have unshift : (fun j : Addresses 16 4 13 => shift a (Weights.slot j)) = fun j => values a j.val := by
    funext j; rw [shift,Equiv.symm_apply_apply]
  rw [unshift]
  change dite (marked 13 (flat (lane i) b)) (fun _ =>
    values a (lane i,b)) (fun _ => 0) = _
  split
  · simp only [values,lane,Equiv.apply_symm_apply]
    by_cases same : b = zero <;> simp only [same,i.isLt,true_and,ite_true,dite_true,dite_false,ite_false]
  · split
    · subst b; exact absurd (reservedLane i) (by assumption)
    · rfl

def blocks (w : Word) (j : S₁.Position) : Fin 4 → Block :=
  LaneCodec.first.pack (encoded S₁ w j)

private theorem distinct (w : Word) (j : S₁.Position) :
    Function.Injective fun a => blocks (w + Concrete.scatter (shift a)) j := by
  have atLane (a : Secret) (i : Fin 3) :
      encoded S₁ (w + Concrete.scatter (shift a)) j (lane i) = encode (w (lane i)) j.val + a i := by
    change encode (m := 16) (w (lane i) + Concrete.scatter (shift a) (lane i)) j.val = _
    unfold encode
    simp only [Pi.add_apply,shifted,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',
      mem_univ,ite_true]
    simp [zero]
  intro a b h
  funext i
  have eq := congrFun (LaneCodec.first.pack.injective h) (lane i)
  rw [atLane,atLane] at eq
  exact add_left_cancel eq

private theorem guesses (w : Word) (j : S₁.Position) (pool : Finset Block) :
    (𝔼 a, if ∀ i, blocks (w + Concrete.scatter (shift a)) j i ∈ pool then (1:ℝ) else 0) ≤
      (pool.card : ℝ)^4 / 2^384 := by
  let P := fun a => ∀ i, blocks (w + Concrete.scatter (shift a)) j i ∈ pool
  let pick := fun a : {a // P a} => fun i =>
    (⟨blocks (w + Concrete.scatter (shift a.val)) j i,a.property i⟩ : ↥pool)
  have one : Function.Injective pick := by
    intro a b eq
    apply Subtype.ext
    apply distinct w j
    exact funext fun i => congrArg Subtype.val (congrFun eq i)
  have card := Fintype.card_le_of_injective pick one
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_subtype] at card
  rw [expect_eq_sum_div_card,card_univ,Forest.secretCard,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

theorem entropy (w : Word) (j : S₁.Position) (pool : Finset Block) :
    (𝔼 m, if ∀ i, blocks (w + Concrete.scatter m) j i ∈ pool then (1:ℝ) else 0) ≤
      (pool.card : ℝ)^4 / 2^384 := by
  let f := fun m => if ∀ i, blocks (w + Concrete.scatter m) j i ∈ pool then (1:ℝ) else 0
  have move (a : Secret) : (𝔼 m, f (m + shift a)) = 𝔼 m, f m :=
    Fintype.expect_equiv (Equiv.addRight (shift a)) _ _ (fun _ => rfl)
  change (𝔼 m, f m) ≤ _
  rw [← Fintype.expect_const (ι := Secret) (𝔼 m, f m)]
  rw [expect_congr rfl (fun a _ => (move a).symm)]
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro m _
  simp only [f,map_add,← add_assoc]
  exact guesses _ _ _

end Review.Root
