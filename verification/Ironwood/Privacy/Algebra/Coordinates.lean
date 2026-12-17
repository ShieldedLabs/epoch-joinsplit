module
public import Ironwood.Privacy.Algebra.Folded

/-! Count the independent public coefficients without enumerating
a million addresses. Even positions inherit the child marks. Each
free pair contributes exactly one additional odd position. -/
@[expose] public section
noncomputable section
namespace Ironwood.Privacy.Mask
open DriftLab.Binary Ironwood.Commitment.Address
open scoped Classical

def address (m n : ℕ) : Bits n × Bits m ≃ Fin (2^m * 2^n) :=
  ((Equiv.prodComm ..).trans ((Ironwood.Coding.index m).prodCongr
    (Ironwood.Coding.index n))).trans finProdFinEquiv

theorem address_val {m n : ℕ} (i : Bits n) (j : Bits m) :
    (address m n (i,j)).val = flat i j := by
  change (Ironwood.Coding.index n i).val + 2^n * (Ironwood.Coding.index m j).val = _
  rw [flat,add_comm,mul_comm]

variable (z : Profile)

abbrev Positions (k : ℕ) := {i : Fin (128*2^k) // marked z k i.val}

private theorem size_step {k : ℕ} (hk : k < 13) :
    Fintype.card (Positions z (k+1)) = Fintype.card (Positions z k) + count z k := by
  have fits : count z k ≤ 128*2^k :=
    (show ∀ i : Fin 13, count z i.val ≤ 128*2^i.val by cases z <;> decide +kernel) ⟨k,hk⟩
  have len : 128 * 2^(k+1) = 128 * 2^k * 2 := by rw [pow_succ,Nat.mul_assoc]
  let even (i : Positions z k) : Positions z (k+1) :=
    ⟨⟨2*i.val.val,by have := i.val.isLt; omega⟩,(even_iff z hk _).mpr i.property⟩
  let odd (i : Fin (count z k)) : Positions z (k+1) :=
    ⟨⟨2*i.val+1,by omega⟩,(odd_slot ..).mpr i.isLt⟩
  suffices Function.Bijective (Sum.elim even odd) by
    simpa using (Fintype.card_of_bijective this).symm
  constructor
  · rintro (a|a) (b|b) eq <;>
      have h := congrArg (fun x : Positions z (k+1) => x.val.val) eq <;>
      simp only [Sum.elim_inl,Sum.elim_inr,even,odd] at h
    · exact congrArg Sum.inl (Subtype.ext (Fin.ext (by omega)))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · rintro ⟨⟨i,hi⟩,mark⟩
    change marked z (k+1) i at mark
    by_cases h : i % 2 = 0
    · rw [show i = 2*(i/2) by omega,even_iff z hk] at mark
      refine ⟨.inl ⟨⟨i/2,by omega⟩,mark⟩,Subtype.ext (Fin.ext ?_)⟩
      exact show 2*(i/2) = i by omega
    · rw [show i = 2*(i/2)+1 by omega,odd_slot] at mark
      refine ⟨.inr ⟨i/2,mark⟩,Subtype.ext (Fin.ext ?_)⟩
      exact show 2*(i/2)+1 = i by omega

private theorem size (k : ℕ) (hk : k ≤ 13) :
    Fintype.card (Positions z k) = 128 + ((List.range k).map (count z)).sum := by
  induction k with
  | zero =>
    have e : Positions z 0 ≃ Fin (128*2^0) := Equiv.subtypeUnivEquiv fun _ => trivial
    simp [Fintype.card_congr e]
  | succ k ih =>
    rw [size_step z hk,ih (by omega),List.range_succ,List.map_append,List.sum_append]
    simp [add_assoc]

theorem draw_size : Fintype.card (Addresses z 16 4 13) = z.size := by
  let e : Addresses z 16 4 13 ≃ Positions z 13 :=
    (address 16 4).subtypeEquiv fun ⟨i,j⟩ => by
      change marked z 13 (flat i j) ↔ marked z 13 (address 16 4 (i,j)).val
      rw [address_val]
  rw [Fintype.card_congr e,size z 13 le_rfl]
  cases z <;> decide +kernel

end Ironwood.Privacy.Mask
