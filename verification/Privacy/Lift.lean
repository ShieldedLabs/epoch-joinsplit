import Privacy.Folds

/-! Both a mask adjustment and its public coefficient use the same
address. Lift a pair through earlier folds along even children. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query.Fold
open Offline Mask

variable (i : Fin 13)

private theorem liftMarked (k a j : ℕ) (h : marked k a) : marked (k+j) (a * 2^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2,← Nat.add_assoc,even_slot]
    exact ih

private theorem fits (a : Fin (recovery i).prefixSize) :
    a.val < count (12-i.val) ∧ a.val < 128 * 2^(12-i.val) := by
  have h : (recovery i).prefixSize = count (12-i.val) :=
    (show ∀ j : Fin 13, (recovery j).prefixSize = count (12-j.val) by decide +kernel) i
  have l := a.isLt.trans_le h.le
  exact ⟨l,l.trans_le ((show ∀ j : Fin 13, count (12-j.val) ≤ 128 * 2^(12-j.val)
    by decide +kernel) i)⟩

/-- At fold i, entry a of endpoint b has original address (2a+b)·2^i. -/
def pair : Fin 2 × Fin (recovery i).prefixSize ↪ Fin 2696 := by
  let pos := fun p : Fin 2 × Fin (recovery i).prefixSize => 2*p.2.val+p.1.val
  have legal (p) : marked 13 (pos p * 2^i.val) := by
    have m : marked (12-i.val+1) (pos p) := by
      obtain ⟨b,a⟩ := p
      have ha := (fits i a).1
      fin_cases b
      · exact (even_slot ..).mpr (prefixMarked _ _ (by omega) ha)
      · exact (odd_slot ..).mpr ha
    simpa only [show 12-i.val+1+i.val = 13 by omega] using liftMarked _ _ i.val m
  have bound (p) : pos p * 2^i.val < 128 * 2^13 := by
    have l := (fits i p.2).2
    have small : pos p < 128 * 2^(12-i.val+1) := by
      rw [pow_succ]
      unfold pos
      omega
    have h := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos i.val)
    rwa [Nat.mul_assoc 128,← pow_add,show 12-i.val+1+i.val = 13 by omega] at h
  let address (p) : Positions 13 := ⟨⟨_,bound p⟩,legal p⟩
  refine Function.Embedding.trans ⟨address,?_⟩ Weights.order.symm.toEquiv.toEmbedding
  intro a b h
  have e : pos a * 2^i.val = pos b * 2^i.val := congrArg (fun p => p.val.val) h
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i.val) e
  unfold pos at eq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def lead : Fin (recovery i).free ↪ Fin (recovery i).prefixSize := by
  obtain ⟨_,_,_,_,_,_,inside,_⟩ := valid i
  refine ⟨fun j => ⟨_,(inside j).2.1⟩,?_⟩
  intro a b h
  exact Fin.ext ((inside a).2.2.symm.trans
    ((congrArg (recovery i).decode (congrArg Fin.val h)).trans (inside b).2.2))

def pivots : Fin 2 × Fin (recovery i).free ↪ Fin 2696 :=
  ((Function.Embedding.refl _).prodMap (lead i)).trans (pair i)

end Ironwood.Privacy.RS.Query.Fold
