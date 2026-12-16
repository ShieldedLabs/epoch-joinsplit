import Proofs.Arithmetic.Residues.Leaf.Carry
import Mathlib.Data.Nat.ModEq

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueCarry

/-- The deployed cyclic accumulator selects the all-ones representation of
zero when either low operand bit is set. -/
def cyclicResult (x y : BitVec k) (t : Nat) : BitVec k :=
  if t=0 then if x.getLsbD 0 || y.getLsbD 0 then BitVec.allOnes k else 0 else BitVec.ofNat k t

private theorem cyclicEquation {x y r : BitVec k} (caseSum :
    x.toNat+y.toNat=r.toNat ∨ x.toNat+y.toNat=r.toNat+(2^k-1)) : Total false x y r := by
  have pos := Nat.two_pow_pos k
  rcases caseSum with h|h
  · exact ⟨false,by simp [flip,h]⟩
  · exact ⟨true,by simp [flip];omega⟩

theorem cyclicTotal {x y : BitVec k} {t : Nat} (hk : 0<k) (small : t<2^k-1)
    (eqn : Nat.ModEq (2^k-1) t (x.toNat+y.toNat)) : Total false x y (cyclicResult x y t) := by
  let m := 2^k-1
  let sum := x.toNat+y.toNat
  have hx := x.isLt
  have hy := y.isLt
  have nonzero : 0<m := lt_of_le_of_lt (Nat.zero_le t) small
  have max : sum≤m+m := by dsimp [sum,m];omega
  have modEq : sum%m=t := (show sum%m=t%m from eqn.symm).trans (Nat.mod_eq_of_lt small)
  have casesSum : sum=t ∨ sum=t+m ∨ (sum=m+m ∧ t=0) := by
    by_cases lo : sum<m
    · exact Or.inl ((Nat.mod_eq_of_lt lo).symm.trans modEq)
    by_cases hi : sum<m+m
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at modEq
      exact Or.inr (Or.inl (by omega))
    · have eq : sum=m+m := by omega
      rw [eq,Nat.add_mod_right,Nat.mod_self] at modEq
      exact Or.inr (Or.inr ⟨eq,modEq.symm⟩)
  apply cyclicEquation
  by_cases tz : t=0
  · rw [tz] at casesSum ⊢
    rcases casesSum with zero|mid|⟨top,_⟩
    · have xv : x=0 := BitVec.eq_of_toNat_eq (by dsimp [sum] at zero;simpa using (show x.toNat=0 by omega))
      have yv : y=0 := BitVec.eq_of_toNat_eq (by dsimp [sum] at zero;simpa using (show y.toNat=0 by omega))
      subst x;subst y;simp [cyclicResult]
    · cases flag : x.getLsbD 0 || y.getLsbD 0 <;>
        simp [cyclicResult,flag,BitVec.toNat_allOnes] <;>
        dsimp [sum,m] at mid <;> omega
    · have xv : x=BitVec.allOnes k := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_allOnes];dsimp [sum,m] at top;omega)
      have yv : y=BitVec.allOnes k := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_allOnes];dsimp [sum,m] at top;omega)
      subst x;subst y
      simp [cyclicResult,hk,BitVec.toNat_allOnes]
  · have result : (cyclicResult x y t).toNat=t := by
      simp [cyclicResult,tz,Nat.mod_eq_of_lt (by omega : t<2^k)]
    rw [result]
    change sum=t ∨ sum=t+m
    rcases casesSum with h|h|⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
    · contradiction

end Ironwood.R1CS.Circuit.JoinSplit.ResidueCarry
