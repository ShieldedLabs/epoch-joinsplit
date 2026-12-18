import Privacy.Direct
import Privacy.Weights

/-! A fixed-exit change is specified by the odd prefix alone. Its direct
and random readings form one linear map on that prefix. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Fold Offline Concrete
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {i : Fin 13} (b : Block n i) (p : Plan) (z : Draws n)

abbrev Coordinates {i} (b : Block n i) := (b.Index → F) × (Fin (recovery i).forms → F)
abbrev Odd (i : Fin 13) := Fin (recovery i).prefixSize → F

theorem Fold.change_sub (i : Fin 13) (v w : Odd i) :
    change i p (v-w) = change i p v - change i p w := by
  funext a
  by_cases h : a ∈ Set.range (pair i)
  · obtain ⟨x,rfl⟩ := h
    simp only [change,Pi.sub_apply,(pair i).injective.extend_apply]
    split <;> ring
  simp only [change,Function.extend_apply' _ _ _ h,Pi.sub_apply,Pi.zero_apply,sub_self]

private theorem direct_linear {i : Fin 13} (c : Sites (stage i)) (a : F) (x y : Grid i)
    (l : Lanes i) :
    readings c (extra i) ((a • x + y) l) =
      a • readings c (extra i) (x l) + readings c (extra i) (y l) := by
  have h : padded (s := stage i) (a • x l) = a • padded (s := stage i) (x l) := by
    funext j
    simp only [padded,Pi.smul_apply]
    split <;> simp
  simp [readings,padded_add,h]
  exact ⟨rfl,rfl⟩

private theorem Block.linear (a : F) (v w : Odd i) :
    b.read (a • v + w) = a • b.read v + b.read w ∧
    b.residual z p (a • v + w) = a • b.residual z p v + b.residual z p w := by
  constructor
  · have g : grid i (a • v + w) = a • grid i v + grid i w := rfl
    funext k
    rcases k with ⟨l,j⟩ | k | ⟨l,j⟩
    · exact congrFun (congrArg Prod.fst (direct_linear b.positions.sites a (grid i v) (grid i w) l)) j
    · simp [read,g]
    · exact congrFun (congrArg Prod.snd (direct_linear b.positions.sites a (grid i v) (grid i w) l.val)) j
  funext k
  simp only [residual,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases finSumFinEquiv.symm k with
  | inl j =>
    simp only [Sum.elim_inl,probe,Crossing.reading,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp; ring
  | inr j =>
    simp only [Sum.elim_inr,← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
    apply congrArg (· / _)
    apply Finset.sum_congr rfl
    intro t _
    ring

def Block.measure : Odd i →ₗ[F] Coordinates b where
  toFun v := (b.read v, b.residual z p v)
  map_add' v w := by
    have h := b.linear p z 1 v w
    rw [one_smul,one_smul,one_smul] at h
    exact Prod.ext h.1 h.2
  map_smul' a v := by
    have h := b.linear p z a v 0
    have z₀ := b.linear p z 1 0 0
    simp at z₀
    rw [add_zero,z₀.1,z₀.2,add_zero,add_zero] at h
    exact Prod.ext h.1 h.2

end Ironwood.Privacy.RS.Query
