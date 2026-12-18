import Review.Rank.PositionColumn
import Privacy.Sender

/-! Order the columns by their last occupied slot. Every nonzero
combination still occupies its last selected slot. The inherited code
reads these slots at twice their index. -/
noncomputable section
namespace Review.Fields.Tests
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete
open Query.Fold Polynomial Drift.Coding
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 350000
open Finset Query Outer
namespace Columns

variable {i : Fin 13} {n : ℕ} (c : Sites (stage i)) (order : Ordered c.code)
  (cols : Fin n → Pivot i)

def mix : (Fin n → F) →ₗ[F] Grid i :=
  ∑ j, (LinearMap.proj j).smulRight (column c order (cols j))

theorem mix_apply (v : Fin n → F) : mix c order cols v = ∑ j, v j • column c order (cols j) := by
  simp only [mix,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

variable (rise : StrictMono fun j => (peak (cols j)).val)
include rise

theorem last (v : Fin n → F) (nz : v ≠ 0) : mix c order cols v ≠ 0 := by
  have nonempty : (univ.filter fun j => v j ≠ 0).Nonempty := by
    by_contra empty
    apply nz
    funext j
    exact not_ne_iff.mp fun h => empty ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨j,mem,largest⟩ := exists_max_image _ id nonempty
  intro zero
  have eq := congrFun (congrFun zero (cols j).1.val) (level (cols j))
  simp only [mix_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  rw [sum_eq_single j] at eq
  · exact mul_ne_zero (mem_filter.mp mem).2 (column_peak c order (cols j)) eq
  · intro a _ ne
    by_cases h : v a = 0
    · rw [h,zero_mul]
    have lt : a < j := lt_of_le_of_ne (largest a (mem_filter.mpr ⟨mem_univ _,h⟩)) ne
    rw [column_before c order (cols a) _ _ (rise lt),mul_zero]
  simp

theorem support (k : Fin n) (v : Fin n → F) (small : ∀ j, k.val < j.val → v j = 0)
    (j : Fin (Height i)) (l : Lanes i)
    (later : (peak (cols k)).val < (addressOf i (j,l)).val) :
    mix c order cols v l j = 0 := by
  simp only [mix_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_eq_zero
  intro a _
  by_cases le : a ≤ k
  · exact mul_eq_zero_of_right _ (column_before c order _ _ _ ((rise.monotone le).trans_lt later))
  exact mul_eq_zero_of_left (small a (lt_of_not_ge le)) _

variable {s : Schedule} (code : Outer.RS.Code s F)
  (fit : 2 * (recovery i).prefixSize ≤ 2^s.shape.m)

omit rise in
private theorem embed_zero (x : Grid i) (zero : Sender.embed i s x = 0)
    (fit : 2 * (recovery i).prefixSize ≤ 2^s.shape.m) : x = 0 := by
  funext l j
  let u := addressOf i (j,l)
  let k : Fin (2^s.shape.m) := ⟨2*u.val,by have := u.isLt; omega⟩
  have h := congrFun zero ((index _).symm k)
  simp only [Sender.embed,LinearMap.pi_apply,Equiv.apply_symm_apply,k] at h
  have yes : 2*u.val % 2 = 0 ∧ 2*u.val / 2 < (recovery i).prefixSize := by have := u.isLt; omega
  rw [dite_eq_left yes,show (⟨2*u.val / 2,yes.2⟩ : Fin _) = u from Fin.ext (by simp)] at h
  simpa only [u,Equiv.symm_apply_apply,LinearMap.comp_apply,LinearMap.proj_apply] using! h

def encode := code.encode.comp ((Sender.embed i s).comp (mix c order cols))

include fit in
theorem roots (ord : Ordered code) (k : Fin n) (v : Fin n → F) (nz : v ≠ 0)
    (small : ∀ j, k.val < j.val → v j = 0) :
    #{x | encode c order cols code v x = 0} ≤ 2 * (peak (cols k)).val := by
  let a := Sender.embed i s (mix c order cols v)
  let zeros := univ.filter fun x => code.encode a x = 0
  have deg : (code.basis a).val.natDegree ≤ 2 * (peak (cols k)).val := by
    apply ord
    intro j large
    simp only [a,Sender.embed,LinearMap.pi_apply]
    split
    · rename_i h
      let p : Fin (recovery i).prefixSize := ⟨(index _ j).val / 2,h.2⟩
      apply support c order cols rise k v small ((addressOf i).symm p).1 ((addressOf i).symm p).2
      rw [Prod.mk.eta,Equiv.apply_symm_apply]
      dsimp only [p]
      omega
    rfl
  change zeros.card ≤ _
  by_contra! many
  have eq : (code.basis a).val = (0 : F[X]) := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (code.points.injective.comp (Subtype.val_injective (p := (· ∈ zeros))))
    · intro x
      rw [Polynomial.eval_zero]
      exact (mem_filter.mp x.property).2
    rw [Fintype.card_coe,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact deg.trans_lt many
  exact last c order cols rise v nz (embed_zero _ (code.basis.injective
    (by rw [map_zero]; exact Subtype.ext eq)) fit)

end Columns
end Review.Fields.Tests
