import Rust.TowerAdjoint

/-! Each digit groups together the weights with the same four bits.
Folding its upper half into its lower half emits one bit sum and
preserves the remaining sums. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Columns
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.evaluate
open Convolution (get)
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

abbrev Digit := Std.Array F128 16#usize

def column (b : Digit) (d k : ℕ) :=
  ∑ j ∈ range (2^d), if j.testBit k then lookup b.val j else 0

private def high (b : Digit) (h n : ℕ) := ∑ j ∈ range n, lookup b.val (h+j)

private theorem top (b : Digit) (d : ℕ) : column b (d+1) d = high b (2^d) (2^d) := by
  rw [column,pow_succ,mul_two,sum_range_add]
  rw [sum_eq_zero (s := range (2^d)) (by
    intro i hi
    simp only [Nat.testBit_lt_two_pow (mem_range.mp hi),Bool.false_eq_true,ite_false]),zero_add]
  refine sum_congr rfl fun j hj => ?_
  simp only [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (mem_range.mp hj),Bool.not_false,ite_true]

private theorem keep {b c : Digit} {d : ℕ}
    (merge : ∀ j, j < 2^d → lookup c.val j = lookup b.val j + lookup b.val (2^d+j))
    (k : ℕ) (lt : k < d) : column c d k = column b (d+1) k := by
  rw [column,column,pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [merge j (mem_range.mp hj),Nat.testBit_two_pow_add_gt lt]
  split <;> simp

private def Progress (b c : Digit) (h n : ℕ) :=
  ∀ j, j < 16 → lookup c.val j = if j < n then
    lookup b.val j + lookup b.val (h+j) else lookup b.val j

theorem fold (b : Digit) (half : Usize) (d : ℕ) (size : half.val = 2^d) (fit : half.val ≤ 8) :
    fold_digit b half ⦃ r => r.1 = column b (d+1) d ∧
      ∀ k, k < d → column r.2 d k = column b (d+1) k ⦄ := by
  simp only [fold_digit,F128.ZERO,bind_ok,fold_digit_loop]
  apply loop.spec_decr_nat (fun s => half.val - s.2.2.val)
    (fun s => s.2.2.val ≤ half.val ∧ s.2.1 = high b half.val s.2.2.val ∧
      Progress b s.1 half.val s.2.2.val)
  · rintro ⟨c,t,j⟩ ⟨le,eq,data⟩
    dsimp only at le eq data
    simp only [fold_digit_loop.body]
    split
    · step as ⟨k,hk⟩
      step as ⟨v,hv⟩
      rw [xor_eq,bind_ok]
      step as ⟨u,hu⟩
      rw [xor_eq,bind_ok]
      step as ⟨a,ha⟩
      step as ⟨i,hi⟩
      rw [← get, data _ (by scalar_tac),ite_eq_right (by omega),hk] at hv
      rw [← get, data _ (by scalar_tac),ite_eq_right (by omega)] at hu
      refine ⟨by scalar_tac,?_,?_,by scalar_tac⟩
      · rw [hi,high,sum_range_succ,eq,hv]; rfl
      intro l lt
      rw [get (by scalar_tac)]
      simp only [ha,Array.set_val_eq,List.getElem_set,hu,hv,hi]
      rw [← get]
      by_cases hit : j.val = l
      · subst l; simp
      · rw [ite_eq_right hit,data l lt]
        simp only [show (l < j.val+1) = (l < j.val) by apply propext; omega]
    · have last : j.val = half.val := by scalar_tac
      rw [spec_ok]
      refine ⟨by rw [eq,last,size,top],keep ?_⟩
      intro l lt
      rw [data _ (by omega),ite_eq_left (by omega),size]
  · exact ⟨by scalar_tac,by simp [high],fun j _ => by simp⟩

end Ironwood.Verifier.Rust.Native.Columns
