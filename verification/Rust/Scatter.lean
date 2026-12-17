import Rust.EmitColumns

/-! Scattering one weight changes exactly one bucket for each digit.
Its effect on the column sums depends only on the corresponding bits. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Columns
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.evaluate
open Convolution (get Coeff)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200

def contribution (bits : ℕ) (weight : F128) (k : ℕ) :=
  if bits.testBit k then weight else 0

private theorem deposit (a : Digit) (j : Usize) (lt : j.val < 16) (w : F128) (k : ℕ) :
    column (a.set j (a.val[j.val]'(by scalar_tac) + w)) 4 k =
      column a 4 k + contribution j.val w k := by
  have delta : contribution j.val w k =
      ∑ l ∈ range (2^4), if j.val = l then contribution l w k else 0 := by
    simp [sum_ite_eq,lt]
  rw [column,column,delta,← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have len : l < 16 := mem_range.mp hl
  rw [get (by scalar_tac),get (by scalar_tac)]
  simp only [Array.set_val_eq,List.getElem_set,contribution]
  by_cases hit : j.val = l
  · subst l; split <;> simp_all only [ite_true,add_zero]
  · simp [hit]

private theorem nibble (bits c k : ℕ) (lt : k < 4) :
    ((bits >>> (4*c)) % 16).testBit k = bits.testBit (4*c+k) := by
  rw [show (16:ℕ) = 2^4 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [lt]

theorem scatter {b : Buckets} {v : Coeff} (data : Stores b v) (w : F128) (bits : U128) :
    columns_loop0_loop0 b w bits 0#usize
      ⦃ a => Stores a (v + contribution bits.val w) ⦄ := by
  unfold columns_loop0_loop0
  apply loop.spec_decr_nat (fun s => 32 - s.2.val)
    (fun s => s.2.val ≤ 32 ∧ ∀ j (hj : j < s.1.val.length) k, k < 4 →
      column s.1.val[j] 4 k = (if j < s.2.val then v + contribution bits.val w else v) (4*j+k))
  · rintro ⟨a,c⟩ ⟨le,old⟩
    dsimp only at le old
    simp only [columns_loop0_loop0.body]
    split
    · step as ⟨i,hi⟩
      step as ⟨r,hr⟩
      simp only [lift,bind_ok]
      let j := UScalar.cast .Usize (r &&& 15#u128)
      have digit : j.val = (bits.val >>> (4*c.val)) % 16 := by
        unfold j
        rw [UScalar.cast_val_eq,UScalar.val_and,hr,hi,show (15#u128).val = 2^4-1 by rfl,
          Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by scalar_tac)]
      have lt : j.val < 16 := by rw [digit]; omega
      have width : (UScalar.cast .Usize (r &&& 15#u128)).val < 16 := lt
      step as ⟨u,hu⟩
      step as ⟨z,hz⟩
      rw [xor_eq,bind_ok]
      step as ⟨d,back,hd,hback⟩
      step as ⟨t,ht⟩
      step as ⟨n,hn⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      intro l hl k hk
      simp only [hback,Array.set_val_eq,List.getElem_set,ht,hd,hz,hu]
      by_cases hit : c.val = l
      · subst l
        rw [ite_eq_left rfl,ite_eq_left (by omega),deposit _ j lt,old _ _ _ hk,ite_eq_right (by omega)]
        simp only [Pi.add_apply,contribution,digit,nibble _ _ _ hk]
      · rw [ite_eq_right hit,old _ _ _ hk]
        simp only [show (l < n.val) = (l < c.val) by apply propext; omega]
    · rw [spec_ok]
      intro j hj _ k hk
      rw [old _ _ _ hk,ite_eq_left (by scalar_tac)]
  · refine ⟨by scalar_tac,?_⟩
    intro j hj k hk
    rw [ite_eq_right (by scalar_tac)]
    exact data j hj (by omega) k hk

end Ironwood.Verifier.Rust.Native.Columns
