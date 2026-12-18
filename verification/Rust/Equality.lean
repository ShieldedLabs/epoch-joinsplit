import Rust.Precomp
import Drift.Binary.Index
import Mathlib.Algebra.CharP.Two

/-! The equality table doubles at each fold. Rust overwrites the
low half in place and appends the high half in the same order. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Equality
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.eq epoch_joinsplit.field.gf128
open Drift.Binary Ironwood.Inner
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

def weight (r : ℕ → GF128) : ℕ → ℕ → GF128
  | 0, _ => 1
  | d+1, i => if i < 2^d then (1 + r d) * weight r d i else r d * weight r d (i-2^d)

theorem basis_eq (r : ℕ → GF128) {n} (x : Bits n) :
    weight r n (Drift.Coding.index _ x).val = basis (fun j => r j.val) x := by
  induction n with
  | zero => simp [weight,basis]
  | succ n ih =>
    let y : Bits n := fun j => x j.castSucc
    have idx : (Drift.Coding.index _ x).val =
        (Drift.Coding.index _ y).val + (if x (Fin.last n) then 2^n else 0) := by
      change (∑ j : Fin (n+1), (finTwoEquiv.symm (x j)).val * 2^j.val) =
        (∑ j : Fin n, (finTwoEquiv.symm (x j.castSucc)).val * 2^j.val) + _
      rw [Fin.sum_univ_castSucc,Fin.val_last]
      cases x (Fin.last n) <;> simp <;> rfl
    have small := (Drift.Coding.index _ y).isLt
    specialize ih y
    unfold basis at ih ⊢
    rw [idx,weight,Fin.prod_univ_castSucc]
    cases x (Fin.last n) <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,
      Nat.add_sub_cancel,ite_eq_left small,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left _ _)),
      ih,Fin.val_last,Fin.val_castSucc,CharTwo.sub_eq_add] <;> rw [mul_comm]

abbrev Buffer := alloc.vec.Vec F128

def Holds (buf : Buffer) (n : ℕ) (f : ℕ → GF128) :=
  buf.val.length = n ∧ ∀ i (hi : i < buf.val.length), buf.val[i] = f i

private def during (r : ℕ → GF128) (d i j : ℕ) :=
  if j < i ∨ 2^d ≤ j then weight r (d+1) j else weight r d j

private theorem double {d : ℕ} (r : ℕ → GF128) {buf : Buffer}
    (init : Holds buf (2^d) (weight r d)) (room : 2^(d+1) ≤ Usize.max)
    {p q : PrecompR} (hi : Multiplier (r d) p) (lo : Multiplier (1+r d) q) :
    eq_table_boolean_scaled_loop0_loop0 buf p q buf.len 0#usize
      ⦃ v => Holds v (2^(d+1)) (weight r (d+1)) ⦄ := by
  have size : buf.len.val = 2^d := init.1
  rw [pow_succ,Nat.mul_two] at room ⊢
  unfold eq_table_boolean_scaled_loop0_loop0
  apply loop.spec_decr_nat (fun s => 2^d - s.2.val)
    (fun s => s.2.val ≤ 2^d ∧ Holds s.1 (2^d + s.2.val) (during r d s.2.val))
  · rintro ⟨v,i⟩ ⟨le,len,data⟩
    dsimp only at le len data
    simp only [eq_table_boolean_scaled_loop0_loop0.body]
    split
    · rename_i lt
      have small : i.val < 2^d := by scalar_tac
      step as ⟨x,hx⟩
      have xval : x = weight r d i.val := by
        rw [hx,data,during,ite_eq_right (by omega)]
      subst x
      apply spec_bind (lo _)
      rintro _ rfl
      step
      apply spec_bind (hi _)
      rintro _ rfl
      step
      · simp [index_mut_back_post,len]; omega
      step as ⟨k,hk⟩
      rw [hk]
      refine ⟨by omega,⟨?_,?_⟩,by omega⟩
      · simp [tbl2_post,index_mut_back_post,len,Nat.add_assoc]
      rw [tbl2_post,index_mut_back_post,alloc.vec.Vec.set_val_eq,xval]
      intro j hj
      rw [List.length_append,List.length_set,List.length_singleton] at hj
      by_cases old : j < v.val.length
      · rw [List.getElem_append_left (by simpa using old)]
        by_cases hit : j = i.val
        · subst j
          rw [List.getElem_set_self,during,ite_eq_left (by omega),weight,ite_eq_left small]
        simp only [List.getElem_set_ne (Ne.symm hit),data j old,during,during,
          show (j < i.val ∨ 2^d ≤ j) = (j < i.val+1 ∨ 2^d ≤ j) by apply propext; omega]
      have last : j = v.val.length := by omega
      subst j
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_set,Nat.sub_self,
        List.getElem_cons_zero,len,during,weight,
        Nat.add_sub_cancel_left]
      rw [ite_eq_left (by omega),ite_eq_right (by omega)]
    · have done : i.val = 2^d := by scalar_tac
      rw [done] at data len
      apply (spec_ok _).mpr
      exact ⟨len,fun j hj => (data j hj).trans (ite_eq_left (by omega))⟩
  · refine ⟨Nat.zero_le _,init.1,?_⟩
    intro i h
    have := h.trans_eq init.1
    rw [init.2,during,ite_eq_right (by change ¬(i < 0 ∨ _); omega)]

theorem table (point : Slice F128) (r : ℕ → GF128)
    (small : point.val.length < 32)
    (values : ∀ i (hi : i < point.val.length), point.val[i] = r i) :
    eq_table_boolean point ⦃ v => Holds v (2^point.val.length) (weight r point.val.length) ⦄ := by
  simp only [eq_table_boolean,F128.ONE,bind_ok,eq_table_boolean_scaled]
  apply spec_bind (powerOfTwo point.len small)
  intro capacity _
  have room : 2^point.val.length ≤ Usize.max := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show point.val.length ≤ 31 by omega))
    scalar_tac
  step as ⟨start,initial⟩
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  unfold eq_table_boolean_scaled_loop0
  apply loop.spec_decr_nat (fun p => point.val.length - p.2.val)
    (fun p => p.2.val ≤ point.val.length ∧ Holds p.1 (2^p.2.val) (weight r p.2.val))
  · rintro ⟨buf,k⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [eq_table_boolean_scaled_loop0.body]
    split
    · rename_i lt
      have bound : k.val < point.val.length := lt
      step as ⟨a,ha⟩
      rw [ha,values]
      apply spec_bind (precompute _)
      intro p hp
      simp only [F128.ONE,bind_ok,xor_eq]
      apply spec_bind (precompute _)
      intro q hq
      apply spec_bind (double r inv ((Nat.pow_le_pow_right (by decide : 0 < 2) bound).trans room) hp hq)
      intro out ok
      step as ⟨j,hj⟩
      rw [hj]
      exact ⟨bound,ok,by omega⟩
    · have eq : k.val = point.val.length := by scalar_tac
      rw [eq] at inv
      exact (spec_ok _).mpr inv
  · simp [Holds,initial,alloc.vec.Vec.with_capacity,weight]

end Ironwood.Verifier.Rust.Native.Equality
