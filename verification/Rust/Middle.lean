import Rust.SmallProduct

/-! Cross terms are first collected in a separate array. Only
after every outside coefficient has been read can the middle be
added into the overlapping part of the output. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

private def corrected (n : ℕ) (a b : Coeff) (i k : ℕ) :=
  if k < i then middle n a b k else prodAt n (halves n a) (halves n b) k

private def inserted (n : ℕ) (a b : Coeff) (i k : ℕ) :=
  outside n a b k + if n ≤ k ∧ k < n+i then middle n a b (k-n) else 0

variable {n : ℕ} {a b : Coeff} {N : Usize} {mid : Std.Array UnredAcc N}
    {out : Slice UnredAcc}

private theorem fixMiddle (len : N.val = 2*n) (size : 4*n ≤ Usize.max)
    (first : Holds mid.val (2*n) (prodAt n (halves n a) (halves n b)))
    (second : Holds out.val (4*n) (outside n a b)) :
    combine_loop0 mid out 0#usize ⦃ s => Holds s.val (2*n) (middle n a b) ⦄ := by
  unfold combine_loop0
  apply loop.spec_decr_nat (fun s => N.val - s.2.val)
    (fun s => s.2.val ≤ N.val ∧ Holds s.1.val (2*n) (corrected n a b s.2.val))
  · rintro ⟨s,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [combine_loop0.body]
    split
    · rename_i lt
      have small : i.val < 2*n := by scalar_tac
      have count := second.1
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨j,hj⟩
      step as ⟨z,hz⟩
      rw [hx,hy,hz]
      apply spec_bind (add_ok (second.2 i.val _) (second.2 j.val _))
      intro p hp
      apply spec_bind (add_ok (inv.2 i.val _) hp)
      intro q hq
      step as ⟨t,ht⟩
      step as ⟨k,hk⟩
      rw [hk,ht,Array.set_val_eq]
      refine ⟨by scalar_tac,write inv ?_ ?_,by scalar_tac⟩
      · rw [corrected,ite_eq_left (by omega)]
        rw [corrected,ite_eq_right (by omega),outside,ite_eq_left small,
          outside,ite_eq_right (by omega),hj,len,Nat.add_sub_cancel_left] at hq
        exact hq
      intro m _ ne
      simp only [corrected,show (m < i.val) = (m < i.val+1) by apply propext; omega]
    · simp only [spec_ok]
      refine ⟨inv.1,fun j hj => ?_⟩
      have h := inv.2 j hj
      rw [corrected,ite_eq_left (by have := inv.1; scalar_tac)] at h
      exact h
  · refine ⟨by scalar_tac,?_⟩
    rw [show corrected n a b (0#usize).val = prodAt n (halves n a) (halves n b) by
      funext j; exact ite_eq_right (by scalar_tac)]
    exact first

private theorem addMiddle (len : N.val = 2*n) (size : 4*n ≤ Usize.max)
    (first : Holds mid.val (2*n) (middle n a b))
    (second : Holds out.val (4*n) (outside n a b)) :
    combine_loop1 mid out 0#usize ⦃ s => Holds s.val (4*n) (prodAt (2*n) a b) ⦄ := by
  unfold combine_loop1
  apply loop.spec_decr_nat (fun s => N.val - s.2.val)
    (fun s => s.2.val ≤ N.val ∧ Holds s.1.val (4*n) (inserted n a b s.2.val))
  · rintro ⟨s,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [combine_loop1.body]
    split
    · rename_i lt
      have small : i.val < 2*n := by scalar_tac
      have count := inv.1
      step as ⟨h,hh⟩
      have half : h.val = n := by scalar_tac
      step as ⟨j,hj⟩
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      rw [hx,hy]
      apply spec_bind (add_ok (inv.2 j.val _) (first.2 i.val _))
      intro q hq
      step as ⟨k,hk⟩
      step as ⟨w,hw⟩
      step as ⟨l,hl⟩
      rw [hl,hw,Slice.set_val_eq]
      refine ⟨by scalar_tac,write inv ?_ ?_,by scalar_tac⟩
      · rw [inserted,ite_eq_left (by omega),hk,half,Nat.add_sub_cancel_left]
        rw [inserted,ite_eq_right (by omega),add_zero,hj,half] at hq
        exact hq
      intro m _ ne
      simp only [inserted,show (m < n+i.val) = (m < n+(i.val+1)) by apply propext; omega]
    · simp only [spec_ok]
      refine ⟨inv.1,fun j hj => ?_⟩
      have h := inv.2 j hj
      rw [double]
      rw [inserted,show n+i.val = 3*n by scalar_tac] at h
      exact h
  · refine ⟨by scalar_tac,?_⟩
    rw [show inserted n a b (0#usize).val = outside n a b by
      funext j; rw [inserted,ite_eq_right (by scalar_tac),add_zero]]
    exact second

theorem merged (len : N.val = 2*n) (size : 4*n ≤ Usize.max)
    (first : Holds mid.val (2*n) (prodAt n (halves n a) (halves n b)))
    (second : Holds out.val (4*n) (outside n a b)) :
    epoch_joinsplit.frobenius.algebra.combine mid out
      ⦃ r => Holds r.2.val (2*(2*n)) (prodAt (2*n) a b) ⦄ := by
  unfold epoch_joinsplit.frobenius.algebra.combine
  apply spec_bind (fixMiddle len size first second)
  intro _ fixed
  apply spec_bind (addMiddle len size fixed second)
  intro _ done
  rw [spec_ok,show 2*(2*n) = 4*n by omega]
  exact done

end Ironwood.Verifier.Rust.Native.Convolution
