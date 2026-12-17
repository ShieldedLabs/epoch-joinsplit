import Rust.Hankel

/-! Check the reversal and the corrections at both ends of the
translated 64-coefficient conversion. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

private theorem run {α : Type} {r : Result α} {a : α} (h : r ⦃ x => x = a ⦄) :
    r = ok a := by
  cases r <;> simp_all

private theorem readAt (a : Poly) (i : Usize) (hi : i.val < 64) :
    Array.index_usize a i = ok (lookup a.val i.val) := by
  rw [get (by scalar_tac)]
  exact run (Array.index_usize_spec _ _ (by scalar_tac))

private theorem writeAt (a : Poly) (i : Usize) (v : F128) (hi : i.val < 64) :
    Array.update a i v = ok (a.set i v) :=
  run (Array.update_spec _ _ _ (by scalar_tac))

private theorem updated (a : Poly) (i : Usize) (v : F128) (j : ℕ) (hj : j < 64) :
    lookup (a.set i v).val j = if i.val = j then v else lookup a.val j := by
  rw [get (by scalar_tac),get (by scalar_tac)]
  simp only [Array.set_val_eq,List.getElem_set]

private theorem reversed (a : Poly) (i : ℕ) (hi : i < 64) :
    lookup (Array.from_slice a (core.slice.Slice.reverse (Array.to_slice a))).val i =
      lookup a.val (63-i) := by
  rw [Array.from_slice_val _ _ (by simp [core.slice.Slice.reverse])]
  simp only [core.slice.Slice.reverse,Slice.from_val,Array.val_to_slice]
  rw [get (by simp; omega),List.getElem_reverse,get (by scalar_tac)]
  congr 1
  simp

private def encoded (w : Coeff) (j : ℕ) :=
  w (63-j) + (if j = 0 then w 0 + w 2 + w 3 else if j = 1 then w 1 + w 2
    else if j = 2 then w 0 + w 1 else if j = 3 then w 0 else 0)

private theorem inverse (w : Coeff) (hw : Recurs w) : dualAt (encoded w) = w := by
  apply extendsUnique _ _ (dual_recurs _) hw
  intro i hi
  rw [corners _ i hi]
  by_cases low : i < 60
  · simp only [encoded,ite_eq_right (by omega : ¬60 ≤ i),ite_eq_right (by omega : ¬61 ≤ i),
      ite_eq_right (by omega : ¬63 ≤ i),ite_eq_right (by omega : 63-i ≠ 0),
      ite_eq_right (by omega : 63-i ≠ 1),ite_eq_right (by omega : 63-i ≠ 2),
      ite_eq_right (by omega : 63-i ≠ 3),show 63-(63-i)=i by omega,add_zero]
  have cancel (x y : F128) : x + y + y = x := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rcases (by omega : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63) with rfl|rfl|rfl|rfl <;>
    norm_num [encoded,← add_assoc,cancel]

def Encodes (a : Poly) (w : Coeff) : Prop := dualAt (lookup a.val) = w

private theorem reads_at {xs : List F128} {w : Coeff} (h : Reads xs 64 w)
    (i : ℕ) (hi : i < 64) : lookup xs i = w i := by
  rw [get (by rw [h.1]; exact hi),h.2]

theorem encode {a : Poly} {w : Coeff} (data : Reads a.val 64 w) (hw : Recurs w) :
    encode64 a ⦃ b => Encodes b w ⦄ := by
  simp (disch := decide) only [encode64,Array.to_slice_mut,lift,bind_ok,readAt,
    xor_eq,writeAt]
  apply (spec_ok _).mpr
  unfold Encodes
  refine Eq.trans ?_ (inverse w hw)
  funext i
  refine dot_reads (n := 64) ?_ _ _ le_rfl
  refine ⟨by simp,fun j hj => ?_⟩
  have lt : j < 64 := by simpa using hj
  rw [← get hj]
  simp (disch := first | exact lt | decide | omega) only [updated,reversed,reads_at data]
  clear hj
  simp [encoded]
  split_ifs <;> first | omega | subst j; simp [add_assoc] | simp

theorem decode (a : Poly) :
    decode64 a ⦃ b => Reads b.val 64 (dualAt (lookup a.val)) ⦄ := by
  simp (disch := decide) only [decode64,Array.to_slice_mut,lift,bind_ok,readAt,
    xor_eq,writeAt]
  apply (spec_ok _).mpr
  refine ⟨by simp,fun i hi => ?_⟩
  have lt : i < 64 := by simpa using hi
  rw [← get hi,corners _ i lt]
  clear hi
  simp (disch := first | exact lt | decide) only [updated,reversed]
  simp
  by_cases low : i < 60
  · split_ifs <;> first | omega | simp
  rcases (by omega : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63) with rfl|rfl|rfl|rfl <;>
    norm_num <;> abel

end Ironwood.Verifier.Rust.Native.Convolution
