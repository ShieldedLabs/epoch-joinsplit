import Rust.Search

/-! Forward elimination on a square system with one right hand side.
A missing pivot rejects immediately. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
set_option maxHeartbeats 1300000

def Leading (n k : ℕ) (v : Line) :=
  Free (n+1) k v ∧ ∀ p : Fin (n+1), p.val = k → coeff v p = 1

def Upper (n : ℕ) (a : Matrix) :=
  a.val.length = n ∧ ∀ k (h : k < a.val.length), Leading n k a.val[k]

private def form (n i j k : ℕ) (v : Line) :=
  if k < i then i = j → Leading n k v else Free (n+1) j v

private def Shape (n i j : ℕ) (a : Matrix) :=
  a.val.length = n ∧ ∀ k (h : k < a.val.length), form n i j k a.val[k]

variable {n : ℕ} {a : Matrix} {i j : Usize}

private theorem remaining (h : Shape n i.val j.val a) :
    ∀ k (hk : k < a.val.length), i.val ≤ k → Free (n+1) j.val a.val[k] := by
  intro k hk le
  simpa only [form,ite_eq_right (not_lt.mpr le)] using h.2 k hk

private theorem advance (h : Shape n j.val j.val a) (lt : j.val < n)
    {p : Fin (n+1)} (index : p.val = j.val)
    (ne : ∀ hi : j.val < a.val.length, coeff a.val[j.val] p ≠ 0) :
    eliminate a j ⦃ b => Shape n (j.val+1) (j.val+1) b ∧
      ∀ x : Fin (n+1) → F128, solves b.val x ↔ solves a.val x ⦄ := by
  have hi := lt.trans_eq h.1.symm
  let pre := a.val.take j.val
  let post := a.val.drop (j.val+1)
  have len : pre.length = j.val := by simp [pre,hi.le]
  have cut : a.val = pre ++ a.val[j.val] :: post := by
    unfold pre post
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have free : ∀ v ∈ post, Free (n+1) j.val v := by
    intro v mem
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
    unfold post
    rw [List.getElem_drop]
    exact remaining h _ _ (by omega)
  apply spec_mono (pivot index cut len (remaining h _ hi le_rfl) (ne hi) free)
  rintro b ⟨w,tail,out,fw,one,size,rest,equiv⟩
  refine ⟨⟨?_,?_⟩,equiv⟩
  · rw [out,List.length_append,List.length_cons,len,size]
    simp only [post,List.length_drop,h.1]; omega
  intro k hk
  by_cases early : k < j.val
  · simp only [form,ite_eq_left (by omega : k < j.val+1)]
    have prev := h.2 k (by omega)
    simp only [form,ite_eq_left early] at prev
    simp only [out,List.getElem_append_left (show k < pre.length by omega),pre,List.getElem_take]
    exact prev
  by_cases here : k = j.val
  · subst k
    simp only [form,ite_eq_left (by omega : j.val < j.val+1),
      out,List.getElem_append_right len.le,len,Nat.sub_self,List.getElem_cons_zero]
    intro _
    exact ⟨fw,fun q eq => by rw [show q = p from Fin.ext (eq.trans index.symm),one]⟩
  rw [form,ite_eq_right (by omega)]
  simp only [out,List.getElem_append_right (show pre.length ≤ k by omega)]
  apply rest
  exact (show ∀ l (hl : l < (w :: tail).length), 0 < l → (w :: tail)[l] ∈ tail from
    fun l hl pos => by
      cases l with
      | zero => omega
      | succ l => exact List.getElem_mem (l := tail) (n := l) (by simpa using hl)) _ _ (by omega)

private theorem found (h : Shape n j.val j.val a) (lt : j.val < n)
    {p : Fin (n+1)} (index : p.val = j.val)
    {r : Usize} (lo : j.val ≤ r.val) (hi : r.val < a.val.length)
    (ne : coeff a.val[r.val] p ≠ 0) :
    (do
      let b ← core.slice.Slice.swap a j r
      eliminate b j) ⦃ c => Shape n (j.val+1) (j.val+1) c ∧
        ∀ x : Fin (n+1) → F128, solves c.val x ↔ solves a.val x ⦄ := by
  have stable : ∀ k l, j.val ≤ k → j.val ≤ l → ∀ w, form n j.val j.val l w →
      form n j.val j.val k w := by
    intro k l hk hl w
    simp [form,not_lt.mpr hk,not_lt.mpr hl]
  apply spec_bind (swap (n := n+1) lo hi _ stable h.2)
  rintro b ⟨len,value,holds,eq⟩
  apply spec_mono (advance (a := b) ⟨len.trans h.1,holds⟩ lt index
    (fun hb => by rw [value hb]; exact ne))
  rintro c ⟨hc,cb⟩
  exact ⟨hc,fun x => (cb x).trans (eq x)⟩

theorem forward (columns : Usize) (len : a.val.length = columns.val)
    (width : ∀ k (h : k < a.val.length), a.val[k].val.length = columns.val + 1) :
    echelon a columns ⦃ result => result.1 = true → Upper columns.val result.2 ∧
      ∀ x : Fin (columns.val+1) → F128, solves result.2.val x ↔ solves a.val x ⦄ := by
  unfold echelon echelon_loop0
  apply loop.spec_decr_nat (fun q => columns.val - q.2.val)
    (fun q => q.2.val ≤ columns.val ∧ Shape columns.val q.2.val q.2.val q.1 ∧
      ∀ x : Fin (columns.val+1) → F128, solves q.1.val x ↔ solves a.val x)
  · rintro ⟨b,j⟩ ⟨le,h,eq⟩
    dsimp only at *
    simp only [echelon_loop0.body]
    split
    · have hj : j.val < columns.val := by scalar_tac
      have size := h.1
      let p : Fin (columns.val+1) := ⟨j.val,by omega⟩
      apply spec_bind (search (p := p) (i := j) rfl (by omega) (remaining h))
      rintro r ⟨lo,bound,_,ne⟩
      split
      · exact (spec_ok _).mpr (by simp)
      have hi : r.val < b.val.length := by scalar_tac
      rw [← Aeneas.Std.bind_assoc (core.slice.Slice.swap b j r) (fun u => eliminate u j)]
      apply spec_bind (found h hj (p := p) rfl lo hi (ne hi))
      rintro c ⟨hc,cb⟩
      step as ⟨next,inc⟩
      refine ⟨by omega,?_,fun x => (cb x).trans (eq x),by omega⟩
      rw [inc]; exact hc
    · have stop : j.val = columns.val := by scalar_tac
      apply (spec_ok _).mpr
      refine fun _ => ⟨⟨h.1,?_⟩,eq⟩
      intro k hk
      change k < b.val.length at hk
      have size := h.1
      exact (show j.val = j.val → Leading columns.val k b.val[k] from
        by simpa only [form,ite_eq_left (show k < j.val by omega)] using h.2 k hk) rfl
  · refine ⟨by simp,⟨len,?_⟩,fun _ => Iff.rfl⟩
    intro k hk
    simp only [form,show (0#usize).val = 0 by rfl,Nat.not_lt_zero,ite_false]
    exact ⟨width k hk,fun _ h => by omega⟩

end Ironwood.Verifier.Rust.Gauss
