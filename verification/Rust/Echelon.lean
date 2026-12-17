import Rust.Search

/-! Forward elimination on a square system with one right hand side.
A skipped column puts the pivot count strictly behind the column
counter forever. Thus on success the diagonal consists of ones. -/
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

private theorem advance (h : Shape n i.val j.val a) (lt : i.val < n)
    {p : Fin (n+1)} (index : p.val = j.val)
    (ne : ∀ hi : i.val < a.val.length, coeff a.val[i.val] p ≠ 0) :
    eliminate a i j ⦃ b => Shape n (i.val+1) (j.val+1) b ∧
      ∀ x : Fin (n+1) → F128, solves b.val x ↔ solves a.val x ⦄ := by
  have hi := lt.trans_eq h.1.symm
  let pre := a.val.take i.val
  let post := a.val.drop (i.val+1)
  have len : pre.length = i.val := by simp [pre,hi.le]
  have cut : a.val = pre ++ a.val[i.val] :: post := by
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
  by_cases early : k < i.val
  · simp only [form,ite_eq_left (by omega : k < i.val+1),Nat.add_right_cancel_iff]
    have prev := h.2 k (by omega)
    simp only [form,ite_eq_left early] at prev
    simp only [out,List.getElem_append_left (show k < pre.length by omega),pre,List.getElem_take]
    exact prev
  by_cases here : k = i.val
  · subst k
    simp only [form,ite_eq_left (by omega : i.val < i.val+1),Nat.add_right_cancel_iff,
      out,List.getElem_append_right len.le,len,Nat.sub_self,List.getElem_cons_zero]
    intro same
    rw [same]
    exact ⟨fw,fun q eq => by rw [show q = p from Fin.ext (eq.trans index.symm),one]⟩
  rw [form,ite_eq_right (by omega)]
  simp only [out,List.getElem_append_right (show pre.length ≤ k by omega)]
  apply rest
  exact (show ∀ l (hl : l < (w :: tail).length), 0 < l → (w :: tail)[l] ∈ tail from
    fun l hl pos => by
      cases l with
      | zero => omega
      | succ l => exact List.getElem_mem (l := tail) (n := l) (by simpa using hl)) _ _ (by omega)

private theorem skip (h : Shape n i.val j.val a) (le : i.val ≤ j.val)
    {p : Fin (n+1)} (index : p.val = j.val)
    (zero : ∀ k (hk : k < a.val.length), i.val ≤ k → coeff a.val[k] p = 0) :
    Shape n i.val (j.val+1) a := by
  refine ⟨h.1,?_⟩
  intro k hk
  unfold form
  split
  · intro eq; omega
  have free := remaining h k hk (by omega)
  refine ⟨free.1,?_⟩
  intro q lt
  by_cases same : q.val = j.val
  · rw [show q = p from Fin.ext (same.trans index.symm)]
    exact zero _ _ (by omega)
  exact free.2 _ (by omega)

private theorem found (h : Shape n i.val j.val a) (lt : i.val < n)
    {p : Fin (n+1)} (index : p.val = j.val)
    {r : Usize} (lo : i.val ≤ r.val) (hi : r.val < a.val.length)
    (ne : coeff a.val[r.val] p ≠ 0) :
    (do
      let b ← core.slice.Slice.swap a i r
      eliminate b i j) ⦃ c => Shape n (i.val+1) (j.val+1) c ∧
        ∀ x : Fin (n+1) → F128, solves c.val x ↔ solves a.val x ⦄ := by
  have stable : ∀ k l, i.val ≤ k → i.val ≤ l → ∀ w, form n i.val j.val l w →
      form n i.val j.val k w := by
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
  simp only [echelon,core.slice.Slice.is_empty,Slice.length,bind_ok,decide_eq_true_eq]
  split
  · rename_i empty
    apply (spec_ok _).mpr
    exact fun _ => ⟨⟨len,fun _ h => by dsimp only at h; omega⟩,fun _ => Iff.rfl⟩
  unfold echelon_loop0
  apply loop.spec_decr_nat (fun q => columns.val - q.2.2.val)
    (fun q => q.2.1.val ≤ q.2.2.val ∧ q.2.1.val < columns.val ∧
      Shape columns.val q.2.1.val q.2.2.val q.1 ∧
      ∀ x : Fin (columns.val+1) → F128, solves q.1.val x ↔ solves a.val x)
  · rintro ⟨b,i,j⟩ ⟨le,lt,h,eq⟩
    dsimp only at *
    simp only [echelon_loop0.body]
    split
    · have hj : j.val < columns.val := by scalar_tac
      have size := h.1
      let p : Fin (columns.val+1) := ⟨j.val,by omega⟩
      apply spec_bind (search (p := p) rfl (by omega) (remaining h))
      rintro r ⟨lo,_,zeros,ne⟩
      split
      · have hi : r.val < b.val.length := by scalar_tac
        rw [← Aeneas.Std.bind_assoc (core.slice.Slice.swap b i r) (fun u => eliminate u i j)]
        apply spec_bind (found h lt (p := p) rfl lo hi (ne hi))
        rintro c ⟨hc,cb⟩
        have sz := hc.1
        step as ⟨next,inc⟩
        split
        · have full : i.val + 1 = columns.val := by scalar_tac
          have same : i.val = j.val := by omega
          apply (spec_ok _).mpr
          refine fun _ => ⟨⟨sz,?_⟩,fun x => (cb x).trans (eq x)⟩
          intro k hk
          dsimp only at hk
          have ready := hc.2 k hk
          rw [form,ite_eq_left (by omega)] at ready
          exact ready (by omega)
        · have more : next.val < columns.val := by scalar_tac
          step as ⟨j',inc'⟩
          refine ⟨by omega,more,?_,fun x => (cb x).trans (eq x),by omega⟩
          rw [inc,inc']; exact hc
      · have hi : b.val.length ≤ r.val := by scalar_tac
        step as ⟨j',inc⟩
        refine ⟨by omega,lt,?_,eq,by omega⟩
        rw [inc]
        exact skip h le (p := p) rfl (fun k hk low => zeros k hk low (by omega))
    · exact (spec_ok _).mpr (by simp)
  · refine ⟨le_rfl,?_,⟨len,?_⟩,fun _ => Iff.rfl⟩
    · change 0 < columns.val; omega
    intro k hk
    simp only [form,show (0#usize).val = 0 by rfl,Nat.not_lt_zero,ite_false]
    exact ⟨width k hk,fun _ h => by omega⟩

end Ironwood.Verifier.Rust.Gauss
