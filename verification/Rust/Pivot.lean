import Rust.Clear

/-! A pivot step preserves the whole system and puts a one at the
chosen coordinate. Earlier equations remain untouched. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
set_option maxHeartbeats 1100000

variable {n : ℕ}

def solves (lines : List Line) (x : Fin n → F128) :=
  ∀ a ∈ lines, eval (coeff a) x = 0

theorem append (a b : List Line) (x : Fin n → F128) :
    solves (a ++ b) x ↔ solves a x ∧ solves b x := by
  simp [solves, or_imp, forall_and]

theorem cons (a : Line) (b : List Line) (x : Fin n → F128) :
    solves (a :: b) x ↔ eval (coeff a) x = 0 ∧ solves b x := by
  simp [solves]

private theorem replace_below {rest out : Matrix} {pivot : Line}
    (len : out.val.length = rest.val.length)
    (same : ∀ k (hk : k < out.val.length), ∀ x : Fin n → F128, eval (coeff pivot) x = 0 →
      ∀ h : k < rest.val.length, eval (coeff out.val[k]) x = eval (coeff rest.val[k]) x)
    (x : Fin n → F128) (h : eval (coeff pivot) x = 0) :
    solves out.val x ↔ solves rest.val x := by
  constructor
  · intro ok line mem
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
    rw [← same k (by omega) x h hk]
    exact ok _ (List.getElem_mem _)
  · intro ok line mem
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
    rw [same k hk x h (by omega)]
    exact ok _ (List.getElem_mem _)

theorem pivot {a : Matrix} {i j : Usize} {k : Fin n} (index : k.val = j.val)
    {pre post : List Line} {v : Line} (cut : a.val = pre ++ v :: post)
    (len : pre.length = i.val) (free : Free n j.val v)
    (ne : coeff v k ≠ 0) (restFree : ∀ w ∈ post, Free n j.val w) :
    eliminate a i j ⦃ out => ∃ w tail,
      out.val = pre ++ w :: tail ∧ Free n j.val w ∧ coeff w k = 1 ∧
      tail.length = post.length ∧ (∀ y ∈ tail, Free n (j.val+1) y) ∧
      ∀ x : Fin n → F128, solves out.val x ↔ solves a.val x ⦄ := by
  have sz : a.val.length = i.val + 1 + post.length := by
    rw [cut,List.length_append,List.length_cons,len]; omega
  unfold eliminate
  step as ⟨u,hu⟩
  apply spec_bind (core.slice.Slice.split_at_mut.spec a u (by scalar_tac))
  rintro ⟨⟨top,rest⟩,join⟩ ⟨ht,hr,topEq,restEq,back⟩
  dsimp only at *
  have all : a.val = (pre ++ [v]) ++ post := by simp [cut]
  have size : u.val = (pre ++ [v]).length := by simp [hu,len]
  have topData : top.val = pre ++ [v] := by rw [topEq,all,size,List.take_left]
  have restData : rest.val = post := by rw [restEq,all,size,List.drop_left]
  step as ⟨p,set,hp,hset⟩
  have eq : p = v := by
    simp [hp,topData,List.getElem_append_right len.le,len]
  clear hp
  subst p
  have bound : j.val < v.val.length := by rw [free.1,← index]; exact k.isLt
  step as ⟨y,hy⟩
  have value : y = coeff v k := by simp [hy,coeff,index,List.getElem?_eq_getElem bound]
  rw [value]
  apply spec_bind (Native.inv_eq _)
  rintro _ rfl
  simp only [ne,ite_false,core.option.Option.unwrap,ofOption,bind_ok]
  apply spec_bind (Native.precompute _)
  intro inv mul
  apply spec_bind (normalize (of_coeff free.1) j (index ▸ k.isLt) free.2 mul)
  intro w data
  have coeffs := coeff_of data
  have ok : Free n j.val w := by
    refine ⟨by rw [data,List.length_ofFn],fun l lt => ?_⟩
    simp only [coeffs,free.2 l lt,mul_zero]
  have one : coeff w k = 1 := by simp only [coeffs,inv_mul_cancel₀ ne]
  apply spec_bind (below index ok one rest (fun r h => restFree _ (restData ▸ List.getElem_mem h)))
  rintro out ⟨length,changed⟩
  apply (spec_ok _).mpr
  have updated : (set w).val = pre ++ [w] := by
    rw [hset,Slice.set_val_eq,topData,← len]
    simp [List.set_append_right]
  have joined := (back (set w) out (by simp [Slice.length,updated,len,hu])
    (by rw [Slice.length,length]; exact hr)).1
  rw [updated,List.append_assoc,List.singleton_append] at joined
  refine ⟨w,out.val,joined,ok,one,by rw [length,restData],?_,?_⟩
  · intro y hy
    obtain ⟨l,hl,rfl⟩ := List.getElem_of_mem hy
    exact (changed l hl).1
  intro x
  rw [joined,cut,append,append,cons,cons]
  have iff : eval (coeff w) x = 0 ↔ eval (coeff v) x = 0 := by
    simp only [coeffs,eval,mul_assoc,← Finset.mul_sum,mul_eq_zero,inv_eq_zero,ne,false_or]
  apply and_congr_right
  intro _
  rw [← iff,← restData]
  exact and_congr_right (replace_below length (fun l hl => (changed l hl).2) x)

end Ironwood.Verifier.Rust.Gauss
