import Rust.Scale

/-! A position contributes a product over the already folded variables
times a monomial evaluation on the remaining variables. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Drift.Binary
set_option maxHeartbeats 1200000

variable {n m : ℕ}

def foldedValue (x : ℕ → F128) (r : Fin n → F128) (a : Cube m F128) :=
  (∏ i, (1 + r i * (1 + x i.val))) *
    ∑ b, (∏ j, if b j then x (n+j.val) else 1) * a b

private theorem scale_eq (cs : Slice U64) (r : Fin n → F128) (x : ℕ → GF64)
    (size : cs.val.length = n) (values : ∀ i (hi : i < cs.val.length), word cs.val[i] = x i) :
    codeScale (List.ofFn r) cs.val =
      ∏ i, (1 + r i * (1 + algebraMap GF64 GF128 (x i.val))) := by
  rw [codeScale,← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [size]
  intro i hi hg
  rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,embed,values]

theorem folded {d : Domain} {pos : Usize} {x : ℕ → GF64}
    (table : Coordinates d pos x) (depth : d.tw.val.length = n+m)
    (v : Slice F128) (a : Cube m F128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index m).symm))
    (folds : Slice F128) (r : Fin n → F128) (rs : folds.val = List.ofFn r) (w : F128) :
    d.folded_value v pos folds w ⦃ z => z =
      w * foldedValue (fun i => algebraMap GF64 GF128 (x i)) r a ⦄ := by
  have size : folds.len.val = n := by change folds.val.length = n; rw [rs,List.length_ofFn]
  unfold Domain.folded_value
  apply spec_bind (coordinates table 0#usize d.tw.len (by simp) (le_refl _))
  rintro coords ⟨len,get⟩
  have eq : coords.deref.val = coords.val := by simp [alloc.vec.Vec.deref]
  have length : coords.val.length = n+m := len.trans depth
  have le : folds.len.val ≤ coords.deref.length := by rw [size,Slice.length,eq,length]; omega
  apply spec_bind (core.slice.Slice.split_at.spec _ _ le)
  rintro ⟨lo,hi⟩ ⟨low,high,front,suffix⟩
  rw [eq,size] at front suffix
  have l : lo.val.length = n := low.trans size
  have h : hi.val.length = m := by simp [suffix,length]
  have dataL : ∀ i (hi : i < lo.val.length), word lo.val[i] = x i := by
    intro i hi
    simp only [front,List.getElem_take,get,show (0#usize).val = 0 by rfl,Nat.zero_add]
  have dataH : ∀ i (hk : i < hi.val.length), word hi.val[i] = x (n+i) := by
    intro i hk
    simp only [suffix,List.getElem_drop,get,show (0#usize).val = 0 by rfl,Nat.zero_add]
  apply spec_bind (scale folds lo (by rw [rs,List.length_ofFn,l]) w)
  rintro _ rfl
  have small := table.depth
  apply spec_bind (monomial_dot hi (fun j => x (n+j)) h (by omega) dataH v a data)
  rintro _ rfl
  rw [mul_ok,spec_ok,rs,scale_eq lo r x l dataL,mul_assoc]
  rfl

end Ironwood.Verifier.Rust.Native
