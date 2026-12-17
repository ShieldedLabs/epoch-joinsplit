import Rust.Middle

/-! One proof for the four macro expansions. Each specialization
is definitionally the corresponding translated Rust function. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius
open core.slice.index
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {n : ℕ} {a b : Coeff}

open algebra.halves.closure.Insts in
private theorem sums (h : Usize) (size : h.val = n) {u : Slice F128}
    (input : Reads u.val (2*n) a) :
    algebra.halves h u ⦃ r => Reads r.val n (halves n a) ⦄ := by
  unfold algebra.halves
  apply spec_mono (core.array.from_fn.spec h
    (CoreOpsFunctionFnMutTupleUsizeF128 h) u (fun _ c => c = u)
    (fun i z => z = halves n a i) rfl ?_)
  · intro v hv
    exact ⟨by simp [size],hv⟩
  rintro i c lt rfl
  have len := input.1
  change CoreOpsFunctionFnMutTupleUsizeF128.call_mut c i ⦃ r => r.1 = halves n a i.val ∧ r.2 = c ⦄
  unfold CoreOpsFunctionFnMutTupleUsizeF128.call_mut
  step as ⟨x,hx⟩
  step as ⟨j,hj⟩
  step as ⟨y,hy⟩
  rw [xor_eq,bind_ok,spec_ok]
  exact ⟨by rw [hx,hy,input.2,input.2,hj,size]; rfl,rfl⟩

private theorem lower {xs : List F128} (data : Reads xs (2*n) a) :
    Reads (xs.take n) n a := by
  refine ⟨by simp [data.1]; omega,?_⟩
  intro i hi
  rw [List.getElem_take,data.2]

private theorem higher {xs : List F128} (data : Reads xs (2*n) a) :
    Reads (xs.drop n) n (upper n a) := by
  refine ⟨by simp [data.1]; omega,?_⟩
  intro i hi
  rw [List.getElem_drop,data.2,upper]

private theorem join {xs ys : List UnredAcc}
    (left : Holds xs (2*n) (prodAt n a b))
    (right : Holds ys (2*n) (prodAt n (upper n a) (upper n b))) :
    Holds (xs ++ ys) (4*n) (outside n a b) := by
  refine ⟨by rw [List.length_append,left.1,right.1]; omega,?_⟩
  intro i hi
  rw [List.length_append,left.1,right.1] at hi
  rw [outside]
  split
  · rw [List.getElem_append_left (by rw [left.1]; omega)]
    exact left.2 i _
  · rw [List.getElem_append_right (by rw [left.1]; omega)]
    simpa only [left.1] using right.2 (i-xs.length) (by rw [left.1,right.1]; omega)

private theorem replaceHalf {xs ys : List UnredAcc} (len : xs.length = 4*n)
    (size : ys.length = 2*n) :
    xs.setSlice! 0 ys = ys ++ xs.drop (2*n) ∧
    xs.setSlice! (2*n) ys = xs.take (2*n) ++ ys := by
  simp only [List.setSlice!,len,size,Nat.sub_zero,min_eq_left (by omega : 2*n ≤ 4*n),
    show 4*n-2*n = 2*n by omega,min_self,List.take_zero,List.nil_append,Nat.zero_add,
    show 2*n+2*n = 4*n by omega,List.drop_eq_nil_of_le (by omega : xs.length ≤ 4*n),
    List.take_of_length_le (by omega : ys.length ≤ 2*n),List.append_nil, and_self]

private def recur (h w : Usize) (sub : Kernel) : Kernel := fun a b out => do
  let ua ← UnredAcc.Insts.CoreDefaultDefault.default
  let mid := Std.Array.repeat w ua
  let p ← algebra.halves h a
  let q ← algebra.halves h b
  let (s, back) := mid.to_slice_mut
  let z ← sub p.to_slice q.to_slice s
  let l ← Slice.index (SliceIndexRangeToUsizeSlice F128) a ⟨h⟩
  let r ← Slice.index (SliceIndexRangeToUsizeSlice F128) b ⟨h⟩
  let i ← 2#usize * h
  let (t, lo) ← Slice.index_mut (SliceIndexRangeToUsizeSlice UnredAcc) out ⟨i⟩
  let u ← sub l r t
  let l' ← Slice.index (SliceIndexRangeFromUsizeSlice F128) a ⟨h⟩
  let r' ← Slice.index (SliceIndexRangeFromUsizeSlice F128) b ⟨h⟩
  let (t', hi) ← Slice.index_mut (SliceIndexRangeFromUsizeSlice UnredAcc) (lo u) ⟨i⟩
  let v ← sub l' r' t'
  let (_,result) ← algebra.combine (back z) (hi v)
  ok result

private theorem recursive (h w : Usize) (half : h.val = n) (size : w.val = 2*n)
    (room : 4*n ≤ Usize.max) {sub : Kernel} (ih : Product n sub) :
    Product (2*n) (recur h w sub) := by
  intro a b u v out ha hb init
  rw [show 2*(2*n) = 4*n by omega] at init
  have la := ha.1
  have lb := hb.1
  have len := init.1
  unfold recur
  apply spec_bind empty
  intro ua zero
  apply spec_bind (sums h half ha)
  intro p hp
  apply spec_bind (sums h half hb)
  intro q hq
  simp only [Array.to_slice_mut]
  have cleared : Holds (Std.Array.repeat w ua).to_slice.val (2*n) 0 := by
    simp only [Array.val_to_slice,Array.repeat,Array.from_val,size]
    exact ⟨by simp,fun i hi => by rw [List.getElem_replicate]; exact zero⟩
  apply spec_bind (ih (a := halves n a) (b := halves n b)
    (by simpa only [Array.val_to_slice] using hp)
    (by simpa only [Array.val_to_slice] using hq) cleared)
  intro z hz
  step
  step
  step
  step
  have width : i.val = 2*n := by omega
  have left : Reads l.val n a := by
    rw [l_post,List.slice,List.drop_zero,Nat.sub_zero,half]; exact lower ha
  have right : Reads r.val n b := by
    rw [r_post,List.slice,List.drop_zero,Nat.sub_zero,half]; exact lower hb
  have low : Holds t.val (2*n) 0 := by
    rw [t_post,List.slice,List.drop_zero,Nat.sub_zero,width]
    refine ⟨by simp [len],fun j hj => ?_⟩
    rw [List.getElem_take]
    exact init.2 j _
  apply spec_bind (ih left right low)
  intro p0 hp0
  have placed : (lo p0).val = p0.val ++ out.val.drop (2*n) :=
    (t_post2 p0).trans (replaceHalf len hp0.1).1
  have placedLen : (lo p0).val.length = 4*n := by
    rw [placed,List.length_append,hp0.1,List.length_drop,len]; omega
  step
  step
  step
  have left' : Reads l'.val n (upper n a) := by rw [l'_post,half]; exact higher ha
  have right' : Reads r'.val n (upper n b) := by rw [r'_post,half]; exact higher hb
  have high : Holds t'.val (2*n) 0 := by
    rw [t'_post,width,placed,List.drop_left' hp0.1]
    refine ⟨by simp [len]; omega,fun j hj => ?_⟩
    rw [List.getElem_drop]
    exact init.2 _ _
  apply spec_bind (ih left' right' high)
  intro p1 hp1
  have both : Holds (hi p1).val (4*n) (outside n a b) := by
    rw [t'_post2,width,(replaceHalf placedLen hp1.1).2,placed,List.take_left' hp0.1]
    exact join hp0 hp1
  have crossTerm : Holds ((Std.Array.repeat w ua).from_slice z).val (2*n)
      (prodAt n (halves n a) (halves n b)) := by
    rw [Array.from_slice_val _ _ (hz.1.trans size.symm)]
    exact hz
  apply spec_bind (merged size room crossTerm both)
  rintro ⟨_,res⟩ hr
  exact (spec_ok _).mpr hr

theorem eight : Product 8 algebra.times8_unred := by
  unfold algebra.times8_unred
  simp only [algebra.times8_unred.H,lift,bind_ok]
  exact recursive 4#usize 8#usize rfl rfl (by scalar_tac) four

theorem sixteen : Product 16 algebra.times16_unred := by
  unfold algebra.times16_unred
  simp only [algebra.times16_unred.H,lift,bind_ok]
  exact recursive 8#usize 16#usize rfl rfl (by scalar_tac) eight

theorem thirtyTwo : Product 32 algebra.times32_unred := by
  unfold algebra.times32_unred
  simp only [algebra.times32_unred.H,lift,bind_ok]
  exact recursive 16#usize 32#usize rfl rfl (by scalar_tac) sixteen

theorem sixtyFour : Product 64 algebra.times64_unred := by
  unfold algebra.times64_unred
  simp only [algebra.times64_unred.H,lift,bind_ok]
  exact recursive 32#usize 64#usize rfl rfl (by scalar_tac) thirtyTwo

end Ironwood.Verifier.Rust.Native.Convolution
