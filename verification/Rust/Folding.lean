module
public import Rust.Simd
public import Ironwood.Verifier.Leaf
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.sumcheck epoch_joinsplit.sumcheck.kernel
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated
set_option maxHeartbeats 1500000

/-- For r = a + bY, the diagonal holds a and a + Xb. Both off-diagonal
coefficients equal b. The table is the exact one used by reduce_pair. -/
def Prepared (pre : PrecompR) (r : F128) : Prop :=
  ∃ a b d : Lane, pre = ⟨d ++ a, b ++ b, DIRECT_SPILL_TBL.bv⟩ ∧
    pair (evalWord a.toNat) (evalWord b.toNat) = r ∧
    evalWord d.toNat = evalWord a.toNat + evalWord b.toNat * monbijouX64

theorem prepare (r : F128) : PrecompR.new r ⦃ p => Prepared p r ⦄ := by
  simp only [PrecompR.new,F128.lo,F128.hi,vcreate_u64,vcombine_u64,
    vreinterpretq_p64_u64,vdupq_n_u64,vreinterpretq_u8_p128]
  step with mul_x_eq
  step*
  refine ⟨_,_,_,rfl,halves_pair r,?_⟩
  change word r0_xr1 = _
  rw [word,r0_xr1_post,UScalar.val_xor,eval_xor]
  exact congrArg (evalWord (LaneCodec.halves r 0).val + ·) r_lo_post

theorem pre_mul {p : PrecompR} {r : F128} (ready : Prepared p r) (x : F128) :
    p.mul x ⦃ out => out = r*x ⦄ := by
  obtain ⟨a,b,d,rfl,rfl,diag⟩ := ready
  simp [PrecompR.mul,F128.to_neon,F128.from_neon,vextq_p64,Neon.ext,vgetq_lane_p64,
    vmull_p64,vmull_high_p64,vreinterpretq_p64_p128,vaddq_p64,lo_pair,hi_pair]
  step with reduce_pair
  rw [pxt2_post]
  let c := low (LaneCodec.bits x)
  let e := high (LaneCodec.bits x)
  change pair (evalWord (prod c a ^^^ prod e b).toNat)
    (evalWord (prod e d ^^^ prod c b).toNat) = _
  simp only [BitVec.toNat_xor,eval_xor,prod_nat,eval_product,diag]
  conv_rhs => rw [← repr x,← pair_mul]
  dsimp [c,e]
  congr 1 <;> ring

theorem pre_fold {p : PrecompR} {r : F128} (ready : Prepared p r) (a b : F128) :
    p.fold a b ⦃ out => out = a + r*(a+b) ⦄ := by
  simp only [PrecompR.fold,xor_eq]
  step with pre_mul ready
  simp_all

theorem pair_fold {p : PrecompR} {r : F128} (ready : Prepared p r) (a b : F128) :
    fold_pair a b p ⦃ out => out = a + r*(a+b) ⦄ := pre_fold ready a b

open Ironwood.Verifier.Leaf

/-- The written prefix is correct and the remainder is unchanged. For the
in-place loop this also protects the inputs at 2*i and 2*i+1. -/
private def Written (xs dst : List F128) (r : F128) (buf : Slice F128) (i : ℕ) :=
  i ≤ xs.length / 2 ∧ buf.val.length = dst.length ∧
  (∀ j, j < i → buf.val[j]? = (pairs xs r)[j]?) ∧
  ∀ k, i ≤ k → buf.val[k]? = dst[k]?

private theorem write_next {xs dst : List F128} {r : F128} {buf : Slice F128}
    {i : Usize} (inv : Written xs dst r buf i.val)
    (lt : i.val < xs.length / 2) (fit : i.val < buf.val.length)
    (x y : F128) (hx : some x = xs[2*i.val]?) (hy : some y = xs[2*i.val+1]?) :
    Written xs dst r (buf.set i (x + r*(x+y))) (i.val+1) := by
  obtain ⟨_,sz,done,live⟩ := inv
  rw [List.getElem?_eq_getElem (by omega)] at hx hy
  unfold Written
  rw [Slice.set_val_eq,List.length_set]
  refine ⟨by omega,sz,?_,?_⟩
  · intro j hj
    by_cases e : j = i.val
    · subst j
      rw [List.getElem?_set_self fit,List.getElem?_eq_getElem (by rw [length_pairs]; omega),
        get_pairs _ _ _ _ (by omega),Option.some.inj hx,Option.some.inj hy]
    · rw [List.getElem?_set_ne (by omega)]
      exact done j (by omega)
  · intro k hk
    rw [List.getElem?_set_ne (by omega)]
    exact live k (by omega)

theorem chunk {p : PrecompR} {r : F128} (ready : Prepared p r)
    (src dst : Slice F128) (shape : src.val.length = 2 * dst.val.length) :
    fold_into_chunk src dst p ⦃ out => out.val = pairs src.val r ⦄ := by
  unfold fold_into_chunk fold_into_chunk_loop
  apply loop.spec_decr_nat (fun q => dst.val.length - q.2.val)
    (fun q => Written src.val dst.val r q.1 q.2.val)
  · rintro ⟨buf,i⟩ inv
    change Written src.val dst.val r buf i.val at inv
    have sz := inv.2.1
    simp only [fold_into_chunk_loop.body]
    split
    · rename_i lt
      have fit : i.val < buf.val.length := lt
      step*
      step with pair_fold ready f f1
      step*
      refine ⟨?_,by omega⟩
      rw [i4_post,s_post,f2_post]
      apply write_next inv (by omega) fit
      · rw [← i2_post,List.getElem?_eq_getElem (by omega),f_post]
      · rw [← i2_post,← i3_post,List.getElem?_eq_getElem (by omega),f1_post]
    · rename_i ge
      simp only [spec_ok]
      have h : buf.val.length ≤ i.val := le_of_not_gt ge
      apply List.ext_getElem
      · rw [length_pairs]; omega
      · intro j hj hj'
        have eq := inv.2.2.1 j (by omega)
        rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] at eq
        exact Option.some.inj eq
  · simp [Written]

/-- Odd tiles have one unpaired value. It remains in the untouched suffix. -/
theorem tile {p : PrecompR} {r : F128} (ready : Prepared p r) (src : Slice F128) :
    fold_tile src p ⦃ out => out.val.take (src.val.length / 2) = pairs src.val r ∧
      out.val.drop (src.val.length / 2) = src.val.drop (src.val.length / 2) ⦄ := by
  unfold fold_tile fold_tile_loop
  apply loop.spec_decr_nat (fun q => src.val.length / 2 - q.2.val)
    (fun q => Written src.val src.val r q.1 q.2.val)
  · rintro ⟨buf,i⟩ inv
    change Written src.val src.val r buf i.val at inv
    have sz := inv.2.1
    simp only [fold_tile_loop.body]
    step
    split
    · rename_i lt
      have h : i.val < src.val.length / 2 := by scalar_tac
      step*
      step with pair_fold ready f f1
      step*
      refine ⟨?_,by omega⟩
      rw [i5_post,s_post,f2_post]
      apply write_next inv h (by omega)
      · rw [← i3_post,← inv.2.2.2 _ (by omega),List.getElem?_eq_getElem (by omega),f_post]
      · rw [← i3_post,← i4_post,← inv.2.2.2 _ (by omega),List.getElem?_eq_getElem (by omega),f1_post]
    · rename_i ge
      simp only [spec_ok]
      have bound := inv.1
      have stop : i.val = src.val.length / 2 := by scalar_tac
      constructor
      · apply List.ext_getElem?
        intro j
        rw [List.getElem?_take]
        split
        · exact inv.2.2.1 j (by omega)
        · rw [List.getElem?_eq_none (by rw [length_pairs]; omega)]
      · apply List.ext_getElem?
        intro j
        rw [List.getElem?_drop,List.getElem?_drop]
        exact inv.2.2.2 _ (by omega)
  · simp [Written]

open DriftLab.Binary

/-- The serial branch of fold_layer_into, with lengths expressed in the
same binary indexing convention as the commitment. -/
theorem layer_into {n : ℕ} (xs : Cube (n+1) F128) (r : F128) (src dst : Slice F128)
    (data : src.val = Leaf.lanes xs) (size : dst.val.length = 2^n) :
    (do let pre ← PrecompR.new r; fold_into_chunk src dst pre)
      ⦃ out => out.val = Leaf.lanes (fold r xs) ⦄ := by
  apply spec_bind (prepare r)
  intro p ready
  have shape : src.val.length = 2 * dst.val.length := by
    rw [data,length_lanes,size,pow_succ,Nat.mul_comm]
  apply spec_mono (chunk ready src dst shape)
  intro out eq
  rw [eq,data,pairs_lanes]

/-- The serial branch of fold_layer_prefix. Truncating at 2^n gives
exactly the same folded cube as writing to a separate destination. -/
theorem layer_prefix {n : ℕ} (xs : Cube (n+1) F128) (r : F128) (src : Slice F128)
    (data : src.val = Leaf.lanes xs) :
    (do let pre ← PrecompR.new r; fold_tile src pre)
      ⦃ out => out.val.take (2^n) = Leaf.lanes (fold r xs) ⦄ := by
  apply spec_bind (prepare r)
  intro p ready
  apply spec_mono (tile ready src)
  intro out eq
  have size : src.val.length / 2 = 2^n := by rw [data,length_lanes,pow_succ]; omega
  rw [← size,eq.1,data,pairs_lanes]

end Ironwood.Verifier.Rust.Native
