import Rust.Scalar

/-! The normalized coordinates arrive least significant first. After d
coordinates, the first 2^d slots contain the square-free monomials and
the rest are zero. This also justifies skipping an entire zero half. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Monomials
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.eq epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Verifier.Arithmetic
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def coeff (x : ℕ → GF64) : ℕ → ℕ → GF64
  | 0, i => if i = 0 then 1 else 0
  | d+1, i => if i < 2^d then coeff x d i else coeff x d (i-2^d) * x d

theorem outside (x : ℕ → GF64) (d i : ℕ) (h : 2^d ≤ i) : coeff x d i = 0 := by
  induction d generalizing i with
  | zero => simp [coeff,show i ≠ 0 by omega]
  | succ d ih =>
    rw [pow_succ] at h
    rw [coeff,ite_eq_right (by omega),ih _ (by omega),zero_mul]

abbrev Words := alloc.vec.Vec U64

def Represents (v : Words) (n : ℕ) (a : ℕ → GF64) :=
  v.val.length = n ∧ ∀ j (hj : j < v.val.length), word v.val[j] = a j

private theorem init (k : Usize) :
    monomial_weights_gf64_loop0 k (alloc.vec.Vec.with_capacity U64 k) 0#usize
      ⦃ v => v.val = List.replicate k.val 0#u64 ⦄ := by
  unfold monomial_weights_gf64_loop0
  apply loop.spec_decr_nat (fun p => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ p.1.val = List.replicate p.2.val 0#u64)
  · rintro ⟨w,i⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [monomial_weights_gf64_loop0.body]
    split
    · rename_i hi
      have len : w.val.length = i.val := by simp [data]
      step
      step
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [weights1_post,data,idx1_post,List.replicate_succ']
    · have eq : i.val = k.val := by scalar_tac
      simpa [eq] using data
  · simp [alloc.vec.Vec.with_capacity]

private def partialAt (x : ℕ → GF64) (d i j : ℕ) :=
  if j < 2^d + i then coeff x (d+1) j else coeff x d j

private theorem upper (x : ℕ → GF64) (d n : ℕ) (half : Usize)
    (size : half.val = 2^d) (room : 2^d * 2 ≤ n)
    (v : Words) (start : Represents v n (coeff x d)) (a : U64) (ha : word a = x d) :
    monomial_weights_gf64_loop1_loop0 v a half 0#usize
      ⦃ out => Represents out n (coeff x (d+1)) ⦄ := by
  unfold monomial_weights_gf64_loop1_loop0
  apply loop.spec_decr_nat (fun p => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val ∧ Represents p.1 n (partialAt x d p.2.val))
  · rintro ⟨buf,i⟩ ⟨le,len,data⟩
    dsimp only at le len data
    simp only [monomial_weights_gf64_loop1_loop0.body]
    split
    · rename_i lt
      have bound : i.val < half.val := lt
      have low : i.val < buf.val.length := by omega
      have high : half.val + i.val < buf.val.length := by omega
      have capacity := buf.property
      step
      step with mul_eq
      step
      step
      step
      refine ⟨by omega,⟨?_,?_⟩,by omega⟩
      · simp [index_mut_back_post,len]
      rw [index_mut_back_post,alloc.vec.Vec.set_val_eq,i3_post]
      intro j hj
      have valid : j < buf.val.length := by simpa using hj
      by_cases hit : j = i2.val
      · subst j
        rw [List.getElem_set_self,w_post,i1_post,data i.val low,ha]
        simp only [partialAt,coeff,i2_post,size]
        simp [show i.val < 2^d by omega,show ¬2^d + i.val < 2^d by omega]
      · rw [List.getElem_set_ne (Ne.symm hit),data _ valid]
        unfold partialAt
        split <;> split <;> first | rfl | omega
    · have eq : i.val = half.val := by scalar_tac
      simp only [spec_ok]
      refine ⟨len,fun j hj => ?_⟩
      rw [data j hj,partialAt,eq,size]
      split
      · rfl
      · rw [outside _ d j (by omega),outside _ (d+1) j (by rw [pow_succ]; omega)]
  · refine ⟨by simp,start.1,fun j hj => ?_⟩
    rw [start.2 j hj,partialAt]
    simp only [show (0#usize).val = 0 from rfl,Nat.add_zero]
    split
    · rename_i lt
      rw [coeff,ite_eq_left lt]
    · rfl

private theorem zero_coord (x : ℕ → GF64) (d : ℕ) (zero : x d = 0) :
    coeff x (d+1) = coeff x d := by
  funext i
  rw [coeff]
  split
  · rfl
  · rename_i h
    rw [zero,mul_zero,outside x d i (le_of_not_gt h)]

private theorem shift (i : Usize) (small : i.val < 32) :
    1#usize <<< i ⦃ out => out.val = 2^i.val ⦄ := by
  have bits : i.val < UScalarTy.Usize.numBits := by
    change i.val < System.Platform.numBits
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  have fit : 2^i.val < Usize.size := by
    rw [Usize.size_scalarTac_eq.2]
    apply Nat.pow_lt_pow_right (by decide)
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  step as ⟨w,h⟩
  rw [h,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt fit]

variable (coords : Slice U64) (x : ℕ → GF64) (small : coords.val.length < 32)
    (data : ∀ j (hj : j < coords.val.length), word coords.val[j] = x j)

include small data in
private theorem build (v : Words) (start : Represents v (2^coords.val.length) (coeff x 0)) :
    monomial_weights_gf64_loop1 coords v 0#usize
      ⦃ out => Represents out (2^coords.val.length) (coeff x coords.val.length) ⦄ := by
  unfold monomial_weights_gf64_loop1
  apply loop.spec_decr_nat (fun p => coords.val.length - p.2.val)
    (fun p => p.2.val ≤ coords.val.length ∧ Represents p.1 (2^coords.val.length) (coeff x p.2.val))
  · rintro ⟨w,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [monomial_weights_gf64_loop1.body]
    split
    · rename_i lt
      have idx : i.val < coords.val.length := lt
      have room : 2^i.val * 2 ≤ 2^coords.val.length := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) idx
      step as ⟨a,ha⟩
      have scalar : word a = x i.val := ha ▸ data _ idx
      apply spec_bind (shift i (by omega))
      intro half size
      split
      · apply spec_bind (upper x _ _ half size room w inv a scalar)
        intro result h
        step as ⟨j,inc⟩
        exact ⟨by omega,inc.symm ▸ h,by omega⟩
      · rename_i eq
        have zero : a = 0#u64 := by simpa only [bne_iff_ne,not_not] using eq
        have h : x i.val = 0 := by rw [← scalar,zero]; exact gf64FromU64_zero
        step as ⟨j,inc⟩
        refine ⟨by omega,?_,by omega⟩
        rw [inc,zero_coord x _ h]
        exact inv
    · have eq : i.val = coords.val.length := by scalar_tac
      simpa [eq] using inv
  · simpa using start

include small data in
theorem weights :
    monomial_weights_gf64 coords
      ⦃ out => Represents out (2^coords.val.length) (coeff x coords.val.length) ⦄ := by
  unfold monomial_weights_gf64
  apply spec_bind (shift coords.len small)
  intro k size
  apply spec_bind (init k)
  intro w zeros
  have len : w.val.length = 2^coords.val.length := by
    rw [zeros,List.length_replicate,size]
    rfl
  have pos : 0 < w.val.length := len.symm ▸ Nat.two_pow_pos _
  step
  apply build coords x small data
  rw [Represents,index_mut_back_post,alloc.vec.Vec.set_val_eq]
  refine ⟨by simpa using len,fun j hj => ?_⟩
  rw [coeff]
  by_cases h : j = 0
  · subst j
    simp only [show (0#usize).val = 0 from rfl,List.getElem_set_self]
    change evalWord 1 = 1
    simp [evalWord]
  · rw [List.getElem_set_ne (by simpa using Ne.symm h),ite_eq_right h]
    simp only [zeros,List.getElem_replicate]
    exact gf64FromU64_zero

end Ironwood.Verifier.Rust.Native.Monomials
