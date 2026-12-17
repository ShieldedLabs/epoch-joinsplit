import Rust.Basis

/-! The j-th entry of layer d represents the normalized vanishing
polynomial at the binary point j shifted up by d+1 bits. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Basis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Verifier.Arithmetic Monomials
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def entry (d j : ℕ) := Subspace.value d (evalWord (j <<< (d+1)))

private def Prefix (d n k : ℕ) (v : Words) :=
  v.val.length = n ∧ ∀ j (hj : j < v.val.length), j < k → word v.val[j] = entry d j

private theorem extend (d n b : ℕ) (len : Usize) (size : len.val = 2^b)
    (room : 2^b * 2 ≤ n) (v : Words) (start : Prefix d n (2^b) v)
    (a : U64) (ha : word a = atBit d (d+1+b)) :
    layer_loop0_loop0 v a len 0#usize ⦃ out => Prefix d n (2^(b+1)) out ⦄ := by
  unfold layer_loop0_loop0
  apply loop.spec_decr_nat (fun p => len.val - p.2.val)
    (fun p => p.2.val ≤ len.val ∧ Prefix d n (len.val+p.2.val) p.1)
  · rintro ⟨w,j⟩ ⟨le,sz,data⟩
    dsimp only at le sz data
    simp only [layer_loop0_loop0.body]
    split
    · rename_i lt
      have bound : j.val < len.val := lt
      have low : j.val < w.val.length := by omega
      have high : len.val + j.val < w.val.length := by omega
      have capacity := w.property
      step
      step
      step
      step
      step
      refine ⟨by omega,⟨?_,?_⟩,by omega⟩
      · simp [index_mut_back_post,sz]
      rw [index_mut_back_post,alloc.vec.Vec.set_val_eq,j1_post]
      intro k hk before
      by_cases hit : k = i1.val
      · subst k
        rw [List.getElem_set_self,word,i2_post,UScalar.val_xor,eval_xor,i_post]
        change word w.val[j.val] + word a = _
        rw [data _ low (by omega),ha,i1_post,size]
        exact (Subspace.extend (by omega : j.val < 2^b) d).symm
      · rw [List.getElem_set_ne (Ne.symm hit)]
        exact data k (by simpa using hk) (by omega)
    · have eq : j.val = len.val := by scalar_tac
      rw [spec_ok,pow_succ,Nat.mul_two,← size,← eq]
      exact ⟨sz,by simpa [eq] using data⟩
  · simpa [size] using start

theorem layer_eq (d : ℕ) (basis : Slice U64) (small : basis.val.length < 32)
    (input : Tail d (d+1) basis) :
    layer basis ⦃ out => Represents out (2^basis.val.length) (entry d) ⦄ := by
  unfold layer
  apply spec_bind (powerOfTwo basis.len small)
  intro k size
  apply spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 k rfl)
  rintro table ⟨zeros,_⟩
  unfold layer_loop0
  apply loop.spec_decr_nat (fun p => basis.val.length - p.2.val)
    (fun p => p.2.val ≤ basis.val.length ∧ Prefix d (2^basis.val.length) (2^p.2.val) p.1)
  · rintro ⟨v,b⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [layer_loop0.body]
    split
    · rename_i lt
      have idx : b.val < basis.val.length := lt
      step as ⟨a,ha⟩
      apply spec_bind (powerOfTwo b (by omega))
      intro len sz
      have room : 2^b.val * 2 ≤ 2^basis.val.length := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) idx
      apply spec_bind (extend d _ _ len sz room v inv a (by rw [ha]; exact input _ idx))
      intro after data
      step as ⟨j,inc⟩
      exact ⟨by omega,inc.symm ▸ data,by omega⟩
    · have endAt : b.val = basis.val.length := by scalar_tac
      rw [endAt] at inv
      exact (spec_ok _).mpr ⟨inv.1,fun i hi => inv.2 i hi (hi.trans_eq inv.1)⟩
  · refine ⟨by simp,?_,?_⟩
    · rw [zeros,List.length_replicate,size]; rfl
    intro i hi lt
    have h : i = 0 := by simpa using lt
    subst i
    simp only [zeros,List.getElem_replicate,entry,Nat.zero_shiftLeft]
    rw [Subspace.zero (Nat.two_pow_pos _)]
    exact gf64FromU64_zero

end Ironwood.Verifier.Rust.Native.Basis
