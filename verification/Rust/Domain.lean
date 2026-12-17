import Rust.Layer
import Rust.First

/-! The translated constructor builds all layers in increasing order.
Only the unused tail of the basis is live across two iterations. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Basis
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Verifier.Arithmetic Monomials
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

private def Active (d n : ℕ) (v : Words) :=
  v.val.length = n ∧ ∀ j (hj : j < v.val.length), d ≤ j → word v.val[j] = atBit d j

private theorem seed (bits : Usize) (small : bits.val < 32) :
    Domain.new_loop0 bits (alloc.vec.Vec.with_capacity U64 bits)
      ⦃ v => Active 0 bits.val v ⦄ := by
  unfold Domain.new_loop0
  apply loop.spec_decr_nat (fun v => bits.val - v.val.length)
    (fun v => v.val.length ≤ bits.val ∧ Active 0 v.val.length v)
  · rintro v ⟨le,_,data⟩
    simp only [Domain.new_loop0.body]
    split
    · rename_i lt
      have bound : v.val.length < bits.val := lt
      have size : v.len.val = v.val.length := rfl
      step
      step
      refine ⟨by simp [basis1_post]; omega,⟨rfl,?_⟩,by simp [basis1_post]; omega⟩
      rw [basis1_post]
      intro j hj _
      by_cases old : j < v.val.length
      · rw [List.getElem_append_left old,data j old (Nat.zero_le _)]
      rw [List.length_append,List.length_singleton] at hj
      have eq : j = v.val.length := by omega
      subst j
      simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      have fit : 2^v.len.val < 2^64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : v.len.val < 64)
      rw [word,i2_post,Nat.shiftLeft_eq,one_mul,show U64.size = 2^64 by scalar_tac,Nat.mod_eq_of_lt fit,atBit,Subspace.initial,size]
    · have eq : v.val.length = bits.val := by scalar_tac
      exact (spec_ok _).mpr ⟨eq,data⟩
  · simp [Active,alloc.vec.Vec.with_capacity]

private theorem high {d n : ℕ} {v : Words} (active : Active d n v)
    (tail : Slice U64) (drop : tail.val = v.val.drop (d+1)) :
    Tail d (d+1) tail := by
  unfold Tail
  rw [drop]
  intro i hi
  rw [List.getElem_drop]
  exact active.2 _ _ (by omega)

private theorem restore {d n : ℕ} (le : d ≤ n) {v next : Words} {tail : Slice U64}
    (size : v.val.length = n) (len : tail.val.length = n-d) (data : Tail d d tail)
    (eq : next.val = v.val.setSlice! d tail.val) :
    Active d n next := by
  have back : next.val = v.val.take d ++ tail.val := by
    rw [eq,List.setSlice!]
    simp [size,← len,show d + tail.val.length = n by omega]
  refine ⟨by rw [back,List.length_append,List.length_take,size,len]; omega,?_⟩
  rw [back]
  intro j hj bound
  have left : (v.val.take d).length = d := by simp [size,le]
  rw [List.getElem_append_right (by omega),data,show d + (j-(v.val.take d).length) = j by omega]

private theorem unit {x : U64} {j : ℕ} (small : j < 64)
    (eq : word x = atBit j j) : x = 1#u64 := by
  have one : gf64FromU64 (UInt64.ofBitVec x.bv) = gf64FromU64 1 :=
    (eq.trans (Subspace.unit small)).trans gf64FromU64_one.symm
  exact UScalar.eq_of_val_eq (congrArg UInt64.toNat (gf64FromU64_injective one))

private def Built (d n : ℕ) (tw : alloc.vec.Vec Words) :=
  tw.val.length = d ∧ ∀ i (hi : i < tw.val.length),
    Represents tw.val[i] (2^(n-(i+1))) (entry i)

private theorem append {d n : ℕ} {tw out : alloc.vec.Vec Words} {v : Words}
    (prev : Built d n tw) (rep : Represents v (2^(n-(d+1))) (entry d))
    (eq : out.val = tw.val ++ [v]) : Built (d+1) n out := by
  refine ⟨by simp [eq,prev.1],?_⟩
  rw [eq]
  intro i hi
  by_cases earlier : i < tw.val.length
  · rw [List.getElem_append_left earlier]; exact prev.2 _ earlier
  rw [List.length_append,List.length_singleton] at hi
  have atEnd : i = tw.val.length := by omega
  subst i
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  rw [prev.1]
  exact rep

private theorem layers {n : ℕ} (small : n < 32) (depth : Usize) (fits : depth.val ≤ n)
    (v : Words) (seeded : Active 0 n v) :
    Domain.new_loop1 depth v (alloc.vec.Vec.with_capacity Words depth) 0#usize
      ⦃ tw => Built depth.val n tw ⦄ := by
  unfold Domain.new_loop1
  apply loop.spec_decr_nat (fun p => depth.val - p.2.2.val)
    (fun p => p.2.2.val ≤ depth.val ∧ Built p.2.2.val n p.2.1 ∧
      (p.2.2.val < depth.val → Active p.2.2.val n p.1))
  · rintro ⟨basis,tw,i⟩ ⟨le,prev,live⟩
    dsimp only at le prev live
    simp only [Domain.new_loop1.body]
    split
    · rename_i lt
      have idx : i.val < depth.val := lt
      have active := live idx
      have size := active.1
      have count := prev.1
      step as ⟨x,hx⟩
      have one : x = 1#u64 := unit (by omega : i.val < 64) (by rw [hx]; exact active.2 _ _ le_rfl)
      step
      step as ⟨j,inc⟩
      apply spec_bind (alloc.vec.Vec.index_mut_RangeFrom_spec basis ⟨j⟩ (by
        change j.val ≤ basis.val.length
        omega))
      rintro ⟨tail,back⟩ ⟨drop,len,put⟩
      have decomp : tail.val = basis.val.drop (i.val+1) := by simpa only [inc] using drop
      have length : tail.val.length = n-(i.val+1) := by rw [decomp,List.length_drop,size]
      have vals := high active tail decomp
      apply spec_bind (layer_eq i.val tail (by omega) vals)
      intro rowValues rep
      rw [length] at rep
      step as ⟨out,added⟩
      have built := append prev rep added
      split
      · rename_i more
        have next : j.val < depth.val := more
        apply spec_bind (advance_eq (by omega) tail (by omega) vals)
        rintro t ⟨tlen,update⟩
        simp only [spec_ok]
        refine ⟨by omega,inc.symm ▸ built,fun _ => ?_,by omega⟩
        rw [inc]
        exact restore (by omega) size (tlen.trans length) update (by simpa [inc] using put t)
      · rename_i last
        simp only [bind_ok,spec_ok]
        exact ⟨by omega,inc.symm ▸ built,fun h => (last h).elim,by omega⟩
    · have eq : i.val = depth.val := by scalar_tac
      simpa [eq] using prev
  · simp [Built,alloc.vec.Vec.with_capacity,seeded]

theorem domain {n k : Usize} {m bits : ℕ} (size : n.val = 2^bits)
    (dim : k.val = 2^m) (lo : 6 ≤ m) (fits : m ≤ bits) (small : bits < 32) :
    Domain.new n k ⦃ d => Table m bits d ⦄ := by
  have kn : k.val ≤ n.val := by rw [dim,size]; exact Nat.pow_le_pow_right (by decide) fits
  have kp : 64 ≤ k.val := by rw [dim]; exact Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have kpow : k.val.isPowerOfTwo := ⟨m,dim⟩
  have npow : n.val.isPowerOfTwo := ⟨bits,size⟩
  unfold Domain.new
  step
  step
  step
  step
  step
  step
  step with First.floor_log size
  step with First.floor_log dim
  apply spec_bind (seed _ (by omega))
  intro basis h
  rw [bits_post] at h
  apply spec_bind (layers small depth (by omega) basis h)
  rintro tw ⟨length,values⟩
  simp only [spec_ok]
  exact ⟨length.trans m_post,fun j hj => (values j hj).1,fun j hj => (values j hj).2⟩

end Ironwood.Verifier.Rust.Native.Basis
