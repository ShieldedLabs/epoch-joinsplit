import Rust.Arithmetic
import Rust.Statement
import Ironwood.Inner.Word

/-! The public circuit reads 13 pairs of limbs, including the fixed
leading limb. Pairing does not change the numbering of the bits. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Statement
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.r1cs.witness epoch_joinsplit.field.gf128
open Ironwood.Inner Drift Ironwood.Commitment
open Ironwood.R1CS.Circuit.JoinSplit
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem expand (x : BitVec 64) :
    Verifier.Arithmetic.evalWord x.toNat =
      ∑ j : Fin 64, if x.getLsbD j.val then monbijouX64 ^ j.val else 0 := by
  have poly : polyOfNat x.toNat = ∑ j : Fin 64,
      if x.getLsbD j.val then Polynomial.X ^ j.val else 0 := by
    ext i
    rw [coeff_polyOfNat,Polynomial.finsetSum_coeff]
    simp only [apply_ite (fun p : Polynomial (ZMod 2) => p.coeff i),
      Polynomial.coeff_X_pow,Polynomial.coeff_zero]
    by_cases hi : i < 64
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin 64)]
      · simp [BitVec.testBit_toNat]
      · intro j _ ne
        have diff : i ≠ j.val := fun eq => ne (Fin.ext eq.symm)
        simp [diff]
      · simp
    · have zero := Nat.testBit_lt_two_pow (x.isLt.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)))
      simp [zero,show ∀ j : Fin 64, i ≠ j.val by intro j; omega]
  rw [Verifier.Arithmetic.evalWord,poly,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [monbijouX64]

theorem pack_pair (lo hi : BitVec 64) :
    LaneCodec.bits.symm (hi ++ lo) =
      ∑ j : Fin 128, gf128TraceBasis.basis j * Drift.Binary.bit ((hi ++ lo).getLsbD j.val) := by
  rw [Verifier.Arithmetic.pack]
  change pair _ _ = ∑ j : Fin (64+64), _
  rw [pair,expand,expand,map_sum,map_sum,Finset.sum_mul,Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [basis_low,gf64FromU64_shiftLeft_one]
    erw [BitVec.getLsbD_append (x := hi) (y := lo)]
    simp [i.isLt,Drift.Binary.bit,pair,apply_ite gf64Hom]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [basis_high,gf64FromU64_shiftLeft_one]
    erw [BitVec.getLsbD_append (x := hi) (y := lo)]
    simp [Drift.Binary.bit,pair,apply_ite gf64Hom,ite_mul]

def publicPair {C : R1CS.ChipCircuit} (d : Boundary.Dimensions C)
    (x : Security.Public) (i : Fin 13) : GF128 :=
  Frobenius.pack gf128TraceBasis ((Boundary.binary d x).publicBits ()) ⟨i.val,by
    have : (13 : ℕ) ≤ Composition.N := by decide
    omega⟩

variable {C : R1CS.ChipCircuit} (d : Boundary.Dimensions C) {b : Input} {w : Words}

private theorem make_pair (i : Fin 13)
    {l h : U64} (low : l.bv = Public.pack (bytes b) ⟨2*i.val,by omega⟩)
    (high : h.bv = Public.pack (bytes b) ⟨2*i.val+1,by omega⟩) :
    F128.new l h = Result.ok (publicPair d (bytes b) i) := by
  rw [Native.new_eq,pack_pair,publicPair,Frobenius.pack]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have ix : i.val < Composition.N := i.isLt.trans_le (by decide)
  let idx := finProdFinEquiv ((⟨i.val,ix⟩ : Fin Composition.N),j)
  change (h.bv ++ l.bv).getLsbD j.val = (Public.pack (bytes b)).bit (idx.val/64) (idx.val%64)
  erw [BitVec.getLsbD_append (x := h.bv) (y := l.bv)]
  rw [low,high,R1CS.Witness.bit]
  have val : idx.val = 128*i.val+j.val := word_index _ _
  rw [dite_eq_left (show idx.val/64 < 26 by omega)]
  split
  · rw [show idx.val%64 = j.val by omega]
    congr 2
    exact Fin.ext (by simp; omega)
  · rw [show idx.val%64 = j.val-64 by omega]
    congr 2
    exact Fin.ext (by simp; omega)

theorem pack_public (words : Correct b w 25) :
    pack_witness_f128 w.to_slice ⦃ v => v.val = List.ofFn (publicPair d (bytes b)) ⦄ := by
  let target := List.ofFn (publicPair d (bytes b))
  have len : target.length = 13 := List.length_ofFn
  have size : w.to_slice.len = 26#usize := UScalar.eq_of_val_eq (by simp)
  unfold pack_witness_f128
  rw [size]
  step
  step
  step
  unfold pack_witness_f128_loop
  apply loop.spec_decr_nat (fun p => 13 - p.2.val)
    (fun p => p.2.val ≤ 13 ∧ p.1.val = target.take p.2.val)
  · rintro ⟨xs,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [pack_witness_f128_loop.body]
    split
    · rename_i lt
      have inRange : i.val < 13 := by scalar_tac
      have room : xs.val.length < Usize.max := by rw [inv,List.length_take,len]; scalar_tac
      step as ⟨j,hj⟩
      step as ⟨lo,hlo⟩
      step as ⟨k,hk⟩
      step as ⟨hi,hhi⟩
      have low : lo.bv = Public.pack (bytes b) ⟨2*i.val,by omega⟩ := by
        simp only [hlo,Array.val_to_slice]
        convert words ⟨j.val,by scalar_tac⟩ (by scalar_tac) using 2
        exact Fin.ext (by simp; scalar_tac)
      have high : hi.bv = Public.pack (bytes b) ⟨2*i.val+1,by omega⟩ := by
        simp only [hhi,Array.val_to_slice]
        convert words ⟨k.val,by scalar_tac⟩ (by scalar_tac) using 2
        exact Fin.ext (by simp; scalar_tac)
      rw [make_pair d (b := b) ⟨i.val,inRange⟩ low high,bind_ok]
      step as ⟨ys,hy⟩
      step as ⟨z,hz⟩
      refine ⟨by omega,?_,by omega⟩
      rw [hy,inv,hz,List.take_succ_eq_append_getElem (by omega)]
      simp only [target,List.getElem_ofFn]
    · rename_i ge
      have stop : i.val = 13 := by scalar_tac
      simpa only [spec_ok,stop,List.take_of_length_le len.le] using inv
  · simp [alloc.vec.Vec.with_capacity]

theorem packed_statement (b : Input) (w : Words) (run : recovery.public_words b = ok w) :
    pack_witness_f128 w.to_slice ⦃ v => v.val = List.ofFn (publicPair d (bytes b)) ⦄ := by
  have h := refines b
  rw [run,spec_ok] at h
  exact pack_public d h

end Ironwood.Verifier.Rust.Statement
