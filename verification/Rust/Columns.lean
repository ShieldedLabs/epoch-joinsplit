import Rust.Scatter

/-! Weighted columns for arbitrary indexed pairs. This specializes to
both the trace-dual profile and the frame invocation weights. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Columns
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.evaluate
open Ironwood.Inner Ironwood.Commitment Drift
open Convolution (get Coeff)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300

private theorem combine (word : F128) (z : U128)
    (hz : z.bv = (UScalar.cast .U128 (⟨highLimb word⟩ : U64)).bv <<< 64) :
    (UScalar.cast .U128 (⟨lowLimb word⟩ : U64) ||| z).val = (LaneCodec.bits word).toNat := by
  change ((lowLimb word).zeroExtend 128 ||| z.bv).toNat = _
  rw [hz,← packed word]
  exact congrArg BitVec.toNat (join_limbs _ _)

def term (a w : F128) := contribution (LaneCodec.bits a).toNat w

private theorem skip {a w : F128} (zero : a = 0 ∨ w = 0) : term a w = 0 := by
  funext j
  rcases zero with rfl|rfl <;> simp [term,contribution,Recovery.word_zero]

private theorem ne (a : F128) :
    core.cmp.PartialEq.ne.trait_default F128.Insts.CoreCmpPartialEqF128 a 0 =
      ok (decide (a ≠ 0)) := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,compare_eq]

variable {T : Type} (f : core.ops.function.Fn T Usize (F128 × F128))
  (n : Usize) (pair : T) (a w : ℕ → F128)

abbrev Pairs := ∀ i : Usize, i.val < n.val →
  f.call pair i ⦃ p => p = (a i.val,w i.val) ⦄

theorem collect (input : Pairs f n pair a w) {init : Buckets} (empty : Stores init 0) :
    columns_loop0 f 0 n pair init 0#usize
      ⦃ s => Stores s (∑ i ∈ range n.val, term (a i) (w i)) ⦄ := by
  unfold columns_loop0
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ Stores s.1 (∑ i ∈ range s.2.val, term (a i) (w i)))
  · rintro ⟨b,i⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [columns_loop0.body]
    split
    · apply spec_bind (input i (by scalar_tac))
      rintro ⟨u,t⟩ h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h.symm
      apply spec_bind (show core.cmp.PartialEq.ne.trait_default F128.Insts.CoreCmpPartialEqF128
        (a i.val) 0 ⦃ x => x = decide (a i.val ≠ 0) ⦄ by rw [ne,spec_ok])
      rintro _ rfl
      simp only [ne,bind_ok,decide_eq_true_eq,ne_eq]
      by_cases wa : a i.val = 0
      · rw [ite_eq_right (not_not.mpr wa)]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hj,sum_range_succ,skip (.inl wa),add_zero]; exact data
      rw [ite_eq_left wa]
      by_cases ww : w i.val = 0
      · rw [ite_eq_right (not_not.mpr ww)]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hj,sum_range_succ,skip (.inr ww),add_zero]; exact data
      rw [ite_eq_left ww]
      simp only [lo_eq,hi_eq,lift,bind_ok]
      step as ⟨z,hz,hbv⟩
      apply spec_bind (scatter data (w i.val) _)
      intro t ht
      step as ⟨j,hj⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [combine _ z hbv] at ht
      rw [hj,sum_range_succ]; exact ht
    · rw [spec_ok]
      rwa [show i.val = n.val by scalar_tac] at data
  · simpa using And.intro (show (0#usize).val ≤ n.val by scalar_tac) empty

theorem subset (input : Pairs f n pair a w) :
    columns f n pair ⦃ out => out.val = List.ofFn (Profiles.subsetSums gf128TraceBasis
      (fun i : Fin n.val => a i.val) (fun i => w i.val)) ⦄ := by
  simp only [columns,F128.ZERO,bind_ok]
  apply spec_bind (collect f n pair a w input (by
    intro c hc _ k _
    simp only [column,Array.repeat_val,List.getElem_replicate,Pi.zero_apply]
    refine sum_eq_zero fun j hj => ?_
    rw [get (by rw [List.length_replicate]; exact mem_range.mp hj),List.getElem_replicate]
    simp))
  intro t stored
  apply spec_mono (emit stored _)
  intro out data
  apply List.ext_getElem
  · simp
  intro k hk _
  rw [data.2,List.getElem_ofFn,Profiles.subsetSums,← Fin.sum_univ_eq_sum_range]
  refine Eq.trans (Finset.sum_apply _ _ _) ?_
  refine sum_congr rfl fun i _ => ?_
  rw [ByteTable.coord]
  simp [term,contribution,BitVec.testBit_toNat,Drift.Binary.bit,mul_ite]

end Ironwood.Verifier.Rust.Native.Columns
