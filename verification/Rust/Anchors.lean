import Rust.Replay
import Rust.Observe
import Boundary.Compression.Entry

/-! Consecutive coordinates in the raw draw become points in wire order.
Moving the point buffers into evaluations preserves that order. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Anchors
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.transcript
open epoch_joinsplit.outer.exchange epoch_joinsplit.outer.probes
open Ironwood.Boundary
open Draw (bind_eq_ok post)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

abbrev Values := alloc.vec.Vec F128

theorem copy (xs : Slice F128) :
    alloc.slice.Slice.to_vec F128.Insts.CoreCloneClone xs ⦃ v => v.val = xs.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ xs (by intros; rfl))
  rintro v rfl
  rfl

theorem sample_points_loop_eq (count dim : Usize) (flat : alloc.vec.Vec F128)
    (hlen : flat.val.length = count.val * dim.val) :
    sample_points_loop count dim flat
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec F128) count) 0#usize ⦃ out =>
      out.val.length = count.val ∧
      ∀ i (hi : i < out.val.length),
        (out.val[i]'hi).val = (flat.val.drop (i * dim.val)).take dim.val ⦄ := by
  unfold sample_points_loop
  apply loop.spec_decr_nat (fun p => count.val - p.2.val)
    (fun p => p.2.val ≤ count.val ∧ p.1.val.length = p.2.val ∧
      ∀ j (hj : j < p.1.val.length),
        (p.1.val[j]'hj).val = (flat.val.drop (j * dim.val)).take dim.val)
  · rintro ⟨out, i⟩ ⟨hle, holen, hprev⟩
    dsimp only at hle holen hprev
    unfold sample_points_loop.body
    by_cases hlt : i < count
    · simp only [ite_eq_left hlt]
      have hlt' : i.val < count.val := hlt
      have hmul_le : (i.val + 1) * dim.val ≤ count.val * dim.val :=
        Nat.mul_le_mul_right dim.val (by omega)
      have hflat_max : count.val * dim.val ≤ Usize.max := by
        rw [← hlen]; exact flat.property
      have hstart_bound : i.val * dim.val ≤ Usize.max := by
        calc i.val * dim.val ≤ (i.val + 1) * dim.val := Nat.mul_le_mul_right _ (by omega)
          _ ≤ count.val * dim.val := hmul_le
          _ ≤ Usize.max := hflat_max
      have hend_bound : i.val * dim.val + dim.val ≤ count.val * dim.val := by
        simpa [Nat.succ_mul] using hmul_le
      step as ⟨start, hstart⟩
      step as ⟨i1, hi1⟩
      step as ⟨s, hs⟩
      apply WP.spec_bind (copy s)
      intro v hv
      have hout_max : out.val.length < Usize.max := by
        have := count.bv.isLt; scalar_tac
      step as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      have hout1_len : out1.val.length = i2.val := by
        rw [hout1, List.length_append, List.length_singleton, holen, hi2]
      refine ⟨by scalar_tac, hout1_len, ?_, by scalar_tac⟩
      intro j hj
      have hj' : j < i.val + 1 := by rw [hout1_len, hi2] at hj; exact hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt_j | rfl
      · have hj_out : j < out.val.length := by rw [holen]; exact hlt_j
        have hget : out1.val[j]'hj = out.val[j]'hj_out := by
          simp only [hout1]
          exact List.getElem_append_left hj_out
        rw [hget]
        exact hprev j hj_out
      · have hget : out1.val[i.val]'hj = v := by
          simp only [hout1]
          rw [List.getElem_append_right (Nat.le_of_eq holen)]
          simp [holen]
        rw [hget, hv, hs, List.slice, hstart, hi1, hstart, Nat.add_sub_cancel_left]
    · simp only [ite_eq_right hlt, spec_ok]
      have heq : i.val = count.val := by scalar_tac
      exact ⟨holen.trans heq, hprev⟩
  · simp [alloc.vec.Vec.with_capacity]

theorem evaluations (ps : alloc.vec.Vec Values) (ys : Values)
    (len : ps.val.length = ys.val.length) :
    build_evaluations ps ys ⦃ out =>
      out.val = List.zipWith Evaluation.mk ps.val ys.val ⦄ := by
  unfold build_evaluations build_evaluations_loop
  step
  let all := List.zipWith Evaluation.mk ps.val ys.val
  have size : all.length = ps.val.length := by simp [all,len]
  apply loop.spec_decr_nat (fun p => ps.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ ps.val.length ∧ p.1.val.length = ps.val.length ∧
      p.1.val.drop p.2.2.val = ps.val.drop p.2.2.val ∧
      p.2.1.val = all.take p.2.2.val)
  · rintro ⟨rest,out,i⟩ ⟨le,same,tail,prior⟩
    dsimp only at le same tail prior
    simp only [build_evaluations_loop.body]
    split
    · rename_i lt
      have bound : i.val < ps.val.length := by scalar_tac
      have cap : out.val.length < Usize.max := by
        have h := ps.property
        rw [prior,List.length_take]; scalar_tac
      step
      step
      step
      step
      refine ⟨by scalar_tac,?_,?_,?_,by scalar_tac⟩
      · simp [index_mut_back_post,same]
      · rw [index_mut_back_post,alloc.vec.Vec.set_val_eq,i2_post]
        rw [List.drop_set_of_lt (by omega)]
        simpa only [List.drop_drop] using congrArg (List.drop 1) tail
      · have get : rest.val[i.val]'(by omega) = ps.val[i.val] := by
          have eq := congrArg List.head? tail
          simpa [List.head?_drop,List.getElem?_eq_getElem (by omega : i.val < rest.val.length),
            List.getElem?_eq_getElem bound] using eq
        rw [out1_post,prior,i2_post,List.take_add_one,List.getElem?_eq_getElem (by omega : i.val < all.length)]
        simp [all,v_post,get,f_post]
    · have endAt : i.val = ps.val.length := by scalar_tac
      simp only [spec_ok]
      rw [prior,endAt,← size,List.take_length]
  · simp [alloc.vec.Vec.with_capacity]

end Ironwood.Verifier.Rust.Anchors
