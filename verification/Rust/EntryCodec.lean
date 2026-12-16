import Rust.Fields

/-! Check the digest and the initial two-byte nonce on the production
WireReader. Both use the same take with an atomic short-input path. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.codec
set_option maxHeartbeats 800000

theorem take (r : WireReader) (n : Usize) (valid : r.pos.val ≤ r.bytes.val.length) :
    WireReader.take r n ⦃ z =>
      if r.pos.val + n.val ≤ r.bytes.val.length then
        ∃ b, z.1 = core.result.Result.Ok b ∧
          b.val = (r.bytes.val.drop r.pos.val).take n.val ∧
          z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + n.val
      else z = (core.result.Result.Err (toStr "unexpected EOF in proof"),r) ⦄ := by
  unfold WireReader.take
  step
  split
  · have h : ¬ r.pos.val + n.val ≤ r.bytes.val.length := by scalar_tac
    simp [h]
  · have h : r.pos.val + n.val ≤ r.bytes.val.length := by scalar_tac
    step*
    simp [h,s_post,List.slice,i2_post]

theorem digest (r : WireReader) (fit : r.pos.val + 32 ≤ r.bytes.val.length) :
    WireReader.read_digest r ⦃ z =>
      ∃ a, z.1 = core.result.Result.Ok a ∧
        a.val = (r.bytes.val.drop r.pos.val).take 32 ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 32 ⦄ := by
  unfold WireReader.read_digest
  apply WP.spec_bind (take r 32#usize (by omega))
  rintro ⟨res,next⟩ h
  simp only [show (32#usize).val = 32 from rfl,ite_eq_left fit] at h
  obtain ⟨b,rfl,eq,bytes,pos⟩ := h
  step
  rw [z_post]
  step
  cases z with
  | Err _ =>
    have len : b.length = 32 := by change b.val.length = 32; rw [eq]; simp; omega
    exact False.elim (z_post len)

  | Ok a =>
    have same : a.val = b.val := z_post.1
    simp [core.result.Result.unwrap,bytes,pos,same,eq]

def little (xs : List (BitVec 8)) := xs.foldr (fun b n => b.toNat + 256*n) 0

theorem value (xs : List (BitVec 8)) : (BitVec.fromLEBytes xs).toNat = little xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have eq : (BitVec.fromLEBytes (b :: xs)).toNat =
        (BitVec.fromLEBytes xs ++ b).toNat := by
      rw [BitVec.fromLEBytes,BitVec.toNat_or,BitVec.toNat_append,Nat.or_comm,
        BitVec.toNat_setWidth_of_le (by simp),BitVec.toNat_shiftLeft,
        BitVec.toNat_setWidth_of_le (by simp)]
      rw [Nat.mod_eq_of_lt]
      · rw [Nat.shiftLeft_eq,List.length_cons,Nat.mul_add,pow_add]
        exact Nat.mul_lt_mul_of_pos_right (BitVec.isLt _) (by decide)
    rw [eq,BitVec.toNat_append_eq_mul_add,ih]
    simp only [little,List.foldr_cons]
    omega

theorem u16 (r : WireReader) (fit : r.pos.val + 2 ≤ r.bytes.val.length) :
    WireReader.read_u16 r ⦃ z =>
      ∃ a, z.1 = core.result.Result.Ok a ∧
        a.val = r.bytes.val[r.pos.val].val + 256 * r.bytes.val[r.pos.val+1].val ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 2 ⦄ := by
  unfold WireReader.read_u16
  apply WP.spec_bind (take r 2#usize (by omega))
  rintro ⟨res,next⟩ h
  simp only [show (2#usize).val = 2 from rfl,ite_eq_left fit] at h
  obtain ⟨b,rfl,eq,bytes,pos⟩ := h
  step
  rw [z_post]
  step
  cases z with
  | Err _ =>
    have len : b.length = 2 := by change b.val.length = 2; rw [eq]; simp; omega
    exact False.elim (z_post len)
  | Ok a =>
    have same : a.val = b.val := z_post.1
    simp only [core.result.Result.unwrap]
    step*
    refine ⟨i,rfl,?_,bytes,pos⟩
    change i.bv.toNat = _
    rw [i_post,BitVec.toNat_cast,value,same,eq]
    have two : (r.bytes.val.drop r.pos.val).take 2 =
        [r.bytes.val[r.pos.val],r.bytes.val[r.pos.val+1]] := by
      apply List.ext_getElem
      · simp; omega
      intro j _ hj
      simp only [List.length_cons,List.length_nil] at hj
      interval_cases j <;> simp
    rw [two]
    simp [little]

theorem nonce (r : WireReader) (fit : r.pos.val + 2 ≤ r.bytes.val.length) :
    WireReader.read_nonce r 2#usize ⦃ z =>
      ∃ a, z.1 = core.result.Result.Ok a ∧
        a.val = r.bytes.val[r.pos.val].val + 256 * r.bytes.val[r.pos.val+1].val ∧
        z.2.bytes = r.bytes ∧ z.2.pos.val = r.pos.val + 2 ⦄ := by
  simp only [WireReader.read_nonce,show (2#usize).val = 2 from rfl]
  apply WP.spec_bind (u16 r fit)
  rintro ⟨res,next⟩ ⟨a,rfl,eq,bytes,pos⟩
  step
  rw [z_post]
  step*


end Ironwood.Verifier.Rust.EntryCodec
