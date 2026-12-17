import Rust.ByteTable
import Rust.Observe

/-! Read one byte at a time, in increasing order within each limb.
The two limbs use the same table with disjoint ranges of byte indices. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.ByteTable
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear
open Finset Ironwood.Commitment Ironwood.Boundary
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {B N : Usize} {basis : Std.Array F128 B} {tbl : Table N}

private theorem more (mask : U64) (start g : ℕ) (lt : g < 8) :
    selected (group basis (8*start)) (8*g) mask.val +
      selected (group basis (8*(start+g))) 8
        ((core.num.U64.to_le_bytes mask).val[g]'(by scalar_tac)).val =
    selected (group basis (8*start)) (8*(g+1)) mask.val := by
  rw [Nat.mul_add 8 g 1,Nat.mul_one,selected,selected,selected,sum_range_add _ (8*g)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have small := mem_range.mp hj
  simp only [core.num.U64.to_le_bytes,Array.from_val,Framing.word_bytes,Entry.le64,
    List.getElem_map,List.getElem_ofFn,UScalar.val,BitVec.testBit_toNat,
    group]
  simp [small,Nat.mul_add,Nat.add_assoc]

theorem limb (valid : Built basis tbl N.val) (start : Usize)
    (fits : start.val + 8 ≤ N.val) (mask : U64) :
    apply_limb tbl start mask ⦃ x => x = selected (group basis (8*start.val)) 64 mask.val ⦄ := by
  unfold apply_limb
  simp only [lift,F128.ZERO,bind_ok]
  unfold apply_limb_loop
  apply loop.spec_decr_nat (fun s => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ s.1 = selected (group basis (8*start.val)) (8*s.2.val) mask.val)
  · rintro ⟨a,g⟩ ⟨le,acc⟩
    dsimp only at le acc
    subst a
    simp only [apply_limb_loop.body]
    split
    · rename_i lt
      step as ⟨i,hi⟩
      step as ⟨w,hw⟩
      simp only [lift,bind_ok]
      have width : (UScalar.cast .Usize w).val = w.val := by
        rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
      step as ⟨chunk,hc⟩
      step as ⟨v,hv⟩
      rw [xor_eq,bind_ok]
      step as ⟨j,hj⟩
      rw [hj]
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hv,hc,valid _ _ (by scalar_tac) _ _ (by scalar_tac),width,hi,hw]
      exact more mask start.val g.val (by scalar_tac)
    · simp only [spec_ok]
      rw [show g.val = 8 by scalar_tac]
  · simp [selected]

theorem read64 {a : Std.Array F128 64#usize} {t : Table 8#usize}
    (valid : Built a t 8) (mask : U64) :
    apply_u64_byte_table t mask ⦃ x => x = selected (lookup a.val) 64 mask.val ⦄ := by
  have z : group a (8 * (0#usize).val) = lookup a.val := by
    change group a 0 = _
    funext i
    simp [group]
  rw [← z]
  exact limb valid 0#usize (by scalar_tac) mask

theorem read128 {a : Std.Array F128 128#usize} {t : Table 16#usize}
    (valid : Built a t 16) (x : F128) :
    apply_byte_table t x ⦃ y => y = selected (lookup a.val) 128 (LaneCodec.bits x).toNat ⦄ := by
  unfold apply_byte_table
  rw [lo_eq,bind_ok]
  apply spec_bind (limb valid _ (by scalar_tac) _)
  rintro _ rfl
  rw [hi_eq,bind_ok]
  apply spec_bind (limb valid _ (by scalar_tac) _)
  rintro _ rfl
  rw [xor_eq,spec_ok]
  change selected (group a 0) 64 (lowLimb x).toNat +
    selected (group a 64) 64 (highLimb x).toNat =
    selected (lookup a.val) (64+64) (LaneCodec.bits x).toNat
  rw [selected,selected,selected,sum_range_add _ 64 64]
  congr 1 <;> refine sum_congr rfl fun j hj => ?_ <;>
    simp only [BitVec.testBit_toNat,lowLimb,highLimb,BitVec.getLsbD_extractLsb',
      decide_eq_true (mem_range.mp hj),Bool.true_and,group,Nat.zero_add]

end Ironwood.Verifier.Rust.Native.ByteTable
