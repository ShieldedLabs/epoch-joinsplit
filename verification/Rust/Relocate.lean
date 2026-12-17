import Rust.Indexed

/-! A copy address has a 16-bit frame index and a 16-bit offset.
The packed pair index is obtained after relocating the word. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Copy
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.r1cs.copy_walk
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

def relocate (bases : List U32) (addr : ℕ) : ℕ :=
  ((bases[addr / 65536]?).map UScalar.val).getD 0 + addr % 65536

def Fits (bases : List U32) (addr : ℕ) :=
  addr / 65536 < bases.length ∧ relocate bases addr ≤ U32.max

theorem extend (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]

theorem address (addr : U32) (bases : Slice U32) (fit : Fits bases.val addr.val) :
    resolve addr bases ⦃ w => w.val = relocate bases.val addr.val ⦄ := by
  have mask : LOCAL_MASK ⦃ m => m = 65535#u32 ⦄ := by
    rw [LOCAL_MASK,FRAME_SHIFT]
    step*
  have bound := fit.2
  rw [relocate,List.getElem?_eq_getElem fit.1,Option.map_some,Option.getD_some] at bound
  unfold resolve
  rw [FRAME_SHIFT]
  step as ⟨i,hi⟩
  have index : (UScalar.cast .Usize i).val = addr.val / 65536 := by
    rw [extend,hi,Nat.shiftRight_eq_div_pow]
  simp only [lift,bind_ok]
  have lt := index.trans_lt fit.1
  step as ⟨b,hb⟩
  apply spec_bind mask
  rintro _ rfl
  have offset : (addr &&& 65535#u32).val = addr.val % 65536 := by
    rw [UScalar.val_and,show (65535#u32).val = 2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  have fits : b.val + (addr &&& 65535#u32).val ≤ U32.max := by
    simpa only [hb,index,offset] using bound
  step as ⟨w,hw⟩
  rw [hw,offset,relocate,List.getElem?_eq_getElem fit.1,Option.map_some,Option.getD_some]
  simp only [hb,index]

def port (slot : ColumnSlot) (whole : ℕ) (b : Batch) :=
  if slot.op.val < whole then b.whole_start.val + slot.op.val
  else b.run_start.val + (slot.op.val - whole)

def word (slot : ColumnSlot) (unit : Bool) (b : Batch) :=
  if unit then 0 else relocate b.bases.val slot.address.val / 2

def Valid (slot : ColumnSlot) (whole : ℕ) (unit : Bool) (b : Batch) :=
  port slot whole b ≤ Usize.max ∧ (unit = false → Fits b.bases.val slot.address.val)

theorem location (slot : ColumnSlot) (whole : Usize) (unit : Bool) (b : Batch)
    (good : Valid slot whole.val unit b) :
    ColumnSlot.location slot whole b unit
      ⦃ x => x.1.val = port slot whole.val b ∧ x.2.val = word slot unit b ⦄ := by
  unfold ColumnSlot.location
  simp only [lift,bind_ok]
  apply spec_bind (Pₘ := fun p => p.val = port slot whole.val b)
  · have room := good.1
    unfold port at room ⊢
    split
    · rw [ite_eq_left (by rw [← extend slot.op]; scalar_tac)] at room ⊢
      have eq := extend slot.op
      step as ⟨i,hi⟩
      rw [hi,eq]
    · rw [ite_eq_right (by rw [← extend slot.op]; scalar_tac)] at room ⊢
      have eq := extend slot.op
      step as ⟨j,hj⟩
      step as ⟨i,hi⟩
      rw [hi,hj,eq]
  intro p hp
  cases unit
  · simp only [Bool.false_eq_true,ite_false]
    apply spec_bind (address _ _ (good.2 rfl))
    intro w hw
    step as ⟨m,hm⟩
    exact ⟨hp,by rw [hm,extend,hw]; rfl⟩
  · exact (spec_ok _).mpr ⟨hp,rfl⟩

end Ironwood.Verifier.Rust.Native.Copy
