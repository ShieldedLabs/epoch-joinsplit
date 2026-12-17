module
public import Rust.Leaf.Funs
public import Ironwood.Verifier.Arithmetic

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic
open scoped Classical
set_option maxHeartbeats 2000000

def lookup (xs : List F128) (i : ℕ) := xs[i]?.getD 0

theorem new_eq (lo hi : U64) : F128.new lo hi = ok (LaneCodec.bits.symm (hi.bv ++ lo.bv)) := by
  simp [F128.new,core.intrinsics.transmute,Aeneas.Std.Array.make]
  rfl

def lowLimb (x : F128) := (LaneCodec.bits x).extractLsb' 0 64
def highLimb (x : F128) := (LaneCodec.bits x).extractLsb' 64 64

theorem join_limbs (a b : BitVec 64) :
    (a.setWidth 128 ||| (b.setWidth 128 <<< 64)) = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or,BitVec.getLsbD_append,BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64
  · simp [BitVec.getLsbD_setWidth,hi,h]
  · simp [hi,h,show 64 ≤ i by omega,show i-64 < 128 by omega]

theorem packed (x : F128) : highLimb x ++ lowLimb x = LaneCodec.bits x :=
  BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)

theorem lo_eq (x : F128) : F128.lo x = ok ⟨lowLimb x⟩ := by
  simp [F128.lo, F128.to_neon, core.core_arch.arm_shared.neon.generated.vgetq_lane_p64]
  rfl

theorem hi_eq (x : F128) : F128.hi x = ok ⟨highLimb x⟩ := by
  simp [F128.hi, F128.to_neon, core.core_arch.arm_shared.neon.generated.vgetq_lane_p64]
  rfl

open Ironwood.Neon core.core_arch.arm_shared.neon.generated

private theorem unpack (x : V) :
    LaneCodec.bits.symm x = pair (evalWord (low x).toNat) (evalWord (high x).toNat) := by
  rw [← pack, show high x ++ low x = x from
    BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)]

theorem repr (a : F128) :
    pair (evalWord (low (LaneCodec.bits a)).toNat) (evalWord (high (LaneCodec.bits a)).toNat) = a :=
  (unpack (LaneCodec.bits a)).symm.trans (LaneCodec.bits.symm_apply_apply a)

theorem xor_eq (x y : F128) : F128.xor x y = ok (x+y) := by
  simp [F128.xor,F128.to_neon,vaddq_p64,F128.from_neon]
  rw [unpack]
  have lo (a b : V) : low (a ^^^ b) = low a ^^^ low b := BitVec.extractLsb'_xor
  have hi (a b : V) : high (a ^^^ b) = high a ^^^ high b := BitVec.extractLsb'_xor
  rw [lo,hi,BitVec.toNat_xor,BitVec.toNat_xor,eval_xor,eval_xor]
  exact Eq.trans (by simp only [pair,map_add,add_mul]; ring)
    (congrArg₂ (· + ·) (repr x) (repr y))

open core.core_arch.aarch64.neon.generated

private theorem max_zero (a b : BitVec 32) :
    larger a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold larger
  split
  · rename_i h
    exact ⟨fun hb => ⟨BitVec.eq_of_toNat_eq (by rw [hb] at h; simp at h; exact h),hb⟩,And.right⟩
  · rename_i h
    exact ⟨fun ha => False.elim (h (by simp [ha])),And.left⟩

private theorem lanes_zero (x : V) :
    larger (larger (x.extractLsb' 0 32) (x.extractLsb' 32 32))
      (larger (x.extractLsb' 64 32) (x.extractLsb' 96 32)) = 0 ↔ x = 0 := by
  simp only [max_zero]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lane (off : ℕ) (h : x.extractLsb' off 32 = 0) (lo : off ≤ i) (lt : i < off+32) :
        x.getLsbD i = (0 : V).getLsbD i := by
      have z := congrArg (fun u => u.getLsbD (i-off)) h
      simp only [BitVec.getLsbD_extractLsb',show i-off < 32 by omega,decide_true,
        Bool.true_and,Nat.add_sub_of_le lo] at z
      simpa using z
    by_cases h : i < 32
    · exact lane _ a (by omega) h
    by_cases j : i < 64
    · exact lane _ b (by omega) j
    by_cases k : i < 96
    · exact lane _ c (by omega) k
    exact lane _ d (by omega) hi
  · rintro rfl
    decide

theorem compare_eq (x y : F128) :
    F128.Insts.CoreCmpPartialEqF128.eq x y = ok (decide (x = y)) := by
  simp only [F128.Insts.CoreCmpPartialEqF128.eq,F128.xor,F128.to_neon,vaddq_p64,F128.from_neon,
    vreinterpretq_u32_p64,vmaxvq_u32,bind_ok,Equiv.apply_symm_apply]
  congr 1
  rw [decide_eq_decide]
  change (UScalar.mk _ : U32) = 0#u32 ↔ _
  rw [show (0#u32) = UScalar.mk 0 by rfl,UScalar.mk.injEq,lanes_zero]
  erw [BitVec.xor_eq_zero_iff]
  exact LaneCodec.bits.injective.eq_iff

end Ironwood.Verifier.Rust.Native
