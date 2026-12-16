import Rust.Simd
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result
open epoch_joinsplit.field.gf128 Ironwood.Commitment Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated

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
