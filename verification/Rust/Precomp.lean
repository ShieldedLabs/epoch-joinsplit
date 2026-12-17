import Rust.Simd
import Rust.Scalar
import Mathlib.Tactic.Ring

/-! In fixed-challenge products Rust multiplies the upper limb by X
during setup, before the repeated PMULL operations. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated
set_option maxHeartbeats 900000

def Multiplier (r : F128) (p : PrecompR) : Prop :=
  ∀ x, p.mul x ⦃ y => y = r*x ⦄

theorem precompute (r : F128) : PrecompR.new r ⦃ Multiplier r ⦄ := by
  simp only [PrecompR.new,lo_eq,hi_eq,bind_ok]
  apply spec_bind (mul_x_eq _)
  intro u times
  simp only [vcreate_u64,vcombine_u64,vreinterpretq_p64_u64,vdupq_n_u64,
    vreinterpretq_u8_p128,lift,bind_ok,spec_ok]
  intro x
  simp [PrecompR.mul,F128.to_neon,F128.from_neon,vextq_p64,vgetq_lane_p64,
    vmull_p64,vmull_high_p64,vreinterpretq_p64_p128,vaddq_p64,Neon.ext,lo_pair,hi_pair]
  step with reduce_pair
  rw [pxt2_post]
  let a := low (LaneCodec.bits x)
  let b := high (LaneCodec.bits x)
  let c := low (LaneCodec.bits r)
  let d := high (LaneCodec.bits r)
  change pair (evalWord (prod a c ^^^ prod b d).toNat)
    (evalWord (prod b (c ^^^ u.bv) ^^^ prod a d).toNat) = r*x
  change evalWord u.bv.toNat = evalWord d.toNat * monbijouX64 at times
  simp only [BitVec.toNat_xor,prod_nat,eval_product,eval_xor,times]
  rw [mul_comm r,show evalWord b.toNat * (evalWord c.toNat + evalWord d.toNat * monbijouX64)
      + evalWord a.toNat * evalWord d.toNat = evalWord a.toNat * evalWord d.toNat +
      evalWord b.toNat * evalWord c.toNat + evalWord b.toNat * evalWord d.toNat * monbijouX64 by ring,
    pair_mul]
  exact congrArg₂ (· * ·) (repr x) (repr r)

end Ironwood.Verifier.Rust.Native
