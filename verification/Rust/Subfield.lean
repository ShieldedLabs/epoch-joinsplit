module
public import Rust.Simd
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.kernel
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated
set_option maxHeartbeats 1500000

def embed (t : U64) : GF128 := algebraMap GF64 GF128 (word t)

theorem from_gf64 (t : U64) : F128.from_gf64 t = ok (embed t) := by
  simp [F128.from_gf64,new_eq,pack,pair,embed,word]
  exact Or.inl gf64FromU64_zero

def twiddle (t : U64) : PrecompGf64 := ⟨t.bv ++ t.bv⟩
def reducer : Gf64Reducer := ⟨DIRECT_SPILL_TBL.bv⟩

theorem twiddle_new (t : U64) : PrecompGf64.new t = ok (twiddle t) := by
  simp [PrecompGf64.new,vdupq_n_u64,vreinterpretq_p64_u64,twiddle]

theorem reducer_new : Gf64Reducer.new = ok reducer := by
  simp [Gf64Reducer.new,vreinterpretq_u8_p128,reducer]

/-- Each polynomial contributes one coefficient in the quadratic tower.
No degree restriction is needed on either unreduced coefficient. -/
def Pending (p : UnredGf64) (x : F128) : Prop :=
  ∃ a b : V, p = ⟨Aeneas.Std.Array.make 2#usize [a,b]⟩ ∧
    pair (evalWord a.toNat) (evalWord b.toNat) = x

theorem mul_unred (t : U64) (x : F128) :
    (twiddle t).mul_unred x ⦃ p => Pending p (embed t * x) ⦄ := by
  simp [PrecompGf64.mul_unred,twiddle,F128.to_neon,vgetq_lane_p64,vmull_p64,
    vmull_high_p64,vreinterpretq_p64_p128,lo_pair,hi_pair]
  refine ⟨prod (low (LaneCodec.bits x)) t.bv,prod (high (LaneCodec.bits x)) t.bv,rfl,?_⟩
  rw [prod_nat,prod_nat,eval_product,eval_product]
  conv_rhs => rw [← repr x]
  change _ = algebraMap GF64 GF128 (evalWord t.bv.toNat) * _
  simp only [pair,map_mul]
  ring

theorem add_unred {p q : UnredGf64} {x y : F128} (hp : Pending p x) (hq : Pending q y) :
    p.add q ⦃ out => Pending out (x+y) ⦄ := by
  obtain ⟨a,b,rfl,rfl⟩ := hp
  obtain ⟨c,d,rfl,rfl⟩ := hq
  simp [UnredGf64.add,Aeneas.Std.Array.index_usize,Aeneas.Std.Array.make,vaddq_p64]
  refine ⟨a ^^^ c,b ^^^ d,rfl,?_⟩
  simp only [BitVec.toNat_xor,eval_xor,pair,map_add,add_mul]
  ring

theorem reduce_gf64 {p : UnredGf64} {x : F128} (hp : Pending p x) :
    reducer.reduce p ⦃ out => out = x ⦄ := by
  obtain ⟨a,b,rfl,rfl⟩ := hp
  simp only [Gf64Reducer.reduce,reducer,F128.from_neon]
  step with reduce_pair
  assumption

theorem xor_reduce {p : UnredGf64} {x : F128} (hp : Pending p x) (base : F128) :
    reducer.xor_reduce base p ⦃ out => out = base + x ⦄ := by
  obtain ⟨a,b,rfl,rfl⟩ := hp
  simp only [Gf64Reducer.xor_reduce,reducer,F128.to_neon,F128.from_neon,
    vreinterpretq_u64_p64,vreinterpretq_p64_u64,veor3q_u64,veorq_u64]
  step with terms_eq
  have hx := xor_eq base (LaneCodec.bits.symm (lo ^^^ flo ^^^ fold2))
  simp [F128.xor,F128.to_neon,F128.from_neon,vaddq_p64] at hx
  rw [← lo_post,BitVec.xor_assoc (LaneCodec.bits base ^^^ lo),
    BitVec.xor_comm fold2 flo,BitVec.xor_assoc,← BitVec.xor_assoc lo]
  exact hx

theorem mul_gf64 (x : F128) (t : U64) :
    F128.mul_gf64 x t ⦃ out => out = embed t * x ⦄ := by
  simp [F128.mul_gf64,twiddle_new,reducer_new]
  step with mul_unred
  exact reduce_gf64 ug_post

/-- The coefficient order used by the encoder and the commitment layout. -/
def contract1 (x y t : GF128) : GF128 :=
  x + t*y

def contract2 (x0 x1 x2 x3 lo hi : GF128) : GF128 :=
  (x0 + lo*x1) + hi*(x2 + lo*x3)

theorem butterfly (t : U64) (x y : F128) :
    butterfly_step x y (twiddle t) reducer
      ⦃ out => out = (contract1 x y (embed t), contract1 x y (embed t+1)) ⦄ := by
  simp only [butterfly_step,xor_eq]
  step with mul_unred
  step with xor_reduce ug_post
  simp [nu_post,contract1]
  ring

/-- Pairs (0,2) and (1,3) first use p. The two children then use a and b.
The fused kernel reduces only three times for these four evaluations. -/
theorem radix4 (p a b : U64) (x0 x1 x2 x3 : F128) :
    radix4_step x0 x1 x2 x3 (twiddle p) (twiddle a) (twiddle b) reducer
      ⦃ out =>
        let eval := contract2 x0 x1 x2 x3
        out = (eval (embed a) (embed p), eval (embed a+1) (embed p),
               eval (embed b) (embed p+1), eval (embed b+1) (embed p+1)) ⦄ := by
  simp only [radix4_step,xor_eq]
  step with mul_unred
  step with xor_reduce ug_post
  step with mul_unred
  step with mul_unred
  step with add_unred prod2_post ug1_post
  step with xor_reduce ug2_post
  step with mul_unred
  step with add_unred prod2_post ug3_post
  step with xor_reduce ug4_post
  simp [o0_post,o2_post,u1_post,contract2]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

end Ironwood.Verifier.Rust.Native
