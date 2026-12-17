module
public import Rust.Simd
public import Rust.Scalar
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated
set_option maxHeartbeats 1500000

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

private def terms64 (w : alloc.vec.Vec U64) (x : Slice F128) :=
  List.zipWith (fun t a => embed t * a) w.val x.val

/-- The two vector lanes represent the two tower coefficients of the
running evaluation. They are reduced only once, after the last term. -/
theorem terminal_loop (w : alloc.vec.Vec U64) (x : Slice F128)
    (same : w.val.length = x.val.length) (s : UnredGf64) (start : Pending s 0) :
    Domain.terminal_value_loop x w s 0#usize ⦃ out =>
      Pending out (List.zipWith (fun t a => embed t * a) w.val x.val).sum ⦄ := by
  have len : (terms64 w x).length = x.val.length := by simp [terms64,same]
  change Domain.terminal_value_loop x w s 0#usize ⦃ out => Pending out (terms64 w x).sum ⦄
  unfold Domain.terminal_value_loop
  apply loop.spec_decr_nat (fun p => x.val.length - p.2.val)
    (fun p => p.2.val ≤ x.val.length ∧ Pending p.1 ((terms64 w x).take p.2.val).sum)
  · rintro ⟨acc,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [Domain.terminal_value_loop.body]
    split
    · rename_i lt
      have index : i.val < x.val.length := lt
      apply spec_bind (alloc.vec.Vec.index_usize_spec w i (by change i.val < w.val.length; omega))
      rintro t rfl
      rw [twiddle_new]
      simp only [bind_ok]
      step
      step with mul_unred
      step with add_unred inv ug_post
      step
      refine ⟨by omega,?_,by omega⟩
      rw [i3_post,List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton]
      simp only [terms64,List.getElem_zipWith]
      rw [f_post] at acc1_post
      exact acc1_post
    · rename_i ge
      have eq : i.val = x.val.length := le_antisymm le (le_of_not_gt ge)
      simpa [eq,List.take_of_length_le (show (terms64 w x).length ≤ x.val.length from len.le)] using inv
  · simpa using start

end Ironwood.Verifier.Rust.Native
