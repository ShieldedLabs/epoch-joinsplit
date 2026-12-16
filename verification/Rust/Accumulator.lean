module
public import Rust.Simd
public import Ironwood.Verifier.Leaf
public import Ironwood.Outer.Batch
public import Ironwood.Inner.Replay
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic Ironwood.Neon
open core.core_arch.aarch64.neon.generated core.core_arch.arm_shared.neon.generated
set_option maxHeartbeats 1500000

def registers (l m h : V) : UnredAcc :=
  ⟨Aeneas.Std.Array.make 3#usize [l,m,h]⟩

def value (l m h : V) : GF128 :=
  let a := evalWord l.toNat + evalWord h.toNat
  pair a (evalWord m.toNat + a + evalWord h.toNat * monbijouX64)

/-- The middle register accumulates products of sums of limbs. Only the high
register needs a spare top bit, for the shift in the final reduction. -/
def Represents (s : UnredAcc) (z : GF128) : Prop :=
  ∃ l m h : V, s = registers l m h ∧ h.toNat < 2^127 ∧ value l m h = z

private theorem combine (l m h l' m' h' : V) (a : h.toNat < 2^127) (b : h'.toNat < 2^127) :
    Represents (registers (l ^^^ l') (m ^^^ m') (h ^^^ h')) (value l m h + value l' m' h') := by
  refine ⟨_,_,_,rfl,?_,?_⟩
  · rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow a b
  · simp only [value,BitVec.toNat_xor,eval_xor,pair,map_add,map_mul]
    ring

private theorem karatsuba (a b c d : Lane) :
    value (prod a c) (prod (a ^^^ b) (c ^^^ d)) (prod b d) =
      pair (evalWord a.toNat) (evalWord b.toNat) * pair (evalWord c.toNat) (evalWord d.toNat) := by
  simp only [value,prod_nat,eval_product,BitVec.toNat_xor,eval_xor,← pair_mul]
  congr 1
  rw [add_mul,mul_add,mul_add]
  have cancel (x y u v : GF64) : x + y + (u + v) + (x + v) = y + u := by
    rw [show x + y + (u + v) + (x + v) = y + u + (x+x) + (v+v) by ring]
    simp [CharTwo.add_self_eq_zero]
  rw [cancel]

theorem empty :
    UnredAcc.Insts.CoreDefaultDefault.default ⦃ s => Represents s 0 ⦄ := by
  simp only [UnredAcc.Insts.CoreDefaultDefault.default,vreinterpretq_p64_p128]
  step*
  refine ⟨0,0,0,rfl,by decide,?_⟩
  simp [value,evalWord,pair]

theorem merge {s t : UnredAcc} {x y : GF128} (a : Represents s x) (b : Represents t y) :
    s.add t ⦃ r => Represents r (x+y) ⦄ := by
  obtain ⟨l,m,h,rfl,ha,rfl⟩ := a
  obtain ⟨p,q,r,rfl,hb,rfl⟩ := b
  simp [UnredAcc.add,registers,Aeneas.Std.Array.index_usize,Aeneas.Std.Array.make,vaddq_p64]
  exact combine l m h p q r ha hb

private theorem update (l m h : V) (bound : h.toNat < 2^127) (a b c d : Lane) :
    Represents (registers (l ^^^ prod a c) (m ^^^ prod (a ^^^ b) (c ^^^ d)) (h ^^^ prod b d))
      (value l m h + pair (evalWord a.toNat) (evalWord b.toNat) *
          pair (evalWord c.toNat) (evalWord d.toNat)) := by
  rw [← karatsuba]
  apply combine _ _ _ _ _ _ bound
  rw [prod_nat]
  exact carry_bound b.isLt d.isLt

theorem mac {s : UnredAcc} {z : GF128} (inv : Represents s z) (x y : F128) :
    s.mac x y ⦃ r => Represents r (z+x*y) ⦄ := by
  obtain ⟨l,m,h,rfl,bound,rfl⟩ := inv
  have low_xor (x y : V) : low (x ^^^ y) = low x ^^^ low y := BitVec.extractLsb'_xor
  simp [UnredAcc.mac,registers,F128.to_neon,vextq_p64,Neon.ext,vaddq_p64,vgetq_lane_p64,
    vmull_p64,vmull_high_p64,vreinterpretq_p64_p128,
    Aeneas.Std.Array.index_usize,Aeneas.Std.Array.update,Aeneas.Std.Array.make,
    low_xor,lo_pair]
  have u := update l m h bound (low (LaneCodec.bits x)) (high (LaneCodec.bits x))
    (low (LaneCodec.bits y)) (high (LaneCodec.bits y))
  rw [repr,repr] at u
  exact u

theorem mac_fixed {s : UnredAcc} {z : GF128} (inv : Represents s z)
    (a b c d : U64) :
    s.mac_fixed a b (a ^^^ b) c d
      ⦃ r => Represents r (z + pair (word a) (word b) * pair (word c) (word d)) ⦄ := by
  obtain ⟨l,m,h,rfl,bound,rfl⟩ := inv
  simp [UnredAcc.mac_fixed,registers,vaddq_p64,vmull_p64,vreinterpretq_p64_p128,
    Aeneas.Std.Array.index_usize,Aeneas.Std.Array.update,Aeneas.Std.Array.make]
  step
  rw [i1_post,UScalar.val_xor]
  exact update l m h bound a.bv b.bv c.bv d.bv

theorem finish {s : UnredAcc} {z : GF128} (inv : Represents s z) :
    s.reduce ⦃ out => out = z ⦄ := by
  obtain ⟨l,m,h,rfl,bound,rfl⟩ := inv
  simp [UnredAcc.reduce,registers,Aeneas.Std.Array.index_usize,Aeneas.Std.Array.make,
    vreinterpretq_u8_p128,vreinterpretq_u64_p64,vdupq_n_u64,vshrq_n_u64,vextq_u64,
    vshlq_n_u64,veorq_u64,vreinterpretq_p64_u64,veor3q_u64,Neon.ext,vaddq_p64,F128.from_neon]
  rw [show high (BitVec.ofNat 128 0) = 0 by rfl,shift]
  apply spec_bind (reduce_pair (l ^^^ h) (m ^^^ (l ^^^ h) ^^^ (h <<< 1)))
  intro pxt pxt_post
  simp only [spec_ok]
  have fit : h.toNat <<< 1 < 2^128 := by rw [Nat.shiftLeft_eq]; omega
  rw [pxt_post]
  simp only [value,BitVec.toNat_xor,eval_xor,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt fit,eval_shift,pow_one]

private def terms (x y : Slice F128) := List.zipWith (· * ·) x.val y.val

private theorem accumulate (x y : Slice F128) (same : x.val.length = y.val.length)
    (s : UnredAcc) (start : Represents s 0) :
    dot_loop x y s 0#usize ⦃ out => Represents out (terms x y).sum ⦄ := by
  have len : (terms x y).length = x.val.length := by simp [terms,same]
  unfold dot_loop
  apply loop.spec_decr_nat (fun p => x.val.length - p.2.val)
    (fun p => p.2.val ≤ x.val.length ∧ Represents p.1 ((terms x y).take p.2.val).sum)
  · rintro ⟨acc,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [dot_loop.body]
    split
    · rename_i lt
      have index : i.val < x.val.length := lt
      step
      step
      step with mac inv f f1
      step
      refine ⟨by omega,?_,by omega⟩
      rw [i2_post,List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton]
      simp only [terms,List.getElem_zipWith]
      rw [f_post,f1_post] at acc1_post
      exact acc1_post
    · rename_i ge
      have eq : i.val = x.val.length := le_antisymm le (le_of_not_gt ge)
      simpa [eq,List.take_of_length_le (show (terms x y).length ≤ x.val.length from len.le)] using inv
  · simpa using start

theorem dot_eq (x y : Slice F128) (same : x.val.length = y.val.length) :
    dot x y ⦃ out => out = (List.zipWith (· * ·) x.val y.val).sum ⦄ := by
  unfold dot
  step
  step with empty
  step with accumulate x y same acc acc_post
  exact finish acc1_post

theorem dot_mismatch (x y : Slice F128) (h : x.val.length ≠ y.val.length) :
    dot x y = fail .assertionFailure := by
  have ne : x.len ≠ y.len := by
    intro e
    apply h
    exact congrArg (fun i : Usize => i.val) e
  simp [dot,ne]

open DriftLab.Binary

/-- Any common enumeration of the coefficients gives the same finite sum. -/
theorem dot_sum {ι : Type} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι)
    (u w : ι → F128) (x y : Slice F128)
    (hx : x.val = List.ofFn fun i => u (e i)) (hy : y.val = List.ofFn fun i => w (e i)) :
    dot x y ⦃ out => out = ∑ i, w i * u i ⦄ := by
  apply spec_mono (dot_eq x y (by simp [hx,hy]))
  intro out h
  rw [h,hx,hy,← e.sum_comp,← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i a b
    simp [List.getElem_zipWith,mul_comm]

/-- At the terminal stage the surviving values and coefficients both use
the commitment's binary index order. The Rust call takes values first. -/
theorem terminal_dot {m : ℕ} (u w : Table F128 m 0) (x y : Slice F128)
    (hx : x.val = Leaf.lanes (u Fin.elim0)) (hy : y.val = Leaf.lanes (w Fin.elim0)) :
    dot x y ⦃ out => out = Ironwood.Outer.Equation.dot w u ⦄ := by
  apply spec_mono (dot_sum (Coding.index m).symm (u Fin.elim0) (w Fin.elim0) x y hx hy)
  intro out h
  rw [h]
  change _ = ∑ i, ∑ j, w i j * u i j
  conv_rhs => rw [Fintype.sum_unique]
  exact congrArg (fun i : Bits 0 => ∑ j, w i j * u i j) (Subsingleton.elim _ _)

/-- The fixed-size skip kernel consumes the 63 supplied beta weights.
Constructing those weights from the grid is a separate obligation. -/
theorem skip_claim {n : ℕ} (G : Grid F128) (ch : Challenges F128 n) (msg : Fin 63 → F128)
    (weights messages : Aeneas.Std.Array F128 63#usize)
    (hw : weights.val = List.ofFn (G.beta ch.z)) (hm : messages.val = List.ofFn msg) :
    epoch_joinsplit.inner.skip_claim weights messages
      ⦃ out => out = skipTarget G ch msg ⦄ := by
  unfold epoch_joinsplit.inner.skip_claim
  step
  step
  apply spec_mono (dot_sum (Equiv.refl (Fin 63)) (G.beta ch.z) msg s s1
    (by rw [s_post,Aeneas.Std.Array.val_to_slice]; exact hw)
    (by rw [s1_post,Aeneas.Std.Array.val_to_slice]; exact hm))
  intro out h
  simpa [skipTarget,mul_comm] using h

end Ironwood.Verifier.Rust.Native
