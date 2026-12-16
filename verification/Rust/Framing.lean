import Rust.Leaf.Funs
import Rust.Sampling
import Boundary.Channel

/-! Check byte packing and nonce placement in the shared Rust channel.
A draw that fits requires no additional absorption. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript
open Ironwood.Boundary.Channel Ironwood.Verifier.Rust.Positions
set_option maxHeartbeats 1500000

def bytes (xs : List U8) : Bytes := xs.map (·.bv)

private theorem fromLE (a b c d : BitVec 8) :
    BitVec.cast (by rfl : 8 * 4 = 32) (BitVec.fromLEBytes [a,b,c,d]) =
    d ++ c ++ b ++ a := by
  simp [BitVec.fromLEBytes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append (x := d ++ c ++ b) (y := a)]
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

def Loaded (xs : Bytes) {n : Usize} (w : Aeneas.Std.Array U32 n) (k : ℕ) :=
  ∀ j : ℕ, j < k → ∀ hj : j < w.val.length, (w.val[j]'hj).bv = u32 xs j

theorem unpack (n : Usize) (b : Slice U8) (size : 4*n.val = b.val.length) :
    channel.unpack n b ⦃ w => Loaded (bytes b.val) w n.val ⦄ := by
  unfold channel.unpack channel.unpack_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ Loaded (bytes b.val) p.1 p.2.val)
  · rintro ⟨buf,i⟩ ⟨hi,done⟩
    dsimp only at hi done
    simp only [channel.unpack_loop.body]
    split
    · rename_i lt
      have lt' : i.val < n.val := lt
      step*
      refine ⟨by omega,?_,by omega⟩
      intro k hk hk'
      subst a
      by_cases same : k = i.val
      · subst k
        simp only [Std.Array.set_val_eq,List.getElem_set_self]
        rw [i8_post]
        change BitVec.cast (by rfl : 8 * 4 = 32) (BitVec.fromLEBytes [i1.bv,i3.bv,i5.bv,i7.bv]) = _
        rw [fromLE]
        simp only [u32,bytes,
          List.getElem?_map,i1_post,i3_post,i5_post,i7_post,i2_post,i4_post,i6_post,j_post]
        simp only [List.getElem?_eq_getElem (by omega : 4*i.val+3 < b.val.length),
          List.getElem?_eq_getElem (by omega : 4*i.val+2 < b.val.length),
          List.getElem?_eq_getElem (by omega : 4*i.val+1 < b.val.length),
          List.getElem?_eq_getElem (by omega : 4*i.val < b.val.length),
          Option.map_some,Option.getD_some]
      · simpa [List.getElem_set_ne,same,Ne.symm same] using done k (by omega) (by scalar_tac)
    · rename_i ge
      have eq : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      exact eq ▸ done
  · exact ⟨by simp,by intro k hk; simp at hk⟩

abbrev Compress (C : Type) := core.ops.function.FnMut C (CV × Buffer × U64 × U32 × U32) CV

/-- If the tail fits, preparing a draw preserves the entire channel and
callback state. No behavior is required of the compression callback. -/
theorem fits {C : Type} (compress : Compress C) (state : C) (c : ChainedChannel) (bits : U32)
    (space : bits = 0#u32 ∨ c.buf_len.val ≤ 56) :
    channel.ChainedChannel.prepare compress c bits state ⦃ p =>
      p.2 = (c,state) ∧ p.1.1 = c.cv ∧ Loaded (bytes c.buf.val) p.1.2 16 ⦄ := by
  unfold channel.ChainedChannel.prepare
  have skip : (if bits > 0#u32 then
      if c.buf_len > 56#usize then channel.ChainedChannel.compress_buffer compress c state
      else ok (c,state) else ok (c,state)) = ok (c,state) := by
    split
    · split
      · rcases space with h|h <;> scalar_tac
      · rfl
    · rfl
  rw [skip]
  step*
  step with unpack 16#usize s (by rw [s_post,Array.val_to_slice]; scalar_tac)
  simpa only [s_post,Array.val_to_slice] using a_post

theorem nonce (w : Buffer) (n : U64) :
    channel.with_nonce w n ⦃ z =>
      (∀ i : ℕ, ∀ h : i < 14, (z.val[i]'(by scalar_tac)) = (w.val[i]'(by scalar_tac))) ∧
      pair (z.val[14]'(by scalar_tac)) (z.val[15]'(by scalar_tac)) = n.val ⦄ := by
  unfold channel.with_nonce
  step*
  subst z block1
  constructor
  · intro j hj
    simp [List.getElem_set_ne,show 15 ≠ j by omega,show 14 ≠ j by omega]
  · simp [pair,i_post,i2_post,UScalar.cast_val_eq]
    rw [i1_post,Nat.shiftRight_eq_div_pow]
    have hn : n.val < 2^64 := n.bv.isLt
    rw [Nat.mod_eq_of_lt (by omega : n.val / 2^32 < 4294967296),Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : n.val % 4294967296 < 2^32),
      Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div n.val (2^32)

end Ironwood.Verifier.Rust.Framing
