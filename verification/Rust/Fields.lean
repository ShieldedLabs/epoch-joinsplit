module
public import Rust.Arithmetic

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Fields
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.codec epoch_joinsplit.field.gf128 Ironwood.Commitment
set_option maxHeartbeats 950000

def limb (bytes : List U8) (i : ℕ) : BitVec 64 :=
  (BitVec.fromLEBytes (((bytes.drop i).take 8).map (·.bv))).setWidth 64

def field (bytes : List U8) (i : ℕ) : F128 :=
  LaneCodec.bits.symm (limb bytes (i+8) ++ limb bytes i)

def decode (r : WireReader) (n : ℕ) : List F128 :=
  List.ofFn fun j : Fin n => field r.bytes.val (r.pos.val + 16*j.val)

private theorem limb_eq (bytes : Slice U8) (idx : Usize) (fit : idx.val + 8 ≤ bytes.val.length) :
    limb_at bytes idx ⦃ x => x.bv = limb bytes.val idx.val ⦄ := by
  unfold limb_at
  step*
  have len : s1.val.length = 8 := by change s1.length = 8; omega
  have chunk : (to_slice_mut_back s2).val = s1.val := by
    rw [to_slice_mut_back_post,s2_post,Array.from_slice_val _ _ len]
  have cast {n : ℕ} (v : BitVec n) (e : n = 64) : v.cast e = v.setWidth 64 := by
    subst n; simp
  change (BitVec.fromLEBytes ((to_slice_mut_back s2).val.map U8.bv)).cast (by simp) = _
  have bytesEq : (to_slice_mut_back s2).val = (bytes.val.drop idx.val).take 8 := by
    rw [chunk,s1_post,i_post,List.slice,Nat.add_sub_cancel_left]
  rw [cast,bytesEq]
  rfl

theorem field_eq (bytes : Slice U8) (idx : Usize)
    (fit : idx.val + 16 ≤ bytes.val.length) :
    field_at bytes idx ⦃ x => x = field bytes.val idx.val ⦄ := by
  unfold field_at
  step with limb_eq bytes idx (by omega)
  step
  step with limb_eq bytes i1 (by omega)
  simp [Native.new_eq,field,i_post,i2_post,i1_post]

end Ironwood.Verifier.Rust.Fields
