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

private theorem load (bytes : Slice U8) (out : Slice F128) (offset : Usize)
    (fit : offset.val + 16 * out.val.length ≤ bytes.val.length) :
    read_fields_loop bytes out offset 0#usize ⦃ r =>
      r.1.val = decode ⟨bytes,offset⟩ out.val.length ∧
      r.2.val = offset.val + 16 * out.val.length ⦄ := by
  unfold read_fields_loop
  apply loop.spec_decr_nat (fun p => out.val.length - p.2.2.val) (fun p =>
    p.1.val.length = out.val.length ∧ p.2.2.val ≤ out.val.length ∧
    p.2.1.val = offset.val + 16*p.2.2.val ∧
    ∀ j, j < p.2.2.val → p.1.val[j]? = some (field bytes.val (offset.val + 16*j)))
  · rintro ⟨dst,start,i⟩ ⟨sz,le,atByte,done⟩
    dsimp only at *
    simp only [read_fields_loop.body]
    split
    · rename_i lt
      have hi : i.val < out.val.length := by scalar_tac
      step with field_eq bytes start (by omega)
      step*
      refine ⟨by simp [s1_post,sz],by omega,by omega,?_,by omega⟩
      intro j hj
      rw [s1_post,Slice.set_val_eq]
      by_cases h : j = i.val
      · subst j
        rw [List.getElem?_set_self (by omega),f_post,atByte]
      · rw [List.getElem?_set_ne (by omega)]
        exact done j (by omega)
    · rename_i ge
      have last : i.val = out.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨?_,by omega⟩
      apply List.ext_getElem
      · simp [sz,decode]
      intro j hj _
      have eq := done j (by omega)
      rw [List.getElem?_eq_getElem hj] at eq
      simpa [decode] using eq
  · simp


/-- The field reader checks the entire message before touching the cursor.
The decode is little endian, in the same basis as LaneCodec.layout. -/
theorem read_eq (r : WireReader) (out : Slice F128) (valid : r.pos.val ≤ r.bytes.val.length) :
    read_fields r out ⦃ result =>
      if r.pos.val + 16*out.val.length ≤ r.bytes.val.length then
        result.1 = true ∧ result.2.1.bytes = r.bytes ∧
        result.2.1.pos.val = r.pos.val + 16*out.val.length ∧
        result.2.2.val = decode r out.val.length
      else result = (false,r,out) ⦄ := by
  unfold read_fields
  step
  step
  split
  · rename_i short
    have h : ¬ r.pos.val + 16*out.val.length ≤ r.bytes.val.length := by scalar_tac
    simp [h]
  · rename_i enough
    have h : r.pos.val + 16*out.val.length ≤ r.bytes.val.length := by scalar_tac
    step with load r.bytes out r.pos h
    simp [h]
    exact ⟨out1_post1,out1_post⟩

end Ironwood.Verifier.Rust.Fields
