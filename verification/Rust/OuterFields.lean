import Rust.Digests
import Rust.First

/-! The outer field reader checks the entire message length before decoding.
On success, the unframed tail and original Rust slice advance in lockstep. -/
noncomputable section
namespace Ironwood.Verifier.Rust
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.codec epoch_joinsplit.field.gf128
open Ironwood.Boundary Simulator.Flow EntryCodec
open Draw (bind_eq_ok post)
set_option maxHeartbeats 450000
set_option maxRecDepth 6000

namespace Fields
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

end Fields

namespace Wire

private theorem fieldAt {xs ys : List U8} {i j : ℕ} (rest : xs.drop i = ys.drop j)
    (k : ℕ) (fit : i+16*k+16 ≤ (proof xs).size) :
    Fields.field ys (j+16*k) = Recovery.value (Recovery.fieldAt (proof xs) (i+16*k) fit) := by
  have limb (offset : ℕ) : Fields.limb ys (j+offset) = Fields.limb xs (i+offset) := by
    unfold Fields.limb
    rw [← List.drop_drop,← List.drop_drop,rest]
  rw [field_value,Fields.field,Recovery.value,Nat.add_assoc j,Nat.add_assoc i,limb,limb]

theorem take_fields {r w} (aligned : Aligned origin r w) (n : Usize)
    {v : alloc.vec.Vec F128} {next : WireReader}
    (run : outer.exchange.take_fields r n = ok (.Ok v,next)) :
    ∃ x u, w.take n.val = some (x,u) ∧ v.val = List.ofFn x ∧ Aligned origin next u := by
  unfold outer.exchange.take_fields at run
  simp only [F128.ZERO,bind_ok,lift,alloc.vec.Vec.deref_mut] at run
  obtain ⟨dst,init,run⟩ := bind_eq_ok run
  have len : dst.slice.val.length = n.val :=
    (post init (alloc.vec.from_elem_global_spec F128.Insts.CoreCloneClone (0 : F128) n rfl)).2
  obtain ⟨⟨b,reader,sub⟩,get,run⟩ := bind_eq_ok run
  have read := post get (Fields.read_eq r dst.slice aligned.1)
  dsimp only at read
  rw [len] at read
  cases b with
  | false => cases Result.ok_injective run
  | true =>
    cases Result.ok_injective run
    split at read
    · rename_i fit
      obtain ⟨_,src,pos,fields⟩ := read
      have size := remaining aligned
      have valid := aligned.2.1
      have bound : w.offset + 16*n.val ≤ w.bytes.size := by omega
      rw [WireIn.take,dite_eq_left bound]
      refine ⟨_,_,rfl,?_,move aligned bound src pos⟩
      change sub.val = _
      rw [fields,Fields.decode]
      apply congrArg List.ofFn
      funext k
      obtain ⟨_,_,_,xs,same,rest⟩ := aligned
      cases w
      dsimp only at *
      subst_vars
      exact fieldAt rest k.val _
    · cases read

theorem receive {r w} (aligned : Aligned origin r w) (f : Channel.Table)
    {s : Channel.State} {c : Live} (tracked : First.Tracks s c) (n : Usize)
    {v : alloc.vec.Vec F128} {next : WireReader} {after : Live}
    (run : outer.exchange.read_and_observe_fields (First.methods f) r c n =
      ok (.Ok v,next,after)) :
    ∃ x u, w.take n.val = some (x,u) ∧ v.val = List.ofFn x ∧ Aligned origin next u ∧
      First.Tracks (Channel.absorb f s (Entry.fields (List.ofFn x))) after := by
  unfold outer.exchange.read_and_observe_fields at run
  obtain ⟨⟨res,reader⟩,get,run⟩ := bind_eq_ok run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok vec =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨out,observe,done⟩ := bind_eq_ok run
    cases Result.ok_injective done
    obtain ⟨x,u,read,values,moved⟩ := take_fields aligned n get
    refine ⟨x,u,read,values,moved,?_⟩
    rw [← values]
    have seen := post observe (First.observe f tracked v.deref)
    simpa [alloc.vec.Vec.deref] using seen

end Wire
end Ironwood.Verifier.Rust
