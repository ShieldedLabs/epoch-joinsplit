import Rust.Serialization

/-! Exact Rust absorption of public words and field arrays. The live
channel, including its pending bytes, and the ordered callback trace
are threaded through every element. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Commitment
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
variable (f : Table)

private theorem suffix {α : Type} (xs : List α) (i : ℕ) (hi : i < xs.length)
    (wire : α → Bytes) :
    (xs.drop i).flatMap wire = wire xs[i] ++ (xs.drop (i+1)).flatMap wire := by
  rw [List.drop_eq_getElem_cons hi,List.flatMap_cons]

def publicData (xs : List U64) := xs.flatMap fun x => Entry.le64 x.bv

theorem public_loop {s : State} {c : ChainedChannel} (stored : Stored s c) (ws : Slice U64) :
    channel.ChainedChannel.from_public_loop (compress f) ws s.calls c 0#usize ⦃ p =>
      Tracks (absorb f s (publicData ws.val)) (p.2,p.1) ⦄ := by
  unfold channel.ChainedChannel.from_public_loop
  apply loop.spec_decr_nat (fun p => ws.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ ws.val.length ∧ ∃ r, Stored r p.2.1 ∧ p.1 = r.calls ∧
      absorb f r (publicData (ws.val.drop p.2.2.val)) = absorb f s (publicData ws.val))
  · rintro ⟨cs,ch,i⟩ ⟨hi,r,rep,rfl,rem⟩
    dsimp only at hi rep rem
    simp only [channel.ChainedChannel.from_public_loop.body]
    split
    · rename_i lt
      have bound : i.val < ws.val.length := lt
      step
      step
      step
      apply WP.spec_bind (absorb_eq f rep _)
      rintro ⟨next,log⟩ ⟨record,same⟩
      dsimp only at record same
      step as ⟨j,inc⟩
      refine ⟨by scalar_tac,⟨_,record,same,?_⟩,by scalar_tac⟩
      rw [← rem,← Channel.append]
      congr 1
      simp only [s_post,Array.val_to_slice,a_post,bytes,List.map_map,Function.comp_def,
        word_bytes,i2_post,inc,publicData]
      erw [List.map_id]
      exact (suffix ws.val i.val bound (fun x => Entry.le64 x.bv)).symm
    · rename_i ge
      have endAt : i.val = ws.val.length := by scalar_tac
      simp only [spec_ok]
      rw [← rem,endAt,List.drop_length]
      exact ⟨rep,rfl⟩
  · exact ⟨by simp,s,stored,rfl,by simp⟩

theorem fields_loop {s : State} {c : ChainedChannel} (stored : Stored s c) (xs : Slice F128) :
    channel.ChainedChannel.absorb_fields (compress f) c xs s.calls ⦃ p =>
      Tracks (absorb f s (Entry.fields xs.val)) p ⦄ := by
  unfold channel.ChainedChannel.absorb_fields channel.ChainedChannel.absorb_fields_loop
  apply loop.spec_decr_nat (fun p => xs.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ xs.val.length ∧ ∃ r, Stored r p.1 ∧ p.2.1 = r.calls ∧
      absorb f r (Entry.fields (xs.val.drop p.2.2.val)) = absorb f s (Entry.fields xs.val))
  · rintro ⟨ch,cs,i⟩ ⟨hi,r,rep,rfl,rem⟩
    dsimp only at hi rep rem
    simp only [channel.ChainedChannel.absorb_fields_loop.body]
    split
    · rename_i lt
      have bound : i.val < xs.val.length := lt
      step
      simp only [F128.lo,F128.hi,lift]
      step*
      apply WP.spec_bind (absorb_eq f rep _)
      rintro ⟨next,log⟩ ⟨record,same⟩
      dsimp only at record same
      step as ⟨j,inc⟩
      refine ⟨by scalar_tac,⟨_,record,same,?_⟩,by scalar_tac⟩
      rw [← rem,← Channel.append]
      congr 1
      have enc : (high e).setWidth 128 <<< 64 = i6.bv := i6_post1.symm
      simp only [Array.val_to_slice,core.num.U128.to_le_bytes,Array.from_val,bytes,
        List.map_map,Function.comp_def,inc,Entry.fields]
      erw [List.map_id]
      have bits : (low e).setWidth 128 ||| i6.bv = high e ++ low e := by
        rw [← enc,join]
      change ((low e).setWidth 128 ||| i6.bv).toLEBytes ++ _ = _
      rw [bits,field_bytes,packed,e_post]
      exact (suffix xs.val i.val bound (fun x => Entry.le128 (LaneCodec.bits x))).symm
    · rename_i ge
      have endAt : i.val = xs.val.length := by scalar_tac
      simp only [spec_ok]
      rw [← rem,endAt,List.drop_length]
      exact ⟨rep,rfl⟩
  · exact ⟨by simp,s,stored,rfl,by simp⟩

end Ironwood.Verifier.Rust.Framing
