import Rust.Absorption
import Boundary.Compression.EntryBytes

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

open Entry (le64 le128)

theorem word_bytes (a : BitVec 64) : a.toLEBytes = le64 a := by
  apply List.ext_getElem
  · simp [le64,BitVec.toLEBytes_length]
  intro i hi hj
  simp only [le64,List.getElem_ofFn]
  have len : i < 8 := by simpa [le64] using hj
  apply BitVec.eq_of_getLsbD_eq
  intro j hj'
  have ht := BitVec.toLEBytes_getElem_testBit a i j hi ⟨hj',by omega⟩
  simp only [Byte.testBit,BitVec.testBit_toNat] at ht
  rw [BitVec.getLsbD_extractLsb',ht,BitVec.getLsbD_eq_getElem (by omega),decide_eq_true hj',Bool.true_and]

def publicData (xs : List U64) := xs.flatMap fun x => Entry.le64 x.bv

theorem public_loop {s : State} {c : ChainedChannel} (stored : Stored s c) (ws : Slice U64) :
    channel.ChainedChannel.from_public_loop (keyOracle f) ws s.calls c 0#usize ⦃ p =>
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

theorem field_bytes (a b : BitVec 64) :
    (b ++ a).toLEBytes = le128 (b ++ a) := by
  rw [Entry.pair]
  apply List.ext_getElem
  · simp [le64,BitVec.toLEBytes_length]
  intro i hi hj
  have len : i < 16 := by simpa [le64] using hj
  apply BitVec.eq_of_getLsbD_eq
  intro j hj'
  have ht := BitVec.toLEBytes_getElem_testBit (b ++ a) i j hi ⟨hj',by omega⟩
  simp only [Byte.testBit,BitVec.testBit_toNat] at ht
  rw [ht,← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append]
  by_cases h : i < 8
  · rw [List.getElem_append_left (by simpa [le64])]
    simp only [le64,List.getElem_ofFn,
      BitVec.getLsbD_extractLsb',ite_eq_left (by omega : 8*i+j < 64),decide_eq_true hj',Bool.true_and]
  · rw [List.getElem_append_right (by simp [le64]; omega)]
    simp only [le64,List.getElem_ofFn,BitVec.getLsbD_extractLsb',ite_eq_right (by omega : ¬8*i+j < 64),decide_eq_true hj',Bool.true_and]
    simp only [List.length_ofFn,show 8*(i-8)+j = 8*i+j-64 by omega]

def low (x : F128) := (LaneCodec.bits x).extractLsb' 0 64
def high (x : F128) := (LaneCodec.bits x).extractLsb' 64 64

theorem packed (x : F128) : high x ++ low x = LaneCodec.bits x :=
  BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)

theorem lo_eq (x : F128) : F128.lo x = ok ⟨low x⟩ := by
  simp [F128.lo, F128.to_neon, core.core_arch.arm_shared.neon.generated.vgetq_lane_p64]
  rfl
theorem hi_eq (x : F128) : F128.hi x = ok ⟨high x⟩ := by
  simp [F128.hi, F128.to_neon, core.core_arch.arm_shared.neon.generated.vgetq_lane_p64]
  rfl

theorem join (a b : BitVec 64) :
    (a.setWidth 128 ||| (b.setWidth 128 <<< 64)) = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or,BitVec.getLsbD_append,BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64
  · simp [BitVec.getLsbD_setWidth,hi,h]
  · simp [hi,h,show 64 ≤ i by omega,show i-64 < 128 by omega]

theorem fields_loop {s : State} {c : ChainedChannel} (stored : Stored s c) (xs : Slice F128) :
    channel.ChainedChannel.absorb_fields (keyOracle f) c xs s.calls ⦃ p =>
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
      simp only [lo_eq,hi_eq,lift]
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
