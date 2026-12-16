import Proofs.Hash.Blake3.Aligned
import Proofs.Transaction.Public.Bytes
import Proofs.Transaction.Public.Digest
import Spec.Recovery.Primitives

/-! Both the Recovery JoinSplit leaf and every interior node use one full
DERIVE_KEY_MATERIAL block. Relate its 256 aligned output pins to the byte-level
tree hash for every 64-byte message. -/
namespace Ironwood.R1CS.Circuit.JoinSplit
open HashBased HashBased.BLAKE3 HashBased.BLAKE3.Pins Epoch.Certified.DirectHash

def treeKey (ctx : String) : CV := keyCV (hashValue iv 32 ctx.toUTF8.data)

attribute [local irreducible] compressValue

theorem deriveKey_block (ctx : String) (msg : Bytes 64) :
    RecoveryJoinSplit.deriveKey ctx msg.toArray =
      digestBytes (compressValue (treeKey ctx) (blockWords msg.toArray 0) 0 64 75) := by
  unfold RecoveryJoinSplit.deriveKey
  rw [single_chunk _ _ _ (by simp)]
  have start : blockWords msg.toArray 0 = fun j => readWord msg.toArray (4*j.val) := by
    funext j; simp [blockWords]
  rw [start]
  simp [chunk, List.range'_succ, treeKey, keyCV]

/-- Decode the compression frame's 512 physical message bits in byte order. -/
def messageBytes (w : Nat → Bool) : Bytes 64 := Epoch.Certified.Action.readBytes w 257 64

attribute [local irreducible] HashBased.Relations.lane Epoch.Certified.Action.readBytes readWord

set_option maxHeartbeats 500000 in
theorem messageBytes_words (w : Nat → Bool) :
    stateWords w message = blockWords (messageBytes w).toArray 0 := by
  funext j
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hj := j.isLt
  let b : Fin 64 := ⟨4*j.val+k/8,by omega⟩
  let t : Fin 8 := ⟨k%8,by omega⟩
  have byte := Epoch.Certified.Action.byteBit w 257 64 b t
  have left : (stateWords w message j).getLsbD k = w (257+32*j.val+k) := by
    simp [stateWords,message,Vector.get,word_bit _ _ _ hk,pins,eval,Fin.cast]
  rw [left]
  simp only [blockWords, Nat.zero_add]
  rw [readWord_bit _ _ _ hk, Array.getElem?_eq_getElem (by simpa only [Vector.size_toArray] using b.isLt)]
  have addr : 257+32*j.val+k = 257+8*b.val+t.val := by dsimp [b,t]; omega
  rw [addr]
  unfold HashBased.Relations.lane at byte
  simp only [messageBytes, Option.getD_some, Vector.getElem_toArray]
  exact byte.symm

/-- The port premises describe the actual compression frame interface in word
order (key, block, counter halves, length and flags). Its intermediate witness
values are arbitrary. -/
theorem treeHash_output {body : ChipBody} {w : Nat → Bool}
    (checked : Blake3.Aligned.check body) (sat : body.LocalHolds w) (unit : w 0 = true)
    (ctx : String) (msg : Bytes 64)
    (key : cvWords w = (treeKey ctx).get)
    (block : stateWords w message = blockWords msg.toArray 0)
    (lo : metaWord w 0 = 0) (hi : metaWord w 1 = 0)
    (len : metaWord w 2 = 64) (flags : metaWord w 3 = 75) (p : Fin 256) :
    w (Blake3.Aligned.outputPin p) =
      ((RecoveryJoinSplit.deriveKey ctx msg.toArray).toArray[p.val/8]?.getD 0).toNat.testBit (p.val%8) := by
  let cv := compressValue (treeKey ctx) (blockWords msg.toArray 0) 0 64 75
  have bytes := congrArg (fun l : List Bool => l[p.val]?.getD false) (digestBits cv)
  have idx := p.isLt
  simp only [bits, wordsBits, List.getElem?_ofFn, idx, ↓reduceDIte, Option.getD_some] at bytes
  rw [deriveKey_block]
  rw [Blake3.Aligned.sound checked sat unit p,key,block,lo,hi,len,flags]
  change _ = ((digestBytes cv).toArray[p.val/8]?.getD 0).toNat.testBit (p.val%8)
  rw [bytes]
  unfold cv
  rw [compressValue_correct]
  rfl

end Ironwood.R1CS.Circuit.JoinSplit
