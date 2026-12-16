import Proofs.Hash.Blake3.FrameWitness
import Proofs.Transaction.Membership.Correctness

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased HashBased.BLAKE3 HashBased.BLAKE3.Pins
attribute [local irreducible] treeKey

private def metadata : Nat → BitVec 32
  | 2 => 64
  | 3 => 75
  | _ => 0

def hashInputs (ctx : String) (msg : Bytes 64) (p : Nat) : Bool :=
  if p=0 then true else if p<257 then
    ((treeKey ctx).get (Fin.ofNat 8 ((p-1)/32))).getLsbD ((p-1)%32)
  else if p<769 then byteBitAt msg (p-257)
  else (metadata ((p-769)/32)).getLsbD ((p-769)%32)

private theorem readAt {w : Nat → Bool} {addr : Nat} {v : BitVec 32} (pos : 0<addr)
    (bits : ∀ k<32, w (addr+k)=v.getLsbD k) : word w (pins addr)=v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [word_bit _ _ _ hk]
  simp only [pins,Vector.getElem_ofFn,eval,ite_eq_right (show addr+k≠0 by omega),Bool.xor_false,bits k hk]

structure PackedTreeHash (d : ChipDef) (ctx : String) (msg : Bytes 64) where
  values : Nat → Bool
  unit : values 0=true
  inputs : Reduction.Agree 897 (hashInputs ctx msg) values
  message : messageBytes values=msg
  holds : d.body.LocalHolds values
  digest : ∀ k : Fin 256, values (Blake3.Aligned.outputPin k)=byteBitAt (RecoveryJoinSplit.deriveKey ctx msg.toArray) k.val

/-- Construct a complete aligned compression frame for a given tree domain
and 64-byte payload, including the fixed counters, length and flags. -/
theorem hashComplete {d : ChipDef} (abi : Blake3.Aligned.checkChip d) (gates : Blake3.Aligned.checkWitness d.body)
    (ctx : String) (msg : Bytes 64) : Nonempty (PackedTreeHash d ctx msg) := by
  let src := hashInputs ctx msg
  obtain ⟨v,keep,sat,_⟩ := Blake3.Aligned.complete abi gates src rfl
  have unit : v 0=true := (keep 0 (by decide)).symm
  have block : messageBytes v=msg := by
    apply bytesEq
    intro k hk
    rw [messageBytes,readBit _ 257 64 k hk,←keep _ (by omega)]
    simp [src,hashInputs,show ¬257+k<257 by omega,show 257+k<769 by omega]
  have key : cvWords v=(treeKey ctx).get := by
    funext j
    apply readAt (by omega)
    intro k hk
    rw [←keep _ (by omega)]
    have small : 1+32*j.val+k<257 := by omega
    have off : 1+32*j.val+k-1=k+32*j.val := by omega
    simp only [src,hashInputs,ite_eq_right (show 1+32*j.val+k≠0 by omega),ite_eq_left small,off,
      Nat.add_mul_div_left _ _ (by decide : 0<32),Nat.div_eq_of_lt hk,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,Fin.ofNat_val_eq_self]
  have md (j : Fin 4) : metaWord v j.val=metadata j.val := by
    apply readAt (by omega)
    intro k hk
    rw [←keep _ (by omega)]
    have off : 769+32*j.val+k-769=k+32*j.val := by omega
    simp only [src,hashInputs,ite_eq_right (show 769+32*j.val+k≠0 by omega),
      ite_eq_right (show ¬769+32*j.val+k<257 by omega),ite_eq_right (show ¬769+32*j.val+k<769 by omega),off,
      Nat.add_mul_div_left _ _ (by decide : 0<32),Nat.div_eq_of_lt hk,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  have ok := ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp abi).1).1)).1)
  exact ⟨⟨v,unit,keep,block,sat,treeHash_output ok sat unit ctx msg key
    (block ▸ messageBytes_words v) (md 0) (md 1) (md 2) (md 3)⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.Path
