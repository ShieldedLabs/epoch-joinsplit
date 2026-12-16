import Proofs.Arithmetic.Reduction.Witness
import Proofs.Arithmetic.Reduction.Ports
import Proofs.Hash.Blake2b.PrfWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder HashBased

/-- Construct the local witnesses along the entire ExpandSeed computation,
including the digest-to-reducer copy for each of its 512 input bits. -/
theorem honestReducedExpandSeed {hash reducer : ChipDef} {p : Nat}
    (hashCheck : RecoveryBlake2.check hash) (pad : RecoveryBlake2.padding hash.body)
    (reduceCheck : Reduction.check reducer p) (lower : 2^254 ≤ p) (upper : p ≤ 2^255)
    (seed : Bytes 32) (tag : UInt8) (data : Array UInt8) (small : data.size ≤ 223) :
    ∃ final z, RecoveryBlake2.HashFrames hash (seed.toArray ++ #[tag] ++ data) final ∧
      reducer.body.LocalHolds z ∧ z 0 = true ∧
      (∀ k : Fin 512, z (1+k.val) = parity final (RecoveryBlake2.outputBit hash k)) ∧
      remainder z = RecoveryJoinSplit.expandSeed seed tag data % p := by
  obtain ⟨final,frames,digest⟩ := RecoveryBlake2.honestExpandSeed hashCheck pad seed tag data small
  let input := fun i => if i = 0 then true else parity final (RecoveryBlake2.outputBit hash (Fin.ofNat 512 (i-1)))
  have unit : input 0 = true := by simp [input]
  obtain ⟨z,keep,sat,_q,remEq⟩ := complete reduceCheck lower upper input unit
  have link (k : Fin 512) : input (1+k.val) = parity final (RecoveryBlake2.outputBit hash k) := by
    simp [input]
  refine ⟨final,z,frames,sat,(keep 0 (by decide)).symm.trans unit,fun k => (keep _ (by omega)).symm.trans (link k),?_⟩
  rw [remEq,← digest]
  apply congrArg (· % p)
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := link ⟨i,hi⟩
  simpa only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,Fin.ofNat, Nat.mod_eq_of_lt hi] using h

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
