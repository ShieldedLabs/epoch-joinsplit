import Proofs.Transaction.Prf.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
open RecoveryJoinSplit RecoveryBlake2 PackedAdder
open RecoveryJoinSplit.Blake2b (compress)

private theorem wordsEq {a b : Vector Word 8} (eqn : ∀ k : Fin 512, wordsBit a k.val=wordsBit b k.val) : a=b := by
  apply Vector.ext;intro i hi
  apply BitVec.eq_of_getLsbD_eq;intro j hj
  have h := eqn ⟨64*i+j,by omega⟩
  simp only [wordsBit,show (64*i+j)/64=i by omega,show (64*i+j)%64=j by omega,getElem!_pos a i hi,
    getElem!_pos b i hi] at h
  exact h

attribute [local irreducible] compress block personalCV RecoveryJoinSplit.Blake2b.hash

/-- Read the full serialized, personalized 512-bit digest from the actual
last compression of the packed transfer, before reduction to p or q. -/
theorem Physical.digestBit {hash red s t u a z r} (p : Physical hash red (material s t u) u a z r)
    (checked : RecoveryBlake2.check hash) (k : Fin 512) :
    parity z (outputBit hash k)=(expandSeed (material s t u).seed (material s t u).tag (material s t u).data).testBit k.val := by
  let m := material s t u
  change Physical hash red m u a z r at p
  have limits : m.data.size≤223 ∧ (128<m.message.size ↔ u.two=true) := materialSize s t u
  have size : m.message.size≤256 := by simp only [Material.message,Array.size_append,Vector.size_toArray];have := limits.1;change _+1+m.data.size≤256;omega
  change _=(littleNat (RecoveryJoinSplit.Blake2b.hash personal m.message).toArray).testBit k.val
  rw [littleBit]
  by_cases two : u.two=true
  · rw [hashTwo _ (limits.2.mpr two) size,serializedBit]
    have chain : cv z=compress personalCV (block m.message 0) 128 false := wordsEq (fun j =>
      (p.chain two j).trans ((p.firstBlock two).output checked (by decide) j))
    change _=wordsBit (compress _ _ _ true) k.val
    rw [←chain]
    exact (p.lastBlock two).output checked (by omega) k
  · have short : m.message.size≤128 := le_of_not_gt (fun h => two (limits.2.mp h))
    rw [hashOne _ short,serializedBit]
    exact (p.onlyBlock (Bool.eq_false_iff.mpr two)).output checked (by omega) k

theorem Physical.remainderBit {hash red m u a z r} (p : Physical hash red m u a z r) (k : Fin 255) :
    r (771+k.val)=(reduced m u).testBit k.val := by
  rw [←p.remainder,Reduction.remainder,BitVec.testBit_toNat,decode_bit _ _ k.isLt]
  simp [consecutive,parity]

end Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
