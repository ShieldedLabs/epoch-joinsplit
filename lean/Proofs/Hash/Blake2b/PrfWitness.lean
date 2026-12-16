import Proofs.Hash.Blake2b.Witness
import Proofs.Hash.Blake2b.Prf

/-! Honest packed compression assignments for every one- and two-block
personalized message used in Recovery. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder HashBased RecoveryJoinSplit.Blake2b

private def inputWords (v : Vector Word 8) (m : Vector Word 16) (n : Nat) (last : Bool) (i : Nat) : Word :=
  if i < 8 then v[i]! else if i < 24 then m[i-8]! else if i = 24 then BitVec.ofNat 64 n else flags last

private def pack (ws : Nat → Word) (p : Nat) : Bool :=
  if p = 0 then true else (ws ((p-1)/64)).getLsbD ((p-1)%64)

private theorem pack_word (ws : Nat → Word) {z : Pins} (ag : Agree 1665 (pack ws) z) {i : Nat} (hi : i < 26) :
    word z (input i) = ws i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [word,input,decode_bit _ _ hk,consecutive,parity,Bool.xor_false]
  rw [← ag _ (by omega)]
  simp [pack,show (1+64*i+k-1)/64 = i by omega,
    show (1+64*i+k-1)%64 = k by omega]

/-- The frame's actual 26 input words and its packed matrix assignment. -/
structure HonestBlock (chip : ChipDef) (z : Pins) (v : Vector Word 8) (m : Vector Word 16)
    (n : Nat) (last : Bool) : Prop where
  unit : z 0 = true
  holds : chip.body.LocalHolds z
  chain : cv z = v
  payload : message z = m
  count : word z (input 24) = BitVec.ofNat 64 n
  flag : word z (input 25) = flags last

private theorem makeBlock {chip : ChipDef} (h : check chip) (pad : padding chip.body)
    (v : Vector Word 8) (m : Vector Word 16) (n : Nat) (last : Bool) :
    ∃ z, HonestBlock chip z v m n last := by
  let ws := inputWords v m n last
  obtain ⟨z,ag,sat⟩ := complete h pad (pack ws) (by simp [pack])
  refine ⟨z,(ag 0 (by decide)).symm.trans (by simp [pack]),sat,?_,?_,?_,?_⟩
  · apply Vector.ext
    intro i hi
    simp only [cv,Vector.getElem_ofFn]
    simpa [ws,inputWords,hi,getElem!_pos v i hi] using pack_word ws ag (i := i) (by omega)
  · apply Vector.ext
    intro i hi
    simp only [message,Vector.getElem_ofFn]
    simpa [ws,inputWords,show ¬8+i < 8 by omega,show 8+i < 24 by omega,getElem!_pos m i hi] using
      pack_word ws ag (i := 8+i) (by omega)
  · simpa [ws,inputWords] using pack_word ws ag (i := 24) (by decide)
  · simpa [ws,inputWords] using pack_word ws ag (i := 25) (by decide)

attribute [local irreducible] check compress RecoveryJoinSplit.Blake2b.hash serialize block personalCV

theorem HonestBlock.output {chip z v m n last} (hb : HonestBlock chip z v m n last)
    (h : check chip) (small : n < 2^64) (k : Fin 512) :
    parity z (outputBit chip k) = wordsBit (compress v m n last) k.val := by
  have bit := sound h hb.holds hb.unit last hb.flag k
  rwa [hb.chain,hb.payload,hb.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at bit

/-- A full assignment for each required frame with the first digest wired
bit-for-bit to the second frame's chaining input for a two-block message. -/
inductive HashFrames (chip : ChipDef) (a : Array UInt8) (final : Pins) : Prop where
  | one (fits : a.size ≤ 128) (frame : HonestBlock chip final personalCV (block a 0) a.size true)
  | two (large : 128 < a.size) (first : Pins)
      (prefixFrame : HonestBlock chip first personalCV (block a 0) 128 false)
      (finalFrame : HonestBlock chip final (cv final) (block a 1) a.size true)
      (link : ∀ k : Fin 512, wordsBit (cv final) k.val = parity first (outputBit chip k))

theorem honestHash {chip : ChipDef} (checked : check chip) (pad : padding chip.body)
    (a : Array UInt8) (small : a.size ≤ 256) :
    ∃ z, HashFrames chip a z ∧ ∀ k : Fin 512,
      parity z (outputBit chip k) = byteBit (hash personal a).toArray k.val := by
  by_cases fits : a.size ≤ 128
  · obtain ⟨z,h⟩ := makeBlock checked pad personalCV (block a 0) a.size true
    refine ⟨z,.one fits h,fun k => ?_⟩
    rw [hashOne a fits,serializedBit]
    exact h.output checked (by omega) k
  · obtain ⟨u,first⟩ := makeBlock checked pad personalCV (block a 0) 128 false
    obtain ⟨z,final⟩ := makeBlock checked pad (compress personalCV (block a 0) 128 false) (block a 1) a.size true
    refine ⟨z,.two (by omega) u first (by rw [final.chain]; exact final) (fun k => ?_),fun k => ?_⟩
    · rw [final.chain,first.output checked (by decide)]
    · rw [hashTwo a (by omega) small,serializedBit]
      exact final.output checked (by omega) k

/-- For any seed and any supported tag/data combination, construct all
required compression frames and return the specification's full integer. -/
theorem honestExpandSeed {chip : ChipDef} (checked : check chip) (pad : padding chip.body)
    (seed : Bytes 32) (tag : UInt8) (data : Array UInt8) (small : data.size ≤ 223) :
    ∃ z, HashFrames chip (seed.toArray ++ #[tag] ++ data) z ∧
      (decode z (fun i => outputBit chip (Fin.ofNat 512 i)) 512).toNat =
        RecoveryJoinSplit.expandSeed seed tag data := by
  let a := seed.toArray ++ #[tag] ++ data
  obtain ⟨z,frames,result⟩ := honestHash checked pad a (by simp [a];omega)
  refine ⟨z,frames,?_⟩
  change _ = RecoveryJoinSplit.littleNat (hash personal a).toArray
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat,littleBit]
  by_cases hi : i < 512
  · rw [decode_bit _ _ hi]
    simpa [Fin.ofNat,Nat.mod_eq_of_lt hi] using result ⟨i,hi⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),byteBit,Array.getElem?_eq_none (by simp;omega)]
    simp

end Ironwood.R1CS.Circuit.RecoveryBlake2
