import Proofs.Transaction.Notes.PrfCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteParent
open HashBased RecoveryJoinSplit TransferPrf RecoveryBlake2 PackedAdder PoseidonProof

private theorem natAtOfBits {w : Nat → Bool} {a : Nat} (b : Base)
    (bits : ∀ k : Fin 255, w (a+k.val)=b.val.testBit k.val) : natAt w a=b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases small : k<255
  · rw [natAt,Canonical.value,BitVec.testBit_toNat,decode_bit _ _ small]
    simpa [consecutive,parity] using bits ⟨k,small⟩
  · rw [natAt,BitVec.testBit_toNat,BitVec.getLsbD_of_ge _ _ (by omega),Nat.testBit_lt_two_pow]
    exact b.isLt.trans_le (le_trans (by decide : baseModulus≤2^255) (Nat.pow_le_pow_right (by decide) (by omega)))

attribute [local irreducible] noteOperands openNote Orchard.parameters keys expandSeed

/-- The hash and the long expansion read exactly the same fields, rho and psi. -/
theorem Values.hashOperands {cm s t j w} (v : Values cm s t j w) :
    let (o,pk,rho) := noteOperands s t j
    NoteInput.payload w = NoteInput.fields o.gd pk o.value ∧
    natAt w 577 = rho.val ∧ natAt w 1601 = (baseFromNat (expandSeed o.seed 9 (le 32 rho.val).toArray)).val := by
  let operands := noteOperands s t j
  let o := operands.1
  let pk := operands.2.1
  let rho := operands.2.2
  let psi := baseFromNat (expandSeed o.seed 9 (le 32 rho.val).toArray)
  have fields : NoteInput.payload w=NoteInput.fields o.gd pk o.value := by
    apply Path.bytesEq;intro k hk
    rw [NoteInput.payload,Path.readBit _ _ _ _ hk]
    exact v 0 k (by exact hk)
  have r : natAt w 577=rho.val := natAtOfBits rho (fun k => v 1 k.val k.isLt)
  have ps : natAt w 1601=psi.val := by
    apply natAtOfBits psi
    intro k
    have val := v 4 k.val k.isLt
    change w (1601+k.val)=(reduced (material s t (.psi j)) (.psi j)).testBit k.val at val
    exact val
  exact ⟨fields,r,ps⟩

/-- Rebuild the byte array seen by each real note PRF from its caller pins,
including the padded field encodings in the second expansion. -/
theorem Values.record {C : ChipCircuit} {W : Witness C.numWords} {note cm s t j} (v : Values cm s t j (note.pinVal W j.val))
    (random : Bool) : (noteRecord note j.val 1601 random).bytes W=(material s t (noteUse j random)).message := by
  let w := note.pinVal W j.val
  let operands := noteOperands s t j
  let o := operands.1
  let rho := operands.2.2
  let psi := baseFromNat (expandSeed o.seed 9 (le 32 rho.val).toArray)
  have key : NoteInput.seed w=o.seed := by
    apply Path.bytesEq;intro k hk
    rw [NoteInput.seed,Path.readBit _ _ _ _ hk]
    exact v 2 k (by exact hk)
  obtain ⟨fields,r,ps⟩ := v.hashOperands
  let record := noteRecord note j.val 1601 random
  change (PrfExport.seedBytes record W).toArray ++ #[record.tag] ++ (PrfExport.dataBytes record W).toArray=_
  have seed := (NoteInput.recordSeed W note j.val 1601 random).trans key
  rw [show PrfExport.seedBytes record W=o.seed from seed]
  cases random with
  | false =>
    rw [show PrfExport.dataBytes (noteRecord note j.val 1601 false) W = le 32 rho.val from
      NoteInput.psiData W note j.val 1601 rho r]
    rfl
  | true =>
    rw [show PrfExport.dataBytes (noteRecord note j.val 1601 true) W =
      NoteInput.payload w ++ le 32 rho.val ++ le 32 psi.val from NoteInput.rcmData W note j.val 1601 rho psi r ps,fields]
    rfl

end Ironwood.R1CS.Circuit.JoinSplit.NoteParent
