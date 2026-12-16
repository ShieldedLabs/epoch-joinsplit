import Proofs.Transaction.Root.FlowValues
import Proofs.Transaction.Notes.PrivatePointData

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof PositionalPorts PointFrame PointSelectors PackedAdder Reduction

attribute [local irreducible] Orchard.parameters keys openNote

theorem psiRead {pins t j w} (a : InputValues pins t j w) : Reads w (pins.inputCmx+510) (psi t j) := by
  apply readsOfBits
  intro k hk
  change w (pins.inputCmx+510+k)=(psi t j).val.testBit k
  have bit := a 8 (510+k) (by change 510+k<765;omega)
  change w (pins.inputCmx+(510+k))=noteReturn _ (510+k) at bit
  simpa only [psi,←Nat.add_assoc,noteReturn,ite_eq_right (by omega : ¬510+k<510),Nat.add_sub_cancel_left] using bit

theorem selectViewing {b : ChipBody} (checks : wordMux b 2307 [766] 256 511 4673) {p t j w}
    (a : InputValues p t j w) : ∀ k<255, HoldsAt b w (2307+k) := by
  intro k hk
  have e := List.all_eq_true.mp checks k (List.mem_range.mpr hk)
  apply (gateAt_iff e w).mpr
  have key0 := keyInput a 1 ⟨k,hk⟩
  have key1 := keyInput a 2 ⟨k,hk⟩
  change w (256+k)=(keys Orchard.parameters t.spendingKey).externalIvk.val.testBit k at key0
  change w (511+k)=(keys Orchard.parameters t.spendingKey).internalIvk.val.testBit k at key1
  have scope : w 766=(t.inputs j).internal := a 1 0 (by exact Nat.zero_lt_one)
  have iv := a 6 k hk
  change w (4673+k)=(if (t.inputs j).internal then (keys Orchard.parameters t.spendingKey).internalIvk
    else (keys Orchard.parameters t.spendingKey).externalIvk).val.testBit k at iv
  change (parity w [766] && parity w ([256+k]++[511+k]))=parity w ([4673+k]++[256+k])
  simp only [List.cons_append,List.nil_append,parity,Bool.xor_false,scope,key0,key1,iv]
  cases (t.inputs j).internal <;> simp [Bool.xor_comm]

theorem rhoRead {p t j w} (a : InputValues p t j w) : Reads w 4161 (t.inputs j).rho :=
  readsOfBits (fun k hk => a 5 k (by change k<256;omega))

theorem rhoHigh {p t j w} (a : InputValues p t j w) : w 4416=false := by
  have bit := a 5 255 (by change 255<256;decide)
  change w 4416=(t.inputs j).rho.val.testBit 255 at bit
  exact bit.trans (Nat.testBit_lt_two_pow ((t.inputs j).rho.isLt.trans (by decide)))

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
