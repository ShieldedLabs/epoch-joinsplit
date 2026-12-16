import Proofs.Transaction.Root.Kernel
import Proofs.Transaction.Assembly.HashWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.Tuned
open RecoveryJoinSplit PositionalPorts TransferHash NoteInput

attribute [local irreducible] Orchard.parameters keys openNote openInput Statement.encode

/-- The sequential hash inequalities are necessary even for a malicious
assignment. The preimages here are calculated entirely from the extracted
opening, including the public nullifier used as the output rho. -/
theorem guarded {C : ChipCircuit} (c : Checked C) (bytes : HashBased.Bytes 200) (W : Witness C.numWords)
    (sat : C.Satisfies (Public.packFor c.placement.size bytes) W) :
    ∃ s t, TransferProof.decode c.groups bytes W = some (s,t) ∧ s.encode = bytes ∧
      transferRules Orchard.parameters s t ∧ ∀ q, Legal (Shape q) (preimage s t q) := by
  obtain ⟨s,t,decoded,encoded,valid⟩ := sound c bytes W sat
  refine ⟨s,t,decoded,encoded,valid,?_⟩
  have extracted : TransferProof.transfer c.groups W = t := by
    unfold TransferProof.decode at decoded
    cases h : Statement.decode bytes <;> rw [h] at decoded
    · contradiction
    · simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at decoded
      exact decoded.2
  subst t
  intro q
  cases q with
  | key => exact (c.key sat c.placement.packets).domain
  | input j => exact (c.inputs j sat c.placement.packets).domain
  | output j =>
    have typed : C.Satisfies (Public.packFor c.placement.size s.encode) W := encoded ▸ sat
    have rho : PoseidonProof.natAt (c.groups.output.pinVal W j.val) output.rho = (s.nullifier j).val := by
      apply readsOfBits
      intro k hk
      have link := verifiedFlow_sound c.root.flows typed (.outputRho j) (k:=k) hk
      exact link.symm.trans (Public.fieldBit c.placement.size s typed c.placement.packets c.root.published
        c.root.root c.root.rootActive .nullifier j ⟨k,hk⟩)
    exact ((c.outputs j sat c.placement.packets).2.2.2 _ rho).2

end Ironwood.R1CS.Circuit.JoinSplit.Tuned
