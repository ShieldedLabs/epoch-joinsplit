import Proofs.Compiler.Witness.Assembly
import Proofs.Transaction.TransferExport

/-! Placement and extraction for the whole transaction. Root witness
construction is separate in Transaction/Assembly/Root.lean. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Tuned
open CompiledWitness RecoveryJoinSplit

/-- Static premises of packed assembly, including the copy domain capacity. -/
structure Placement (C : ChipCircuit) : Prop where
  size : C.publicWords = 26
  words : checkWords C.numWords C.publicWords C.groups.toList
  packets : checkFramePlacement C.numPackets 0 C.groups.toList
  pins : ∀ g∈C.groups.toList, g.body.checkPinBounds
  ports : C.ports.size ≤ C.numPorts

def placement? (C : ChipCircuit) : Option (PLift (Placement C)) := do
  if h : C.publicWords = 26 ∧ checkWords C.numWords C.publicWords C.groups.toList ∧
      checkFramePlacement C.numPackets 0 C.groups.toList ∧ C.groups.toList.all (·.body.checkPinBounds) ∧
      C.ports.size ≤ C.numPorts then
    return ⟨h.1,h.2.1,h.2.2.1,List.all_eq_true.mp h.2.2.2.1,h.2.2.2.2⟩
  else none

attribute [local irreducible] keys Orchard.parameters Statement.encode

/-- The executable returns this dependent result only after checking the
layout, root and both transfer branches. -/
structure Checked (C : ChipCircuit) where
  placement : Placement C
  groups : RootGroups
  root : TransferProof.RootFacts C groups
  key : KeyDerivation.Result C groups
  inputs : ∀ j, NoteInput.RootInputResult C groups j
  outputs : ∀ j : Fin 2, NoteInput.OutputResult C groups.output j.val groups.pins.outputCmx groups.pins.outputAmount

theorem sound {C : ChipCircuit} (c : Checked C) (bytes : HashBased.Bytes 200) (W : Witness C.numWords)
    (sat : C.Satisfies (Public.packFor c.placement.size bytes) W) :
    ∃ s t, TransferProof.decode c.groups bytes W = some (s,t) ∧ s.encode = bytes ∧
      transferRules Orchard.parameters s t :=
  TransferProof.correct c.root c.key c.inputs c.outputs bytes W sat

theorem conservation {C : ChipCircuit} (c : Checked C) {s : Statement} {W : Witness C.numWords}
    (sat : C.Satisfies (Public.packFor c.placement.size s.encode) W) :
    let g := c.groups
    let old := fun j => balanceInput (g.input.pinVal W j) g.pins.inputAmount
    let fresh := fun j => balanceInput (g.output.pinVal W j) g.pins.outputAmount
    ((old 0).toNat : Int) + (old 1).toNat = ((fresh 0).toNat : Int) + (fresh 1).toNat + s.net.toInt := by
  have eqn := recoveryValues_balance c.placement.packets c.root.flows c.root.balance c.root.balanceMember
    c.root.balanceActive (by rw [c.placement.size]; decide) sat
  rw [Public.netWord] at eqn
  exact eqn

end Ironwood.R1CS.Circuit.JoinSplit.Tuned
