import Proofs.Transaction.Public.Packing
import Proofs.Transaction.Notes.Caller
import Proofs.Transaction.Notes.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PackedAdder PoseidonProof PositionalPorts RecoveryBlake2 RecoveryJoinSplit
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters openNote

structure OutputSource (C : ChipCircuit) where
  frame : Inst C
  use : ChildUse
  operands : Global C fun W =>
    OutputSpec (frame.parent.group.pinVal W frame.side) (frame.note.group.pinVal W frame.index)

/-- The root consumes the output frame's cmx and value. Its rho is supplied by
the corresponding input nullifier. -/
def OutputResult (C : ChipCircuit) (g : ChipGroup) (inv cmx value : Nat) :=
  Global C fun W => let w := g.pinVal W inv
    (outputNote w).toOpening.valid ∧ (outputNote w).pk.onCurve ∧
    amount w value = (outputNote w).value ∧ ∀ rho : Base, natAt w output.rho = rho.val →
      natAt w cmx = (outputCommitment Orchard.parameters (outputNote w) rho).val ∧
        TransferHash.noteLegal (outputNote w).toOpening (outputNote w).pk rho

private theorem extractX (p : Point) : (PointAddition.coordinates p).1 = p.extract := by
  cases p <;> rfl

def verifyOutputResult {C : ChipCircuit} (s : OutputSource C) (n : Certified C)
    (ix : PortIndex) (cmx value : Nat) :
    Option (PLift (OutputResult C s.frame.parent.group s.frame.side cmx value)) := do
  let call := {s.frame.call s.use with definition := n.chip}
  if ok : call.check C ix = true ∧ 255 ≤ call.site.retBits ∧
      call.site.retPin = cmx ∧ value = output.value ∧
      startWord s.frame.note.group s.frame.index = startWord n.group n.inv then
    return ⟨by
      intro pub W sat layout
      let w := s.frame.parent.group.pinVal W s.frame.side
      have source := s.operands sat layout
      obtain ⟨link,bound,pin,valPin,address⟩ := ok
      refine ⟨source.diversifier,source.recipient,?_,?_⟩
      · rw [valPin]; rfl
      intro rho hr
      have eqw := samePins address W
      have data := source.fields
      have rh := source.rho.trans hr
      have key := source.seed
      rw [eqw] at data rh key
      let out := outputNote w
      let cm := (openNote Orchard.parameters out.toOpening out.pk rho).1
      have bits (k : Nat) (hk : k<255) : w (cmx+k) = cm.extract.val.testBit k := by
        have narrow : k<510 := by omega
        have b := n.output sat layout out.toOpening out.pk rho data rh key ⟨k,by omega⟩
        change _ = (if h : k<510 then PointFrame.coordBit (PointAddition.coordinates cm) ⟨k,h⟩ else _) at b
        rw [dite_eq_left narrow,PointFrame.coordBit,ite_eq_left hk,extractX] at b
        have ret := arithmeticReturn sat link (i := k) (by omega)
        rw [pin,ChildUse.result,evalForm] at ret
        change w (cmx+k) = parity (s.frame.note.group.pinVal W s.frame.index) _ at ret
        rw [eqw] at ret
        exact ret.trans b
      refine ⟨?_,n.legal sat layout out.toOpening out.pk rho data rh key⟩
      change natAt w cmx = cm.extract.val
      exact readsOfBits (fun k hk => bits k hk)⟩
  else none

def verifyRootOutput {C : ChipCircuit} (s : OutputSource C) (n : Certified C) (ix : PortIndex)
    (g : RootGroups) (j : Fin 2) :
    Option (PLift (OutputResult C g.output j.val g.pins.outputCmx g.pins.outputAmount)) := do
  let proof ← verifyOutputResult s n ix g.pins.outputCmx g.pins.outputAmount
  if h : startWord s.frame.parent.group s.frame.side = startWord g.output j.val then
    return ⟨by
      intro pub W sat placed
      have v := proof.down sat placed
      dsimp only at v ⊢
      rwa [samePins h W] at v⟩
  else none

/-- Each output recovered from the packed witness opens the published
commitment coordinate with the corresponding published nullifier as rho. -/
theorem publishedOutput {C : ChipCircuit} {g : RootGroups} {copy : Copies} (size : C.publicWords = 26)
    (s : Statement) {W : Witness C.numWords} (sat : C.Satisfies (Public.packFor size s.encode) W)
    (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    (flows : verifyRootFlows C copy g) (pubs : checkPublished C copy g)
    (root : g.root ∈ C.groups.toList) (active : 0 < g.root.invocations) (j : Fin 2)
    (frame : OutputResult C g.output j.val g.pins.outputCmx g.pins.outputAmount) :
    let w := g.output.pinVal W j.val
    (outputNote w).toOpening.valid ∧ (outputNote w).pk.onCurve ∧
    amount w g.pins.outputAmount = (outputNote w).value ∧
    outputCommitment Orchard.parameters (outputNote w) (s.nullifier j) = s.commitmentX j := by
  let w := g.output.pinVal W j.val
  obtain ⟨gd,pk,amount,cm⟩ := frame sat placed
  refine ⟨gd,pk,amount,?_⟩
  have rho : natAt w output.rho = (s.nullifier j).val := by
    apply readsOfBits
    intro k hk
    have link := verifiedFlow_sound flows sat (.outputRho j) (k := k) hk
    exact link.symm.trans (Public.fieldBit size s sat placed pubs root active .nullifier j ⟨k,hk⟩)
  have coord : natAt w g.pins.outputCmx = (s.commitmentX j).val :=
    readsOfBits (fun k hk => Public.fieldBit size s sat placed pubs root active .commitment j ⟨k,hk⟩)
  exact Fin.ext ((cm _ rho).1.symm.trans coord)

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
