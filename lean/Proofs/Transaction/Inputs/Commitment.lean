import Proofs.Transaction.Keys.InputKeys
import Proofs.Transaction.Outputs.Commitment
import Proofs.Transaction.Inputs.NullifierScalar

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PoseidonProof PositionalPorts PackedAdder RecoveryJoinSplit KeyDerivation
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters openNote sinsemillaHash Point.add Point.scale

structure InputSource (C : ChipCircuit) where
  frame : Inst C
  use : ChildUse
  variableUse : ChildUse
  operands : VariableBase.Result C variableUse.child variableUse.childIndex variableUse.definition.output →
    Global C fun W => InputSpec (frame.parent.group.pinVal W frame.side) (frame.note.group.pinVal W frame.index)

def InputSource.variable {C} (s : InputSource C) :=
  VariableBase.Result C s.variableUse.child s.variableUse.childIndex s.variableUse.definition.output

def inputNote (w : Nat → Bool) : InputNote :=
  ⟨inputOpening w,w 766,baseFromNat (natAt w input.rho)⟩

def recipient (keys : Keys) (i : InputNote) := i.gd.scale (RecoveryJoinSplit.scalar
  (if i.internal then keys.internalIvk else keys.externalIvk).val)

def inputCommitment (k : Keys) (i : InputNote) := openNote Orchard.parameters i.toOpening (recipient k i) i.rho

structure InputNoteResult (w z : Nat → Bool) (k : Keys) (cm psi : Nat) : Prop where
  valid : (inputNote w).toOpening.valid
  rho : natAt w input.rho = (inputNote w).rho.val
  commitment : PointAt w cm (inputCommitment k (inputNote w)).1
  randomness : natAt z psi = (inputCommitment k (inputNote w)).2.val

  domain : TransferHash.noteLegal (inputNote w).toOpening (recipient k (inputNote w)) (inputNote w).rho

/-- Resolve the note's contents and return copies in the input frame.
The isolated multiplier contract is the sole child premise left here. -/
def verifyInputCommitment {C : ChipCircuit} (s : InputSource C) (n : Certified C)
    (ix : RecoveryBlake2.PortIndex) (cm : Nat) :
    Option (PLift (s.variable → Global C fun W =>
      let w := s.frame.parent.group.pinVal W s.frame.side
      ∀ k : Keys, InputKeys k w → InputNoteResult w (n.group.pinVal W n.inv) k cm n.psi)) := do
  let a := {s.frame.call s.use with definition := n.chip}
  let g := s.frame.parent.group
  let (gate,sum) ← Canonical.locate g.body input.rho baseModulus
  if ok : a.check C ix = true ∧ 510 ≤ a.site.retBits ∧ a.site.retPin = cm ∧
      startWord s.frame.note.group s.frame.index = startWord n.group n.inv ∧
      s.frame.side < g.invocations ∧ Canonical.check g.body gate input.rho sum baseModulus = true then
    return ⟨by
      intro var pub W sat placed
      dsimp only
      intro k keys
      let w := g.pinVal W s.frame.side
      let i := inputNote w
      obtain ⟨link,width,start,addr,active,canonical⟩ := ok
      have bound := Canonical.sound (C.frameHolds_of_checkedPlacement placed sat s.frame.parent.member active)
        sat.1.2.2.1 (by decide) canonical
      have hr : natAt w input.rho = i.rho.val := (Nat.mod_eq_of_lt bound).symm
      obtain ⟨valid,data,rho,seed⟩ := s.operands var sat placed
      have pins := samePins addr W
      rw [pins] at data rho seed
      rw [keys.ivk] at data
      have fieldsOK : payload (n.group.pinVal W n.inv) = fields i.gd (recipient k i) i.value := data
      have rh := rho.trans hr
      have result := n.sound sat placed i.toOpening (recipient k i) i.rho fieldsOK rh seed
      refine ⟨valid,hr,?_,result.2,n.legal sat placed i.toOpening (recipient k i) i.rho fieldsOK rh seed⟩
      intro bit
      have ret := arithmeticReturn sat link (i := bit.val) (by have := bit.isLt; omega)
      rw [start,ChildUse.result,evalForm] at ret
      change w (cm+bit.val) = parity (s.frame.note.group.pinVal W s.frame.index) _ at ret
      rw [pins] at ret
      have b := n.output sat placed i.toOpening (recipient k i) i.rho fieldsOK rh seed ⟨bit.val,by have := bit.isLt; omega⟩
      change w (cm+bit.val) = PointFrame.coordBit (PointAddition.coordinates
        (openNote Orchard.parameters i.toOpening (recipient k i) i.rho).1) bit
      change w (cm+bit.val) = parity (n.group.pinVal W n.inv) (n.chip.output[bit.val]?.getD #[]).toList at ret
      exact ret.trans (by simpa only [dite_eq_left bit.isLt] using b)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
