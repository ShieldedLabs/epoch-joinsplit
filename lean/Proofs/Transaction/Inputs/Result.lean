import Proofs.Transaction.Inputs.Commitment

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PoseidonProof RecoveryBlake2 PositionalPorts FieldAdd PackedAdder RecoveryJoinSplit KeyDerivation
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters openNote Point.add Point.scale poseidon sinsemillaHash

structure NullifierOperand (C : ChipCircuit) where
  site : ScalarSite
  sound : Global C fun W => let w := site.input.pinVal W site.side
    ∀ (nk rho psi : Base), natAt w 1 = nk.val → natAt w site.rho = rho.val →
      natAt (site.psi.group.pinVal W site.psi.invocation) site.psi.start = psi.val →
      natAt w site.z = (poseidon Orchard.parameters nk rho + psi).val

def verifyOperand {C : ChipCircuit} (s : ScalarSite) (cert : s.Spec C) (ix : Copies) :
    Option (NullifierOperand C) := do
  if h : copied C ix ⟨s.input,s.side,s.z⟩ s.result then
    return ⟨s,by
      intro pub W sat placed
      dsimp only
      intro nk rho psi a b c
      exact (congrArg BitVec.toNat (copied_sound sat h)).trans (cert sat placed nk rho psi a b c)⟩
  else none

structure OpenInputResult (w : Nat → Bool) (p : ReturnPins) (k : Keys) : Prop where
  valid : (inputNote w).toOpening.valid
  amountWord : amount w p.inputAmount = (inputNote w).value
  rho : natAt w p.rho = (inputNote w).rho.val
  cmx : natAt w p.inputCmx = (openInput Orchard.parameters k (inputNote w)).cmx.val
  nf : natAt w p.nf = (openInput Orchard.parameters k (inputNote w)).nf.val

  domain : TransferHash.noteLegal (inputNote w).toOpening (recipient k (inputNote w)) (inputNote w).rho

def RootInputResult (C : ChipCircuit) (g : RootGroups) (j : Fin 2) :=
  Global C fun W => OpenInputResult (g.input.pinVal W j.val) g.pins (fromWitness g W)

private theorem xRead {w pin p} (h : PointAt w pin p) : natAt w pin = p.extract.val := by
  cases p <;> exact h.reads.1

/-- Compose the four return buses of one input frame. Its variable-base child
must implement the scalar product on the very return bus it passes to the caller. -/
def verifyRootInput {C : ChipCircuit} (g : RootGroups) (j : Fin 2) (s : InputSource C)
    (n : Certified C) (ix : PortIndex) (mul : NullifierOperand C) (blind : Blind C)
    {copies : Copies} (flows : verifyRootFlows C copies g) (key : KeyDerivation.Result C g) :
    Option (PLift (s.variable → RootInputResult C g j)) := do
  let note ← verifyInputCommitment s n ix g.pins.inputCmx
  let t := mul.site
  if ok : startWord g.input j.val = startWord s.frame.parent.group s.frame.side ∧
      startWord t.input t.side = startWord g.input j.val ∧ startWord t.psi.group t.psi.invocation = startWord n.group n.inv ∧
      t.psi.start = n.psi ∧ t.rho = input.rho ∧ g.pins.rho = input.rho ∧ g.pins.inputAmount = input.value ∧
      startWord blind.group blind.inv = startWord g.input j.val ∧ blind.base = 3 ∧ blind.cm = g.pins.nf ∧
      blind.left = g.pins.inputCmx ∧ blind.scalarPin = t.z then
    return ⟨by
      intro var pub W sat placed
      let w := g.input.pinVal W j.val
      let k := fromWitness g W
      let i := inputNote w
      let cm := inputCommitment k i
      have ks := inputKeys flows key sat placed j
      have loc := note.down var sat placed
      dsimp only at loc
      obtain ⟨inputAddr,scalarAddr,psiAddr,ps,rh,rhoReturn,amountReturn,blindAddr,base,out,left,scalarPin⟩ := ok
      rw [← samePins inputAddr W] at loc
      have fields := loc k ks
      have z := mul.sound sat placed
      dsimp only at z
      change (∀ nk rho psi : Base, natAt (t.input.pinVal W t.side) 1 = nk.val →
        natAt (t.input.pinVal W t.side) t.rho = rho.val →
        natAt (t.psi.group.pinVal W t.psi.invocation) t.psi.start = psi.val →
        natAt (t.input.pinVal W t.side) t.z = (poseidon Orchard.parameters nk rho + psi).val) at z
      rw [samePins scalarAddr W,samePins psiAddr W,ps,rh] at z
      have computed := z k.nk i.rho cm.2 ks.nk fields.rho fields.randomness
      have add := blind.sound sat placed
      dsimp only at add
      rw [samePins blindAddr W,base,out,left,scalarPin,computed] at add
      have curve : cm.1.onCurve := openNoteCurve _ _ _
      have final := xRead (add cm.1 curve fields.commitment)
      refine ⟨fields.valid,?_,?_,xRead fields.commitment,final,fields.domain⟩
      · rw [amountReturn]; rfl
      · rw [rhoReturn]; exact fields.rho⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
