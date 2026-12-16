import Proofs.Transaction.Prf.Digest

namespace Ironwood.R1CS.Circuit.JoinSplit
open RecoveryJoinSplit TransferPrf PositionalPorts

namespace NoteParent
def digest (m : Material) := expandSeed m.seed m.tag m.data

end NoteParent

namespace TransferInputs
def psi (t : Transfer) (j : Fin 2) := (openNote Orchard.parameters (t.inputs j).toOpening
  (NoteInput.recipient (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote) (t.inputs j).rho).2

def permutation (t : Transfer) (j : Fin 2) := poseidon Orchard.parameters (keys Orchard.parameters t.spendingKey).nk (t.inputs j).rho

namespace TransferAddition

def notePair (s : Statement) (t : Transfer) (j : Fin 4) : Point × Point :=
  let (o,pk,rho) := noteOperands s t j
  let h := sinsemillaHash Orchard.parameters Orchard.parameters.qNote (TransferHash.noteMessage o pk rho)
  (h,Orchard.parameters.noteBlinder.scale (RecoveryJoinSplit.scalar (NoteParent.digest (material s t (.randomness j)))))

def viewPair (s : Statement) (t : Transfer) (internal : Bool) : Point × Point :=
  let h := sinsemillaHash Orchard.parameters Orchard.parameters.qIvk (TransferHash.keyMessage (keys Orchard.parameters t.spendingKey))
  let r := NoteParent.digest (material s t (.key (if internal then 3 else 2)))
  (h,Orchard.parameters.ivkBlinder.scale (RecoveryJoinSplit.scalar r))

def nfPair (t : Transfer) (j : Fin 2) : Point × Point :=
  let i := t.inputs j
  let note := openNote Orchard.parameters i.toOpening (NoteInput.recipient (keys Orchard.parameters t.spendingKey) i.toInputNote) i.rho
  (note.1,Orchard.parameters.nullifierGenerator.scale (RecoveryJoinSplit.scalar (permutation t j+psi t j).val))

def squareBit (p : Point) (k : Nat) :=
  let x := (PointAddition.coordinates p).1
  (x*x).val.testBit k

def pointBit (p : Point) (k : Nat) :=
  PointFrame.coordBit (PointAddition.coordinates p) (Fin.ofNat 510 k)

end TransferAddition
end TransferInputs
end Ironwood.R1CS.Circuit.JoinSplit
