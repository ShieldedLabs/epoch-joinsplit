import Proofs.Transaction.Inputs.Commitment

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open RecoveryJoinSplit

namespace TransferHash

def preimage (s : Statement) (t : Transfer) : TransferHash → List Bool
  | .key => keyMessage (keys Orchard.parameters t.spendingKey)
  | .input j =>
    let i := t.inputs j
    noteMessage i.toOpening (NoteInput.recipient (keys Orchard.parameters t.spendingKey) i.toInputNote) i.rho
  | .output j => noteMessage (t.outputs j).toOpening (t.outputs j).pk (s.nullifier j)

attribute [local irreducible] Orchard.parameters keys expandSeed openInput

theorem size (s : Statement) (t : Transfer) (q : TransferHash) (ak nk psi) :
    (preimage s t q).length=(site ak nk psi q).width := by
  cases q <;> simp [preimage,keyMessage,noteMessage,bits,site,Message.width]

/-- Under an opening, each output note includes the nullifier computed from
its corresponding input. This is the rho used by the independent relation. -/
theorem outputPreimage {s : Statement} {t : Transfer} (h : transferRules Orchard.parameters s t) (j : Fin 2) :
    preimage s t (.output j)=noteMessage (t.outputs j).toOpening (t.outputs j).pk
      (openInput Orchard.parameters (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote).nf := by
  change noteMessage _ _ (s.nullifier j)=_
  rw [(h.2.2 j).2.2.2.1]

end TransferHash
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
