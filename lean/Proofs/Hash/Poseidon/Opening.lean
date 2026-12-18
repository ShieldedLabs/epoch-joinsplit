import Proofs.Hash.Poseidon.Round.Final
import Proofs.Transaction.Assembly.OpeningTransport

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryJoinSplit TransferInputs TransferPrf RecoveryBlake2

def nullifierInputs (t : Transfer) (side : Fin 2) : F×F :=
  ((keys Orchard.parameters t.spendingKey).nk,(t.inputs side).rho)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
