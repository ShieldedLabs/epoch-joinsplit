import Review.Proof.Extract
import Checks

noncomputable section
namespace Review
open Ironwood Security Boundary Boundary.Reference Online
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 5000

theorem unpack_decoded {n} (g : R1CS.Circuit.JoinSplit.RootGroups) (x : Public)
    (w : R1CS.Witness n) (t : RecoveryJoinSplit.Transfer)
    (h : (R1CS.Circuit.JoinSplit.TransferProof.decode g x w).map Prod.snd = some t) :
    Payload.unpack (Output.read g w) = t := by
  rw [Output.decode]
  unfold R1CS.Circuit.JoinSplit.TransferProof.decode at h
  cases RecoveryJoinSplit.Statement.decode x <;> simp_all

end Review
