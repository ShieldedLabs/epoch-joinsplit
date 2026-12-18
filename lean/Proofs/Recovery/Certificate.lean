import Proofs.Recovery.Opening
import Proofs.Transaction.Root.HashDomains
import Proofs.Compiler.Wiring.PackedPorts
import Proofs.Hash.Sinsemilla.Sequential.Chain

/-! Evidence established once for the compiled circuit, independently of
any public input or witness. See Check.lean for the executable entry point. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit
open RecoveryJoinSplit

/-- Each field is indexed by the same compiled circuit. The root supplies
placement, wiring and component proofs. The opening construction shares the
root groups and copy addresses used in the soundness proof. -/
structure Certificate (C : ChipCircuit) where
  root : Tuned.Checked C
  ranges : PackedPorts.fits C
  family : PositionalPorts.CachedDouble.Family C
  opening : Nonempty (OpeningConstruction C root.groups root.root.copies)

theorem Certificate.publicSize {C} (cert : Certificate C) : C.publicWords = 26 :=
  cert.root.placement.size

end Ironwood.Recovery
