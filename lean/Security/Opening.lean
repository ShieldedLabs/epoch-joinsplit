import Spec.RecoveryJoinSplit
import Spec.Recovery.Orchard

/-! The typed protocol and the byte verifier require the same transfer
to open exactly the submitted 200 bytes. -/
namespace Ironwood.Security
open RecoveryJoinSplit

abbrev Public := HashBased.Bytes 200

def Opens (x : Public) (w : Transfer) :=
  ∃ s : Statement, s.encode = x ∧ opens Orchard.parameters s w

end Ironwood.Security
