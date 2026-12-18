import Circuit.JoinSplit
import Circuit.Compile

namespace Ironwood.R1CS.Circuit.JoinSplit

/-- File written by the exporter and verified by the standalone checker. -/
def recoveryPath : System.FilePath := "circuits/recovery.iwk"

/-- Single compilation path shared by the exporter and the certificate checker. -/
def compiledRecovery : IO CircuitLayout := do
  let (lib, root) ← recovery
  let defs := reachable lib root #[]
  return Compile.kernel defs (batchPorts := true)

end Ironwood.R1CS.Circuit.JoinSplit
