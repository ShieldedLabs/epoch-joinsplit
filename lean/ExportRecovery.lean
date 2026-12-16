import Circuit.Recovery
import Circuit.Export

open Ironwood.R1CS.Circuit

def main : IO Unit := do
  let layout ← JoinSplit.compiledRecovery
  IO.FS.writeBinFile "circuits/recovery.iwk" (Export.encodeKernel layout)
