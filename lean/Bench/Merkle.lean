import Circuit.Recovery
import Circuit.Export

/-! Alternative Recovery JoinSplit kernels for comparing Merkle swap placement.
The existing layout certificate applies only to the default export. -/
open Ironwood.R1CS.Circuit
open Ironwood.R1CS.Circuit.BodyBuilder

namespace MerkleBench

def swapName := "swap256"
def fusedName := "blake3Merkle"

def swapChip := build swapName 0 do
  let x ← inputs 513
  let (l,r) ← swap x[512]! (Bus.slice x 0 256) (Bus.slice x 256 256)
  return l ++ r

def fusedChip := build fusedName 8 do
  let x ← inputs 897
  let (l,r) ← swap x[896]! (Bus.slice x 256 256) (Bus.slice x 512 256)
  Blake3.compressBody (Bus.slice x 0 256 ++ l ++ r ++ Bus.slice x 768 128) false

def hashArgs (context : String) (data : ArgBus) :=
  Blake3.compressArgs (Blake3.deriveKeyContext context) data 0 64
    (64 + Blake3.chunkStart + Blake3.chunkEnd + Blake3.rootFlag)

/-- Preserve the fixture's position-before-siblings byte order. Only the final
digest needs parent pins for the nonzero-value anchor check. -/
def path (fused : Bool) := build "jsPath" 0 do
  let b ← inputs (255+255+64+256)
  let pos ← priv JoinSplit.treeDepth
  let hash := if fused then fusedName else Blake3.compressName
  let leaf := Bus.extend (Bus.slice b 0 255) 256 ++ Bus.extend (Bus.slice b 255 255) 256
  let initial := hashArgs "Zcash Ironwood recovery leaf v1" (ArgBus.ofBus leaf)
  let mut node ← callArg hash (if fused then initial ++ ArgBus.const 0 1 else initial) 256
  for i in [:JoinSplit.treeDepth] do
    let pair := node ++ (← freePrivArg 256)
    let bit := ArgBus.ofBus #[pos[i]!]
    let args := hashArgs s!"Zcash Ironwood recovery interior node v1, level {i}"
    let next ← if fused then pure (args pair ++ bit) else do
      pure (args (← callArg swapName (pair ++ bit) 512))
    if i + 1 == JoinSplit.treeDepth then
      let root ← call hash next 256
      eqIf (← anyBit (Bus.slice b 510 64)) root (Bus.slice b 574 256)
    else
      node ← callArg hash next 256
  return #[]

def exportVariant (fused : Bool) : IO Unit := do
  let (lib, root) ← JoinSplit.recovery
  let extra := if fused then fusedChip else swapChip
  let defs := (lib.map fun d => if d.body.name == "jsPath" then path fused else d).push extra
  let layout := Compile.kernel (JoinSplit.reachable defs root #[]) (batchPorts := true)
  let file := if fused then "circuits/recovery-fused.iwk" else "circuits/recovery-separate.iwk"
  IO.FS.writeBinFile file (Export.encodeKernel layout)
  IO.println s!"{file}  copies={layout.scalarCopyEq}  ports={layout.circuit.ports.size}"

end MerkleBench

def main : IO Unit := do
  MerkleBench.exportVariant true
  MerkleBench.exportVariant false
