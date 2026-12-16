import Circuit.Blake3
import Circuit.Export

open Ironwood.R1CS.Circuit
open Ironwood.R1CS.Circuit.BodyBuilder

private def mul : ChipDef := build "mul" 3 do
  let xy ← inputs 2
  return #[← product xy[0]! xy[1]!]

private def root : ChipDef := build "root" 0 do
  let expected ← inputs 1
  let xy ← priv 2
  let result ← call "mul" (ArgBus.ofBus xy) 1
  assertEq result expected
  return #[]

-- Keep this independent of Recovery JoinSplit so wire tests run without curve tables.
private def and64 : ChipDef := build "and64" 3 do
  let xy ← inputs 128
  let mut z := #[]
  for i in [:64] do
    z := z.push (← product xy[i]! xy[64+i]!)
  for _ in [:3] do
    z ← materialize z
  return z

private def batch : ChipDef := build "batch" 2 do
  let expected ← inputs 64
  let xy ← priv 128
  for _ in [:64] do
    let result ← call "and64" (ArgBus.ofBus xy) 64
    assertEq result expected
  return #[]

def main : IO Unit := do
  let compiled := Compile.kernel #[root, mul]
  IO.FS.writeBinFile "tests/fixtures/product.iwk" (Export.encodeKernel compiled)
  let proof := Compile.kernel #[batch, and64]
  IO.FS.writeBinFile "tests/fixtures/batch.iwk" (Export.encodeKernel proof)

  -- The bridge starts here at an arbitrary post-inner chaining value. Two
  -- independent compressions isolate u from the batch after X and Y.
  let seed := Array.ofFn fun (i : Fin 8) => i.val.toUInt32
  let (cv, first) := Blake3.compressXofU32 seed (Array.replicate 16 0) 0 64 24
  let xy := Array.ofFn fun (i : Fin 8) => i.val.toUInt32 + 8
  let (last, mix) := Blake3.compressXofU32 cv (xy ++ Array.replicate 8 0) 0 64 24
  let vector := first.extract 0 4 ++ mix ++ last
  IO.FS.writeFile "tests/fixtures/bridge.txt" (String.intercalate "\n" (vector.toList.map toString) ++ "\n")
