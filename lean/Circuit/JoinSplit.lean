import Circuit.JoinSplit.Poseidon
import Circuit.PastaResidues
import Circuit.Blake2

namespace Ironwood.R1CS.Circuit.JoinSplit
open BodyBuilder

private def reprBase (b : Bus) := Bus.extend b 256
private def baseFromDigest (digest : Bus) : BuildM BaseValue := do
  return ⟨← invoke "jsToBase" digest 255⟩
private def scalarFromDigest (digest : Bus) : BuildM Scalar := do
  return ⟨← invoke "jsToScalar" digest 255⟩

private def prf (seed : Bus) (tag : Nat) (data : Bus := #[]) : BuildM Bus := do
  -- BLAKE2b-512 parameter bytes 48..63 carry the 16-byte personalization.
  let personal := Bus.constBytes "Zcash_ExpandSeed".toUTF8.data
  let iv := (Blake2.initial 64).map fun | .bound f => f | _ => Form.zero
  let cv := Bus.xor iv (Bus.const 0 384 ++ personal)
  Blake2.hash 64 (ArgBus.ofBus cv) (ArgBus.ofBus (seed ++ Bus.const tag 8 ++ data)) 0 512

private def keysFrame (ops : Backend) := build "jsKeys" 0 do
  let sk ← priv 256
  let akPoint ← fixedMul .spend (← scalarFromDigest (← prf sk 6))
  assertEq #[← anyBit akPoint] #[Form.one]
  let ak : BaseValue := ⟨xCoord akPoint⟩
  let nk ← baseFromDigest (← prf sk 7)
  let ext ← scalarFromDigest (← prf sk 8)
  let intKey ← scalarFromDigest (← prf ext.encode 0x83 (ak.encode ++ nk.encode))
  let h ← sequentialHash 0 (ak.bits ++ nk.bits)
  let xx ← ops.sq (xCoord h)
  let mut result := ak.bits ++ nk.bits
  for k in #[ext, intKey] do
    let ivk := xCoord (← addWithSquare h (← fixedMul .ivk k) xx)
    assertEq #[← anyBit ivk] #[Form.one]
    result := result ++ ivk
  return result

private def noteFrame (ops : Backend) := build "jsNote" 0 do
  let b ← inputs (512+64+255+256)
  let fields := Bus.slice b 0 576 -- compressed g_d, compressed pk_d, value
  let rho := Bus.slice b 576 255
  let seed := Bus.slice b 831 256
  let psi ← baseFromDigest (← prf seed 0x09 (reprBase rho))
  let rcm ← scalarFromDigest (← prf seed 0x0b (fields ++ reprBase rho ++ psi.encode))
  let h ← sequentialHash 1 (fields ++ rho ++ psi.bits)
  let cm ← addPoints ops h (← fixedMul .note rcm)
  return cm ++ psi.bits

/-- Parent supplies the derived nk and both ivks. The result binds the path, balance and nf. -/
private def inputFrame (ops : Backend) := build "jsInput" 0 do
  let keys ← inputs 765
  let scope ← priv 1
  let gd ← checkedPoint ops (← priv 512) false
  let seed ← priv 256
  let v ← priv 64
  let raw ← priv 256
  let rho := Bus.slice raw 0 255
  assertEq #[raw[255]!] #[Form.zero]
  ops.checkBase rho
  let ivk : BaseValue := ⟨(← swap scope[0]! (Bus.slice keys 255 255) (Bus.slice keys 510 255) false).1⟩
  let pk ← invoke "jsVariable" (gd ++ ivk.asScalar.bits) 510
  let note ← invoke "jsNote" (encoding gd ++ encoding pk ++ v ++ rho ++ seed) 765
  let cm := Bus.slice note 0 510
  let prfNf ← invoke "jsPoseidon" (Bus.slice keys 0 255 ++ rho) 255
  let k : BaseValue := ⟨← ops.plus prfNf (Bus.slice note 510 255)⟩
  let nf := xCoord (← addPoints ops cm (← fixedMul .nf k.asScalar))
  return xCoord cm ++ rho ++ v ++ nf

private def outputFrame (ops : Backend) := build "jsOutput" 0 do
  let rho ← inputs 255
  let gd ← checkedPoint ops (← priv 512) false
  let pk ← checkedPoint ops (← priv 512) true
  let seed ← priv 256
  let v ← priv 64
  let note ← invoke "jsNote" (encoding gd ++ encoding pk ++ v ++ rho ++ seed) 765
  return xCoord note ++ v

/-- Orchard recovery paths consume all bits of the note's 32-bit position. -/
def treeDepth := 32

private def treeHash (context : String) (data : Bus) := call Blake3.compressName
  (Blake3.compressArgs (Blake3.deriveKeyContext context) (ArgBus.ofBus data) 0 64
    (64+Blake3.chunkStart+Blake3.chunkEnd+Blake3.rootFlag)) 256

private def pathFrame := build "jsPath" 0 do
  let b ← inputs (255+255+64+256)
  let pos ← priv treeDepth
  let mut node ← treeHash "Zcash Ironwood recovery leaf v1" (reprBase (Bus.slice b 0 255) ++ reprBase (Bus.slice b 255 255))
  for i in [:treeDepth] do
    let sibling ← priv 256
    let (l,r) ← swap pos[i]! node sibling
    node ← treeHash s!"Zcash Ironwood recovery interior node v1, level {i}" (l ++ r)
  eqIf (← anyBit (Bus.slice b 510 64)) node (Bus.slice b 574 256)
  return #[]

/-- Shared 66-bit conservation frame used by every arithmetic backend. -/
def balanceFrame : ChipDef := build "jsBalance" 0 do
  let b ← inputs 320
  let v := fun i => Bus.extend (Bus.slice b (64*i) 64) 66
  let old ← add (v 0) (v 1)
  let newSum ← add (v 2) (v 3)
  -- Both sides differ by strictly less than 2^66 for every allowed 64-bit amount.
  checkAdd newSum (Bus.signExtend (Bus.slice b 256 64) 66) old
  return #[]

private def transaction := build "RecoveryJoinSplit" 0 do
  let pub ← inputs (6*256+64) -- root, nf[2], cmx[2], net, SigHash
  let keys ← invoke "jsKeys" #[] 1020
  let mut old := #[]
  let mut fresh := #[]
  for i in [:2] do
    let note ← invoke "jsInput" (Bus.slice keys 255 765) 829
    let nf := Bus.slice note 574 255
    assertEq (reprBase nf) (Bus.slice pub (256*(1+i)) 256)
    callInto "jsPath" (ArgBus.ofBus (Bus.slice note 0 574 ++ Bus.slice pub 0 256)) #[]
    old := old ++ Bus.slice note 510 64
    let out ← invoke "jsOutput" nf 319
    assertEq (reprBase (xCoord out)) (Bus.slice pub (256*(3+i)) 256)
    fresh := fresh ++ Bus.slice out 255 64
  callInto "jsBalance" (ArgBus.ofBus (old ++ fresh ++ Bus.slice pub 1280 64)) #[]
  return #[]

def library (ops : Backend) (params : Parameters) :=
  ops.frames ++ groupFrames ops params ++ #[Blake3.blake3CompressChip, Blake2.compressChip 64,
    build "jsToBase" 0 (do ops.reduceBase (← inputs 512)),
    build "jsToScalar" 0 (do ops.reduceScalar (← inputs 512)),
    noteFrame ops, keysFrame ops, inputFrame ops, outputFrame ops, pathFrame, balanceFrame] ++ Poseidon.frames ops params

/-- The exporter and circuit certificates use the same library selection and public tables. -/
def recovery : IO (Array ChipDef × ChipDef) := do
  let params ← loadParameters "circuits/joinsplit-parameters-8.bin" 8
  discard <| IO.ofExcept (Poseidon.Fixed.plan params)
  let params ← IO.ofExcept params.withPositions
  let backend := {PastaResidues.joinSplitBackend with
    linear := some fun name rows => PastaResidues.linearMap name rows
    powerRound := some fun name rows => PastaResidues.powerRound name rows
    squareHere := fun a => PastaResidues.signedProductBody true PastaResidues.pairConfig a a (late := true)}
  return (library backend params, transaction)

/-- Frame definitions reached by the selected root, in circuit export order. -/
partial def reachable (library : Array ChipDef) (d : ChipDef) (seen : Array ChipDef) : Array ChipDef := Id.run do
  if seen.any (fun other => other.body.name == d.body.name) then return seen
  let mut result := seen.push d
  for site in d.calls do
    let some child := library.find? (fun c => c.body.name == site.callee)
      | panic! s!"missing frame {site.callee}"
    result := reachable library child result
  return result

end Ironwood.R1CS.Circuit.JoinSplit
