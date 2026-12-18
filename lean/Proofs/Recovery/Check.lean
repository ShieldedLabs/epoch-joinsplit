import Circuit.Recovery
import Circuit.Export
import Proofs.Recovery.Check.Hashes
import Proofs.Recovery.Batched
import Proofs.Recovery.Completeness
import Proofs.Recovery.Dimensions
import Proofs.Recovery.Coverage
import Proofs.Recovery.TransferWords

/-! Build and certify the same layout that ExportRecovery serializes.
The byte comparison is a runtime check at the boundary of the Lean model. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.Recovery

/-- Keep just the newly encoded kernel in memory. Short reads are valid,
but any mismatch, premature EOF or trailing byte invalidates the artifact. -/
def matchesArtifact (path : System.FilePath) (expected : ByteArray) : IO Bool :=
  IO.FS.withFile path .read fun file => do
    let mut offset := 0
    while offset < expected.size do
      let bytes ← file.read (min (1024 * 1024) (expected.size - offset)).toUSize
      if bytes.isEmpty || bytes != expected.extract offset (offset + bytes.size) then
        return false
      offset := offset + bytes.size
    return (← file.read 1).isEmpty

/-- A successful check returns the compiled layout with its certificate.
Apply Ironwood.Recovery.sound to that certificate for any satisfying witness. -/
def checkedRecovery (path : System.FilePath) : IO (Σ l : CircuitLayout, Certificate l.circuit) := do
  let l ← JoinSplit.compiledRecovery
  let cert ← Ironwood.Recovery.certify l
  unless ← matchesArtifact path (Export.encodeKernel l) do
    throw (IO.userError "circuit differs from checked layout")
  IO.println s!"Matched {path} byte for byte."
  return ⟨l,cert⟩

def checkedDimensions (path : System.FilePath) : IO (Σ l : CircuitLayout, Ironwood.Boundary.Certified l.circuit) := do
  let ⟨l,cert⟩ ← checkedRecovery path
  let result ← IO.ofExcept (Ironwood.Boundary.certifyDimensions l.circuit cert)
  IO.println "Checked Recovery word, packet and port dimensions."
  return ⟨l,result⟩

def main (args : List String) : IO Unit := do
  let ⟨l,kernel⟩ ← checkedDimensions JoinSplit.recoveryPath
  match args with
  | [] => pure ()
  | ["--placement",path] =>
    let a ← Ironwood.Boundary.Placement.readTable (← IO.FS.readBinFile path)
    unless Ironwood.Boundary.Placement.covers a l.circuit do
      throw (IO.userError "a frame or copy refers to a missing witness pair")
    IO.println "Checked witness pair coverage of all frame spans and copy references."
    unless Ironwood.Boundary.TransferWords.mapped a kernel.certificate.root.groups do
      throw (IO.userError "a transfer word has no private address")
    IO.println "Checked the 342 witness word addresses used by the transfer writer."
  | _ => throw (IO.userError "usage: check_recovery [--placement table]")
