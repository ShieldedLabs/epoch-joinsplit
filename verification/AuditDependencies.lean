import Lean
import Review.System
import Review.RSM4.Audit
import Privacy.RSEndToEnd
import Boundary.Compression.Implementation

/-! Audit the implementation and its proofs. AuditReview separately follows the
public statements, where proofs and loader implementations are deliberately opaque. -/
open Lean
set_option maxHeartbeats 0

private def inventory (root : Name) (ideal : Bool) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut usesIdeal := false
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    let m := env.header.moduleNames[idx.toNat]!
    if [`Init, `Lean, `Std, `Mathlib, `Batteries, `Qq, `Aesop].any (·.isPrefixOf m) then continue
    if (`Drift).isPrefixOf m then modules := modules.insert m
    if (`Privacy.Ideal).isPrefixOf m then usesIdeal := true
    let some c := env.find? n | throwError "Missing declaration {n}"
    for d in c.getUsedConstantsAsSet do pending := pending.push d
  if usesIdeal != ideal then throwError "Unexpected ideal-leaf dependency status for {root}"
  if modules.isEmpty then throwError "Empty Drift dependency inventory for {root}"
  let names := (modules.toList.map toString).mergeSort (· < ·)
  IO.FS.writeFile s!"../target/{root}-drift.txt" (String.intercalate "\n" names ++ "\n")
  logInfo m!"{root} uses {names.length} Drift modules including proofs"

run_cmd do
  IO.FS.createDirAll "../target"
  inventory ``Review.loadVerifier false
  inventory ``Ironwood.Boundary.Compression.knowledge false
  inventory ``Ironwood.Boundary.privacy true
  inventory ``Review.RSM4.Recovery.load false
  inventory ``Review.RSM4.Recovery.loadSession false
  inventory ``Review.RSM4.privacy true
  inventory ``Review.RSM4.Transcript.adaptive false
  inventory ``Review.RSM4.Recovery.observerBound false
  inventory ``Review.RSM4.Recovery.prefixBound false
  inventory ``Review.RSM4.Recovery.zeroKnowledge false
