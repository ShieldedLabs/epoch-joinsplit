import Checks
import Proofs.Recovery.Check
import Security.Recovery

-- Check the compiled dependency graph of both independent entry points.
run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if (`Drift).isPrefixOf m then throwError "Circuit or specification imports {m}"

open Ironwood.R1CS Ironwood.R1CS.Circuit.JoinSplit
open PositionalPorts.CachedDouble

run_cmd auditAxioms [
  ``checkedRecovery,
  ``Ironwood.Recovery.certify,
  ``Ironwood.Recovery.extract,
  ``RecoveryLayout.verify,
  ``Ironwood.Recovery.sound,
  ``Ironwood.Recovery.valid_of_satisfies,
  ``Ironwood.Recovery.packedSound,
  ``Ironwood.Recovery.Batched.holds_iff,
  ``Ironwood.Recovery.Batched.sound,
  ``Ironwood.Recovery.Batched.tiled_sound,
  ``Tuned.guarded,
  ``Tuned.conservation,
  ``TransferProof.correct,
  ``transferBalance_complete,
  ``PackedPorts.holds_iff,
  ``CompiledWitness.satisfies,
  ``allowed_iff,
  ``equal_allowed,
  ``stepExact,
  ``hashExact,
  ``opening_iff,
  ``SplitLookup.sound,
  ``SplitLookup.complete,
  ``frameSound,
  ``frameComplete,
  ``valid_iff,
  ``hashComplete,
  ``Built.link,
  ``Batch.check?,
  ``Batch.install,
  ``Batch.gates,
  ``Batch.checkWiring?,
  ``Batch.sound,
  ``Built.wiring,
  ``Batch.place,
  ``FixedLookup.Caller.correct,
  ``FixedLookup.Caller.place,
  ``Blinding.ready,
  ``Blinding.Squares.install,
  ``Blinding.Batch.install,
  ``Blinding.Batch.copies,
  ``PoseidonProof.Invocation.Gates.all,
  ``Ironwood.Recovery.OpeningPlan.parentGates,
  ``Ironwood.Recovery.ChildPlan.Installed.gates,
  ``VariableBase.GLV.Loops.Placed.copies,
  ``VariableBase.GLV.Products.Site.copies,
  ``Ironwood.Recovery.OpeningPlan.sweepCopies,
  ``Sweep.covered,
  ``Marks.copies,
  ``Ironwood.Recovery.openingComplete,
  ``Ironwood.Recovery.transferHashesComplete]
