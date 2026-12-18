import Checks
import Proofs.Recovery.Check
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
  ``Ironwood.Recovery.openingComplete,
  ``Ironwood.Recovery.transferHashesComplete]
