import Lean.Util.CollectAxioms
import Proofs.Recovery.Check

/-! Check the circuit claim without importing any proof protocol. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit.JoinSplit Ironwood.Recovery
open RecoveryJoinSplit

-- Keep the premise at the R1CS interface and the conclusion at the
-- specification interface. The transfer comes from the certified pins.
example {C : ChipCircuit} (cert : Certificate C) (s : Statement) (W : Witness C.numWords)
    (sat : Instance.Satisfies C.toInstance (Public.packFor cert.publicSize s.encode) W) :
    RecoveryJoinSplit.opens Orchard.parameters s (TransferProof.transfer cert.root.groups W) :=
  transferOfWitness_opens cert s W sat

-- The converse constructs a satisfying assignment and recovers exactly t.
example {C : ChipCircuit} (cert : Certificate C) {s t}
    (ok : RecoveryJoinSplit.opens Orchard.parameters s t) :
    ∃ W : Witness C.numWords,
      C.Satisfies (Public.packFor cert.publicSize s.encode) W ∧
      extract cert s.encode W = some (s,t) :=
  openingComplete cert ok

run_cmd do
  for name in [``checkedRecovery, ``Ironwood.Recovery.sound, ``transferOfWitness_opens,
      ``valid_of_satisfies, ``packedSound, ``Batched.holds_iff, ``Batched.sound,
      ``Batched.tiled_sound, ``openingComplete, ``transferHashesComplete] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {deps.toList}"
