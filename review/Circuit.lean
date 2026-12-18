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

-- The first two clauses of Instance.Satisfies hold on one assignment
-- that decodes to the original opening. The copy clause is still open.
example {C : ChipCircuit} (cert : Certificate C) {s t}
    (ok : RecoveryJoinSplit.opens Orchard.parameters s t) :
    ∃ W : Witness C.numWords,
      C.toInstance.PublicHolds (Public.packFor cert.publicSize s.encode) W ∧
      (∀ r : Fin C.numPackets, evalPacketRow W (C.toInstance.a r) &&&
        evalPacketRow W (C.toInstance.b r) = evalPacketRow W (C.toInstance.c r)) ∧
      extract cert s.encode W = some (s,t) := by
  obtain ⟨W,_,pub,gates,read,_⟩ := openingComplete cert ok
  exact ⟨W,pub,gates,read⟩

run_cmd do
  for name in [``checkedRecovery, ``Ironwood.Recovery.sound, ``transferOfWitness_opens,
      ``valid_of_satisfies, ``packedSound, ``Batched.holds_iff, ``Batched.sound,
      ``Batched.tiled_sound, ``openingComplete, ``transferHashesComplete] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {deps.toList}"
