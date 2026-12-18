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

-- Decode and check the five hash chains, the fixed-base returns and
-- the final additions with their cached squares on a single assignment.
example {C : ChipCircuit} (cert : Certificate C) {s t}
    (ok : RecoveryJoinSplit.opens Orchard.parameters s t) :
    ∃ (W : Witness C.numWords) (p : OpeningPlan C cert.root.groups),
      extract cert s.encode W = some (s,t) ∧
      (∀ u, let a := cert.hashes.loc u
            a.group.body.LocalHolds (a.group.pinVal W a.index)) ∧
      (∀ q, cert.hashes.Wires cert.root.groups.keys p.note.group q W) ∧
      p.FixedReturns W ∧ (∀ j, (p.children.squares.dest j).Placed W) ∧
      p.children.blind.Placed s t W ∧
      p.children.blind.Copies cert.root.groups p.note.group p.cm W := by
  obtain ⟨W,p,_,read,_,_,_,hashes,returns,blind,children⟩ := openingComplete cert ok
  exact ⟨W,p,read,hashes.2.1,hashes.2.2,returns,children.squares,children.additions,blind⟩

run_cmd do
  for name in [``checkedRecovery, ``Ironwood.Recovery.sound, ``transferOfWitness_opens,
      ``valid_of_satisfies, ``packedSound, ``Batched.holds_iff, ``Batched.sound,
      ``Batched.tiled_sound, ``openingComplete, ``transferHashesComplete] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {deps.toList}"
