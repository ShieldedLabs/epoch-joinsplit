import Checks
import Privacy.RSEndToEnd
import Privacy.Offline

/-!
# Start here for Recovery privacy

Read `privacy` for the experiment and `uniqueFields` for the
bijection. Use Go to Definition on the names below. The simulator sees
the public input and public challenges. Rejection is observable. Neither
result bounds the chance of rejection or verifies a Rust implementation.
-/
open Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete

#check RSM2.privacy
#check PublicTape.uniqueFields
#print PublicTape.real
#print PublicTape.simulate
#print Bridge.exchange
#print Claim.dummy
#print Tape.simulateFrom

/-!
## The deterministic release check

Compare the Rust schedule, placement and observation order to these maps.
Lean counts the independent fields and proves uniqueness from a trivial
kernel. The three obligations in `Plan.Check` are the exact boundary.
For each released tape the Rust elimination must establish rank, replay
of omitted fields and movement at every unopened position. The proof
does not identify the optimized matrices with these linear maps.
-/
#print PublicTape.publish
#print Mask.counts
#print scatter
#print Plan.view
#print disclose
#print observe
#print independent
#print linkLane
#print readField
#check wire_size
#print spare
#print Plan.square
#print Plan.FullRank
#check Plan.FullRank.unique
#print Plan.Check
#check Plan.Check.privacy

/-!
## What protects the Merkle openings

A leaf query contains the stage, position and tuple. The parent is a
public function. Both experiments compute the same tree algorithm.
The simulator calls the leaf oracle only at disclosed positions and
samples the remaining digests. The observer can query adaptively.
-/
#print Trees.Oracle
#print Trees.Limited
#print Trees.Forest.simulate
#print Trees.Tree.simulate
#print Drift.Core.Merkle.simulateTree
#print Drift.Core.Merkle.tree
#check Drift.Core.Hides.average

/-!
## Experimental offline alternative

Neither experiment in `Offline.privacy` branches on rank. Inspect the
`once` and `line` hypotheses. Applying it to the proposed RS basis still
requires constructing the concrete polynomial, checking its degree and
specialization, and proving that every failed check forces a root.
-/
#check Offline.Top.det
#check Offline.normalize
#check Offline.moves
#check Offline.failure
#check Offline.privacy

run_cmd do
  for n in (← Lean.getEnv).header.moduleNames do
    if (`Drift.LinearZK).isPrefixOf n || n == `Drift.Core.MerkleHiding then
      throwError "Unexpected dependency in the ideal privacy proof: {n}"

run_cmd auditAxioms [
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked, ``wire_size,
  ``Plan.FullRank.bijective, ``Plan.FullRank.unique, ``PublicTape.uniqueFields,
  ``Tape.line, ``Tape.between, ``Plan.Check.privacy, ``RSM2.privacy,
  ``Offline.Top.det, ``Offline.normalize, ``Offline.moves,
  ``Offline.failure, ``Offline.privacy]
