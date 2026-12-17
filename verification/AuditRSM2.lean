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

-- The joint theorem needs the public bridge equation on each eligible
-- branch. Recovery discharges it separately using the checked layout.
#print PublicTape
#check PublicTape.joint
#print PublicTape.claim
#check PublicTape.correct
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
## TS02 candidate, outer protocol alone

Read `allQueries` and `Certificate` together. The latter is an input.
There is no Lean proof that TS02 supplies it. RSM2 above retains its
per-proof release check. These experiments share the field view,
indexed leaf oracle and simulator. Neither verifies Fiat–Shamir.

For any distinct query sets fixed independently of the field draws,
a reviewer must match the public plan to the encoder and check

1. `Bases` and `Equations` for the actual public coefficients.
2. `Costs` on individual mask coordinates.
3. `possible` in `Certificate`. This is the main algebraic argument.
   Read the review next to the structure and check the three small
   finite-field computations in benchmarks/offline-privacy/response.py.

Lean derives replay, the total degree, movement at every unopened
position and the final distinguishing bound from those inputs.
-/
#check Offline.allQueries
#print Offline.ts02
#print Offline.Certificate
#print Offline.score
#print Offline.direction
#print Offline.Bases
#print Offline.Equations
#print Offline.Head
#print Offline.pairings
#print Offline.Batches
#print Offline.Costs
#print Offline.Entries
#print Offline.stageCost
#print Offline.budget

/-! Fixed encoder and checks supporting the algebraic argument. -/
#print Offline.recode
#print Offline.Taps.tails
#print Offline.Taps.initial
#print Offline.Taps.middle
#check Offline.Taps.eliminate
#check Offline.Taps.initial_quiet
#check Offline.Taps.middle_quiet
#check Offline.Equations.replay
#check Offline.Costs.bound
#check Offline.check

run_cmd do
  for n in (← Lean.getEnv).header.moduleNames do
    if (`Drift.LinearZK).isPrefixOf n || n == `Drift.Core.MerkleHiding then
      throwError "Unexpected dependency in the ideal privacy proof: {n}"

run_cmd auditAxioms [
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked, ``wire_size,
  ``Plan.FullRank.bijective, ``Plan.FullRank.unique, ``PublicTape.uniqueFields,
  ``PublicTape.joint, ``PublicTape.correct,
  ``Tape.line, ``Tape.between, ``Plan.Check.privacy, ``RSM2.privacy,
  ``Offline.Taps.ordered, ``Offline.Taps.eliminate, ``Offline.Taps.initial_quiet,
  ``Offline.Taps.middle_quiet, ``Offline.Equations.replay, ``Offline.Costs.bound,
  ``Offline.cramer, ``Offline.full, ``Offline.check, ``Offline.privacy, ``Offline.allQueries]
