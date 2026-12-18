import Checks
import Privacy.RSEndToEnd

/-!
# Recovery privacy

**Conditional theorem.** Boundary.privacy takes an audit argument.
It requires a Query.Certificate for every public branch that passes
the position check. That construction for Recovery is still missing.
The axiom check below checks the proof with this hypothesis in scope.

## 1. The experiment

Fix the public transaction, checked placement and certified circuit.
For every satisfying witness, compare one attempt with a simulation
from public inputs. Both disclose refusal. The observer can see the
inner response, field draws and disclosures, roots and requested paths.

With a prior and b subsequent adaptive leaf queries the bound is

    (a + b) / 2^384 + 13 · 2^19 / 2^256.

It is below 2⁻²³³ for a + b ≤ 2^128. The first term pays for hidden
leaf guesses. Fix the positions, fold challenges and mixing scalars.
The second term averages over independent uniform OOD coordinates,
mask weights and the mask multiplier. A bad draw may go undetected.
The bound includes refusals.

Challenges and indexed leaf hashing are ideal. The deterministic parent
hash is arbitrary. Rust correspondence, seed expansion, Fiat–Shamir and
concrete BLAKE3 security are outside this model.
-/
open Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete

#check Ironwood.Boundary.privacy
#check Query.outerPrivacy
#print Query.Sender.advantage
#print Query.error
#check Query.budget
#print PublicTape.real
#print PublicTape.simulate
#print PublicTape.publish
#print PublicTape.claim
#print Claim.dummy
#print Plan.view
#print Tape.simulateFrom
#print Trees.Tree.simulate
#print Trees.Limited

/-!
## 2. What remains to prove for the sender?

Read Sender.base for the three RS encoders and the public samples.
Sender.Pass specifies the scalar exclusions and terminal reconstruction.
The first fold of stages two and three absorbs all 56 and 38 inherited
readings respectively. The sender checks the two position matrices.
Lean derives the correction property from their maximal minors.

The remaining obligation is localZero. A mask change invisible in
the view and reserved tails must have zero direct readings wherever
it fixes the fold exit.

The position checker decides which query patterns reach the sender.
Sender.Pass performs no rank test on OOD or sumcheck messages.
-/
#print PublicTape.Audited
#print Query.Certificate
#print Query.Sender
#print Query.Sender.base
#print Query.Sender.Pass
#print Query.Fold.inherited
#print Query.Sender.old
#print Query.Sender.FullRank
#print Query.Fold.FullRank
#print Query.Fold.positionMatrix
#print Query.Fold.column
#check Query.Fold.FullRank.test
#print Query.LocalZero
#print Query.Block.read

/-!
## 3. What follows in Lean?

Checked placement preserves the bridge equation for every mask and
the inner permutation makes the response uniform. The sender folds
the bridge coefficients and adds fresh evaluations. At each boundary
it also mixes projected anchors and authenticated openings. Lean
reverses those steps to recover the mask announcement.

The sender and the proof use the same 1,041 OOD coordinates. A projected point
keeps its suffix. Lean checks that within a fold the selected
coordinates are distinct, even across stage boundaries.

At fixed positions each fold has rank failure probability at most 2⁻²³⁷. On good draws,
a mask translation reproduces every claim-preserving field change.
The solver targets 2,247 wire coordinates and 126 reserved coefficients.

Each reserved polynomial vanishes at all opened positions. One more
evaluation identifies its leading coefficient. Consequently every
unopened leaf distinguishes all three hidden scalars. The simulator
hashes opened leaves and samples the remaining digests. The same
three scalars protect all three trees.
-/
#check Placement.Checked.rsMasked
#check PublicTape.correct
#check Bridge.exchange
#check PublicTape.joint
#check Query.OOD.total
#check Query.Sender.sources
#check Query.Sender.equations
#check Query.Fold.rankLoss
#check Query.Block.failure
#check Query.LocalZero.solve
#check Offline.Equations.replay
#check Query.Certificate.solve
#check Query.sufficient
#print Plan.Private
#check Plan.advantage

/-! **Optional development test.** Freeze one public tape. If containment
fails, a uniform claim-preserving difference is reproducible with probability
at most 2⁻¹²⁸. The Rust sample uses pseudorandom differences and checks exact
matches. This lemma concerns only the fixed tape and the linear model.
Neither the test nor this lemma supplies the fold certificates above. -/
#check Plan.falsePass

run_cmd do
  for n in (← Lean.getEnv).header.moduleNames do
    if (`Drift.LinearZK).isPrefixOf n || n == `Drift.Core.MerkleHiding then
      throwError "Unexpected dependency in the ideal privacy proof: {n}"

run_cmd auditAxioms [
  ``Ironwood.Boundary.privacy, ``PublicTape.joint, ``PublicTape.correct, ``Query.privacy, ``Query.outerPrivacy,
  ``Plan.dense, ``Crossing.Pencils.certificate, ``Crossing.squared, ``Query.budget,
  ``Stage.visible_eq,
  ``Plan.falsePass, ``Plan.covers_iff, ``Plan.Private.privacy, ``Plan.advantage,
  ``Query.Fold.valid, ``Query.Fold.directions, ``Query.Fold.pencils, ``Crossing.Leading.independent,
  ``Query.Fold.terminal_finish, ``Query.Fold.terminal_change, ``Query.Fold.later,
  ``Offline.interpolate, ``Query.Fold.FullRank.test, ``Query.Block.onto, ``Query.Block.fixed,
  ``Query.OOD.total, ``Query.Sender.sources, ``Query.Sender.ordered, ``Query.Sender.equations,
  ``AtStage.endpoints, ``Query.Evaluation.Matches.zero, ``Query.Fold.Source.zero, ``Query.Block.probe_zero,
  ``Query.Fold.sums_change, ``Query.Fold.sums_congr,
  ``Query.Fold.coefficient, ``Query.Block.project, ``Query.Block.normalized, ``Query.Block.actual_eq,
  ``Query.Fold.rankLoss, ``Query.Block.failure, ``Query.Fold.change_effect, ``Query.uniform, ``Crossing.Isolated.nonzero, ``Query.count, ``Query.LocalZero.solve, ``Query.Certificate.solve,
  ``Query.sufficient, ``Query.Certificate.exception,
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked, ``wire_size,
  ``Offline.Equations.replay, ``Tape.between, ``Tape.line]
