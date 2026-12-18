import Checks
import Privacy.RSEndToEnd

/-!
# Recovery privacy

Start at the theorem below. Use Go to Definition on each name in order.
The first two sections are the review boundary. The third gives the
proof steps that Lean checks.

## 1. What does the observer see?

Fix the public transaction, certified circuit and checked placement.
For every satisfying witness compare the real proof with a simulation
from the public claim. The observer sees the inner message, outer field
draws and disclosures, roots and authentication paths. Both experiments
also expose refusal to publish.

Let a bound the prior leaf queries and b bound the subsequent adaptive
leaf queries. The distinguishing advantage is at most

    (a + b) / 2^384 + 13 · 2^19 / 2^256.

For a + b ≤ 2^128 this is strictly below 2^(-233) per attempt.
The first term pays for guesses of hidden leaf inputs. The second
bounds the probability of publishing on a draw where one of the two
conditions below fails. It averages over independent uniform field draws
for each certified query pattern. The sender can miss such draws.
-/
open Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete

#check Query.outerPrivacy
#check Query.privacy
#print Query.error
#check Query.budget
#check Ironwood.Boundary.privacy
#print PublicTape.real
#print PublicTape.simulate
#print PublicTape.publish
#print PublicTape.claim
#print Claim.dummy
#print Plan.view
#print Tape.simulateFrom

/-!
## 2. What must I check?

**Fields.** Fix every challenge. Can a linear combination of messages
cancel the masks and still distinguish two words satisfying the same
claim? Covers rules this out. A repeated answer is harmless when the
same relation holds on the whole word.

**Leaves.** A leaf is known when every word giving these field messages
gives the same tuple there. This can happen without requesting a path.
Can three hidden values vary independently at every other leaf?
Protected requires this. Only guesses of those hidden inputs cost anything.
-/
#print Plan.Covers
#check Plan.covers_iff
#print Stage.Known
#check Stage.opened_known
#check Stage.visible_eq
#print Stage.Moves
#print Tape.Protected
#print Plan.Private
#check Plan.Private.privacy
#check Plan.advantage

/-!
**Experiment.** Match the intended public coins, independent private
masks and public abort rule to PublicTape. Model indexed leaf hashing
as an ideal oracle. The public parent function is arbitrary. The simulator
hashes known leaves and samples the other digests. In both experiments
only requested paths are returned.
Rust byte encoding, seed expansion, Fiat–Shamir and concrete BLAKE3
security are outside the theorem.

**Sender.** Match the three schedules, mask order, field observations
and running claim to the definitions below. Query failure maps to none.
Release requires a nonzero mask multiplier, an invertible terminal
system, folds other than zero and one and OOD coordinates unequal
to one. For subfield folds check the inherited projection coefficients
for nonvanishing. Each incoming projected evaluation must have head different
from the next fold. All these decisions use public data alone.
-/
#print PublicTape
#print Concrete.Outer
#print Query.Draws
#print Query.prepare
#print Query.Fold.install
#print Query.Fold.attach
#print Trees.Oracle
#print Trees.Limited
#print Trees.Forest.simulate
#print Trees.Tree.simulate
#print Mask.counts
#print scatter
#print Concrete.Plan
#print disclose
#print observe
#print linkLane
#print independent

/-!
**What the sender still has to establish.** Fix an accepted query
pattern. Check the three encoders, the replay equations and the local
RS identity Covered for every omitted link. At each fold check that

* Fold.Positions.old gives the inherited readings and the position
  checker establishes Fold.PositionTest,
* the OOD labels and base coefficients match the sender,
* the position data use the surviving suffixes from Carry.live and
  reject any carry after the final fold of each stage, and
* LocalZero holds for a mask change with zero view and zero reserved
  tails. Whenever it reaches a fold as a fixed-exit change, its direct
  readings must vanish.

Replay recovers the terminal word. Fold.sums_change derives both
normalized sumcheck readings from the two transmitted coefficients.
Block.probe_zero derives the OOD readings from the actual anchors,
slopes and fresh endpoints, given the point labels and scalar checks.

See Query.Certificate for the exact obligations and the proposed
construction. These identities still need a proof for the sender.
The local rank argument below is independent of the low coefficients.
-/
#print PublicTape.Audited
#print Query.Certificate
#print Query.Block
#print Query.Fold.recovery
#print Query.Fold.Positions
#print Query.Fold.PositionTest
#print Query.Fold.Low
#print Query.Fold.Source
#print Query.Block.read
#print Query.Fold.pair
#print Query.Fold.finish
#print Query.Fold.change
#print Query.Block.source
#print Query.Block.background
#print Query.Block.residual
#print Query.Block.inputs
#print Query.translate
#print Query.Pattern.keep
#print Query.Pattern.carried
#print Query.Pattern.Closed
#print Query.LocalZero
#print Query.output
#print Crossing.deficient
#print Offline.Encoders
#check Offline.Encoders.ordered
#print Offline.Covered
#print Offline.Links
#print Offline.Equations

/-!
## 3. How does the proof fit together?

Lean constructs the local matrix for each of the thirteen folds.
The leading indices are distinct, each retained bit takes both
values, and one column is spare. This lets Lean isolate one varying
form on two columns and assign all other forms distinct unit vectors.
No determinant witness is required from the sender.

Lean bounds each fold's rank loss by 2^(-237), using a second draw
only in the proof. On good draws a translation of the 2,696 masks
matches the retained wire fields. Replay recovers the rest of the
2,247 fields and the remaining messages.
Each of three polynomials per stage has one prescribed leading coefficient.
At any hidden address a guessed tuple determines all three, even
after conditioning on the fields. The same triple serves all trees.

For Recovery, the inner permutation gives a uniform response and
checked placement supplies the required bridge equation.
-/
#check Offline.interpolate
#check Query.Block.onto
#check Query.Block.fixed
#check Query.Fold.valid
#check Query.Fold.directions
#check Crossing.Leading.independent
#check Query.Fold.pencils
#check Query.Fold.rankLoss
#check Query.Fold.terminal_finish
#check Query.Fold.terminal_change
#check Query.Fold.later
#check Query.Fold.change_effect
#check AtStage.endpoints
#check Query.Evaluation.Matches.zero
#check Query.Fold.Source.zero
#check Query.Block.probe_zero
#check Query.Fold.sums_change
#check Query.Fold.sums_congr
#check Query.uniform
#check Query.Block.failure
#check Query.Block.normalized
#check Query.Block.actual_eq
#print Query.Block.measure
#check Crossing.Isolated.nonzero
#check Crossing.Pencils.doubled
#check Crossing.Pencils.certificate
#check Crossing.squared
#check Query.Pattern.count
#check Query.LocalZero.solve
#print Query.Reserve
#print Query.Fill
#check Query.Certificate.solve
#check Query.Certificate.exception
#check Query.sufficient
#check wire_size
#check Offline.Equations.replay
#check Tape.between
#check Tape.line
#check Bridge.exchange
#check PublicTape.correct
#check PublicTape.joint
#check Plan.dense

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
  ``Stage.opened_known, ``Stage.visible_eq,
  ``Plan.falsePass, ``Plan.covers_iff, ``Plan.Private.privacy, ``Plan.advantage,
  ``Query.Fold.valid, ``Query.Fold.directions, ``Query.Fold.pencils, ``Crossing.Leading.independent,
  ``Query.Fold.terminal_finish, ``Query.Fold.terminal_change, ``Query.Fold.later,
  ``Offline.interpolate, ``Query.Block.onto, ``Query.Block.fixed,
  ``AtStage.endpoints, ``Query.Evaluation.Matches.zero, ``Query.Fold.Source.zero, ``Query.Block.probe_zero,
  ``Query.Fold.sums_change, ``Query.Fold.sums_congr,
  ``Query.Fold.coefficient, ``Query.Block.project, ``Query.Block.normalized, ``Query.Block.actual_eq,
  ``Query.Fold.rankLoss, ``Query.Block.failure, ``Query.Fold.change_effect, ``Query.uniform, ``Crossing.Isolated.nonzero, ``Query.Pattern.count, ``Query.LocalZero.solve, ``Query.Certificate.solve,
  ``Query.sufficient, ``Query.Certificate.exception,
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked, ``wire_size,
  ``Offline.Equations.replay, ``Tape.between, ``Tape.line]
