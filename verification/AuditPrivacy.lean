import Checks
import Privacy.PositionRank
import Privacy.RSEndToEnd

/-!
# Recovery privacy

Start with Boundary.privacy for the complete mathematical sender.
Query.outerPrivacy isolates the outer proof. Follow the names below
to inspect the experiments. The proof lemmas after them are optional.

## 1. The experiment

Fix the public transaction, checked placement and certified circuit.
For every satisfying witness, compare a real attempt with a simulation
from public inputs. On release the observer gets the inner response,
field draws, full field view, roots and requested paths. On refusal
both experiments return the same fixed outcome.

With a prior and b subsequent adaptive leaf queries the bound is

    (a + b) / 2^384 + 13 · 2^19 / 2^256.

It is below 2⁻²³³ for a + b ≤ 2^128. The first term pays for hidden
leaf guesses. Fix the positions, fold challenges and mixing scalars.
The second term averages over independent uniform OOD coordinates,
mask weights and the mask multiplier. A bad draw may go undetected.
The bound includes refusals. It does not condition on successful release.

Challenges and indexed leaf hashing are ideal. The deterministic parent
hash is arbitrary. Rust correspondence, seed expansion, Fiat–Shamir and
concrete BLAKE3 security are outside this model.
-/
open Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete

#check PublicTape.firstClaim
#check Ironwood.Boundary.privacy
#print Ironwood.Boundary.Private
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
## 2. How is an attempt generated?

The simulator samples the inner response uniformly. It solves the
public bridge equation using one nonzero coefficient, or the zero
word if the form vanishes. It runs the same sender with fresh masks,
hashes the opened leaves and samples digests for the hidden leaves.

Sender.base fixes the three RS encoders. Sender.Pass checks the public
scalars, terminal reconstruction and position matrices. These matrices
depend only on positions. There is no runtime rank check on the OOD
or sumcheck messages.
-/
#print PublicTape
#print Query.Sender
#print Query.Sender.base
#print Query.Sender.Pass
#print Query.Sender.projects
#print Query.Sender.FullRank
#print Query.Sender.Eligible
#check Query.Sender.eligible_iff
#print Query.Fold.PositionTest
#print Query.Fold.FullRank
#print Query.Fold.positionMatrix
#check Query.Fold.column
#print Offline.Head
#print Query.OOD.Regular

/-!
## 3. What does Lean prove?

The first fold of each new stage absorbs every previous query.
The two position matrices have sizes 56 × 60 and 38 × 39.
A full rank check supplies the low coefficients needed to change old
readings while preserving new ones. Sender.localZero proves that a
change invisible in the view and reserved tails has zero direct
readings at a fixed fold exit.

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
The solver targets 2,247 coordinates of the full view and 126 reserved
coefficients. It keeps all 128 terminal values and recovers 27 anchor
answers and five right endpoints from the remaining coordinates.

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
#check Query.Fold.FullRank.test
#check Query.Sender.localZero
#check Query.LocalZero.solve
#check Offline.Equations.replay
#check Query.Sender.solve
#check Query.sufficient
#print Plan.Private
#check Plan.advantage

/-! **Optional development test.** Freeze one public tape. If containment
fails, a uniform claim-preserving difference is reproducible with probability
at most 2⁻¹²⁸. The Rust sample uses pseudorandom differences and checks exact
matches. This lemma concerns only the fixed tape and the linear model.
The privacy theorem is independent of these samples. -/
#check Plan.falsePass

run_cmd do
  for n in (← Lean.getEnv).header.moduleNames do
    if (`Drift.LinearZK).isPrefixOf n || n == `Drift.Core.MerkleHiding then
      throwError "Unexpected dependency in the ideal privacy proof: {n}"

run_cmd auditAxioms [
  ``Ironwood.Boundary.privacy, ``PublicTape.firstClaim, ``PublicTape.joint, ``PublicTape.correct, ``Query.privacy, ``Query.outerPrivacy,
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
  ``Query.Fold.rankLoss, ``Query.Block.failure, ``Query.Fold.change_effect, ``Query.uniform, ``Crossing.Isolated.nonzero, ``Query.count,
  ``Query.Fold.new_zero, ``Query.Fold.old_zero, ``Query.Fold.tail_zero, ``Query.Sender.localZero,
  ``Query.LocalZero.solve, ``Query.Sender.solve,
  ``Query.sufficient, ``Query.Sender.exception,
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked, ``wire_size,
  ``Offline.Equations.replay, ``Tape.between, ``Tape.line]
