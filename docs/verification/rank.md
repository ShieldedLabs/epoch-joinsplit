# Recovery JoinSplit privacy

Start with [the Lean audit](../../verification/AuditPrivacy.lean).
[Query.outerPrivacy](../../verification/Privacy/Query.lean) is the outer proof
alone. [Ironwood.Boundary.privacy](../../verification/Privacy/RSEndToEnd.lean) includes
the inner response and checked bridge. Lean derives the sender identities
and rank bounds for the concrete mathematical sender.
[Checked placement](../../verification/Boundary/PrivacyPlacement.lean) proves
that every mask preserves the bridge equation.

## Guarantee

For any satisfying witness and every fixed query pattern, the
distinguishing advantage per attempt in the ideal experiment is at most

    (prior + subsequent leaf queries) / 2^384 + 13 · 2^19 / 2^256.

[Query.budget](../../verification/Privacy/Query.lean) proves this is below
2⁻²³³ for up to 2¹²⁸ total leaf queries. The observer sees the challenge tape
and public refusal. For each choice of fold challenges and mixing
scalars, the bound averages over independent uniform OOD coordinates,
mask weights and the mask multiplier. It does not condition on publication. An exceptional draw
can escape detection. The bound does not estimate actual leakage or
honest refusal probability.

The model uses ideal indexed leaf hashing and an arbitrary deterministic
parent function. Matching Rust to the model, including the concrete seed
expansion, BLAKE3 and Fiat–Shamir, remains outside this result. The
[knowledge bound](knowledge.md) is separate.

## Why three hidden values suffice

A translation of the masks matches the field observations of a public
solution. Three further coordinates vary while preserving those fields.
In each tree they specify three polynomials of degree at most the number
of opened positions. The polynomials vanish at those positions. At any
other address the tuple determines their three leading coefficients by
interpolation. The same three values serve all trees.

The [simulator](../../verification/Privacy/Leaves.lean) hashes opened
leaves and samples uniform digests for the others. It computes the roots
and paths with the public parent function. Stage and position are part
of the oracle input, so a guess identifies at most one triple.

## Why the field term has a squared denominator

For each fold consider its remaining OOD and sumcheck equations.
Replace one random scalar at a time by an independent copy. If a
deficient system becomes full rank, two things must have happened.
The original scalar was the unique bad value on that line. Also a
larger system containing both endpoints of the line was deficient.
The second test does not read the original scalar.

[Crossing.squared](../../verification/Privacy/Crossing.lean) bounds this
event and the case where both independent copies were deficient. A
union bound covers the thirteen folds, even though they share coins.
The independent copy is only a proof device.

## Audit and reproduction

[Fold.recovery](../../verification/Privacy/Folds.lean) derives the dimensions
and leading indices from the schedule and mask prefixes. Lean checks that
each bit takes both values and at least one column is spare.
[Interpolation](../../verification/Privacy/Interpolation.lean) proves that
a lane with t openings and k high coefficients has a unique solution in
its first t+k slots. [Positions](../../verification/Privacy/Positions.lean)
uses the low degrees left after interpolation to satisfy inherited readings.
[Direct](../../verification/Privacy/Direct.lean) proves these readings can
be prescribed and the corrected free directions leave them unchanged.

[Leading.independent](../../verification/Privacy/Isolation.lean) proves that
varying one OOD coordinate can give two independent readings. In odds
coordinates the substitution `Xᵢ = T^(2^i)` assigns a distinct degree to
every Boolean monomial. Clearing the chosen bit drops one leading term
and preserves the other. [Form.pencils](../../verification/Privacy/Pencils.lean)
uses distinct unit vectors for the other readings. This proves existence
of the required minors without a supplied determinant or a sampled tape.

[Lift](../../verification/Privacy/Lift.lean) identifies distinct marked
addresses for both endpoints. [Local](../../verification/Privacy/Local.lean)
uses them to construct changes that fix the fold exit and identify the
selected public weights. [Install](../../verification/Privacy/Install.lean)
adds the folded public weights to the unweighted running claim.
[Sumcheck](../../verification/Privacy/Sumcheck.lean) derives the two normalized
readings from the transmitted messages in all thirteen folds.
[Weights](../../verification/Privacy/Weights.lean) proves that each
normalized sumcheck coefficient is one selected weight plus a shift
computed with the selected weights zeroed. [Translation](../../verification/Privacy/Translation.lean) proves
these inputs are uniform before refusal, even when the shift depends on
the OOD points. [Propagation](../../verification/Privacy/Propagation.lean)
follows the masks across both stage boundaries, proves that all 128
terminal values can be set and checks that a local change leaves every
later fold input fixed. The first fold of each new stage absorbs every
previous query. The solver therefore always has the same dimensions.
[Endpoints](../../verification/Privacy/Endpoints.lean) recovers both
anchor endpoints from the entry reading and the successive slopes.
[Sources](../../verification/Privacy/Sources.lean) shows how the previous
fold's projection and a fixed exit determine an incoming OOD reading.
[Evaluation](../../verification/Privacy/Evaluation.lean) justifies dropping
the high coordinates. [Backwards](../../verification/Privacy/Backwards.lean)
chooses a prefix for each local target. If two choices give the same output,
replay forces equal terminal words. At the last differing fold all later
choices cancel, leaving a single fixed-exit change to check.

The [mathematical sender](../../verification/Privacy/Sender.lean) fixes the
three encoders and derives inherited readings from the public samples.
[Points](../../verification/Privacy/Points.lean) numbers the 1,041 OOD draws
in send order. The end of a point stays fixed as folds remove leading
coordinates. Lean verifies that the short points used together in a fold
select disjoint coordinates and are obtained from the actual disclosures.

[Running](../../verification/Privacy/Running.lean) derives the running
coefficients from the bridge. On a difference of two matching disclosures,
every extra term vanishes. Reversing the thirteen folds and both changes
of coordinates recovers the initial masked equation. The nonzero mask
multiplier then determines the announcement.

[PositionRank](../../verification/Privacy/PositionRank.lean) forms the
56 × 60 and 38 × 39 position matrices. Each column varies one unreserved
lane by a multiple of the polynomial vanishing at the new positions.
A nonsingular maximal minor is [equivalent](../../verification/Review/Rank/Criterion.lean)
to being able to prescribe all old readings by low corrections in the
unreserved lanes without affecting any new openings. This is the condition
in the Lean sender. Rust tests independence by elimination.
Agreement of that optimization with the matrix specification is tested
against dense elimination and remains outside the Lean theorem.

[Readings](../../verification/Privacy/Readings.lean) shows that zero
openings stay zero after folding and identifies the reserved lanes.
[Inherited](../../verification/Privacy/Inherited.lean) combines an old
reading `U + sV` with the fixed exit `(1-r)U + rV`. The determinant
`(1+s)r - s` is nonzero by the public projection check. This proves
the final implication from matching field views to matching local
readings. The [offline calculation](../../benchmarks/offline-privacy/README.md)
checks the dimensions independently.

The [sender](../../src/outer/protocol.rs) checks public scalar conditions,
terminal reconstruction and [query positions](../../src/outer/query.rs).
The first fold at each transition absorbs all 56 or 38 previous queries.
A pair differing only in the low bit would give identical suffixes. The
prover skips such nonces while sampling the first two position lists.
The verifier processes 56, 38 and 11 positions as before. Only multiproof
path lengths depend on subtree sharing.

For a uniform set of k positions among N, the probability of no such
pair is the product of `(N-2i)/(N-i)` for i from 0 to k-1. This predicts
about 0.15% and 0.27% extra nonce search work respectively. These are
estimates for the two searches alone. A dependent position matrix,
including a reading already determined by a full band of new openings,
causes a public refusal. The ideal privacy bound includes such refusals.

The separate [typed outer experiment](../../review/Guarded.md) samples
uniform distinct positions without skipping pairs. Lean bounds honest
refusal or rejection there by 9.216% with an empty prior log. The bound
does not estimate the Rust sender’s refusal rate.

The sender never constructs the OOD or sumcheck rank systems. There is no
verifier-side privacy check. Earlier mask layouts use a different
parameter digest and incompatible proofs.

After `./check prepare`, run `./check placement`, `./check privacy`
and `./check reference` for the placement, fixture, privacy audit and
separate knowledge audit.

## Sampling the Rust sender

After `./check prepare`, run `./check privacy-sample`. Replay a run with
`JOINSPLIT_AUDIT_SEED=<printed hex> ./check privacy-sample`. All sampling
and large matrix operations live in test builds.

* [Placement](../../src/composition/recovery.rs) uses the pinned witness
  with fresh pads and masks. The test derives every mask address from
  the odd prefixes and terminal slots, checks its seed stream value
  after placement and checks that the bridge claim ignores it.
  Separately, `./check placement` sends a deterministic address table
  to [Lean](../../verification/CheckPlacement.lean).
* The [sample](../../src/outer/privacy_audit.rs) freezes the public coins,
  once with ordinary positions and once with clustered positions
  including a pair at the last stage. It runs the outer sender with a random difference adjusted
  in one coordinate to preserve the claim. It solves for 2,696 mask
  coefficients and runs the sender again. The two executions must agree
  on all 2,248 transmitted fields, every full opened leaf and the entire
  terminal word. Changing one solved mask must break equality.
* Three more solutions leave these observations unchanged. The actual
  encoder checks that their effects on the three selected lanes form a
  nonsingular diagonal matrix at **every** unopened address. Both cases must have rank 2,373, including the 126 reserved coefficients.

[Plan.falsePass](../../verification/Privacy/Coverage.lean) proves a
conditional sampling guarantee. If containment fails on one fixed tape,
a separating functional kills every mask but varies on the claim kernel.
A uniform difference lands in its zero set with probability at most
2⁻¹²⁸. Repetitions on that same tape with independent uniform differences
multiply this bound. A new tape tests a different claim about the map.

The Rust experiment uses pseudorandom streams and bypasses Fiat–Shamir
absorption and grinding. The lemma gives no frequency estimate for bad
tapes, implementation errors or refusals. The proof does not use these samples.
