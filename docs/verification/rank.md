# Recovery JoinSplit privacy

Start with [the Lean audit](../../verification/AuditPrivacy.lean).
[Query.outerPrivacy](../../verification/Privacy/Query.lean) is the outer proof
alone. [Ironwood.Boundary.privacy](../../verification/Privacy/RSEndToEnd.lean) includes
the inner response and bridge.

## Guarantee

For any satisfying witness and each certified query pattern, the
distinguishing advantage per attempt in the ideal experiment is at most

    (prior + subsequent leaf queries) / 2^384 + 13 · 2^19 / 2^256.

[Query.budget](../../verification/Privacy/Query.lean) proves this is below
2⁻²³³ for up to 2¹²⁸ total leaf queries. The observer sees the challenge tape
and public refusal. The bound averages over fresh independent uniform
field draws. It does not condition on publication. An exceptional draw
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

The [simulator](../../verification/Privacy/Leaves.lean) hashes determined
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

The mathematical construction of [Query.Certificate](../../verification/Privacy/Query.lean)
is human reviewed. For each fold check the coin pivots, an isolated
two-by-two determinant and the local equations for changing mask
coefficients. [Backwards.lean](../../verification/Privacy/Backwards.lean)
derives uniformity and the global solution from those equations.
[Minor.lean](../../verification/Privacy/Minor.lean) derives the ordinary
and doubled minors. The [offline calculation](../../benchmarks/offline-privacy/README.md)
checks dimensions and leading indices deterministically. There are no
preprocessing trials or statistical confidence parameters.

The [sender](../../src/outer/protocol.rs) checks public scalar conditions,
terminal reconstruction and [query positions](../../src/outer/query.rs).
It skips a rank constraint when the next stage opens a full band of
positions that determines the inherited reading. The proof still carries
the reading. The [replay theorem](../../verification/Privacy/Replay.lean)
recovers omitted constraints backwards from the terminal stage under
the `Links` hypothesis. Checking that the Rust selection satisfies
`Links` for every accepted pattern remains part of the human review.

The sender never constructs the OOD or sumcheck rank systems. There is no
verifier-side privacy check. Earlier mask layouts use a different
parameter digest and incompatible proofs.

After `./check prepare`, run `./check placement`, `./check privacy`
and `./check reference` for the placement, fixture, privacy audit and
separate knowledge audit.
