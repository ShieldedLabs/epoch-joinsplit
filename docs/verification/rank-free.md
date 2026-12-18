# RSM4 outer proof prototype

**Scope.** Lean checks the two new codes and a single outer attempt with
independent challenges and ideal indexed leaf hashing. The existing
[Fiat–Shamir system](../../verification/Review/System.lean) still uses
the RSM3 position guard. Its 9.216% upper bound is specific to that
experiment. Neither that bound nor the RSM3 knowledge theorem transfers
automatically to this version.

## What changes

Keep the 2,696 masks, adjacent pairs, 13 folds, three reserved lanes
and original query counts. Before the first root, sample a uniform public
field element z independently of the masks and bind it in the transcript.
The prover adds 16 bytes. There is no new setup, rank test or retry.

For the first two RS encoders, add z times a designated higher odd
coefficient to each of the first 56 or 38 coefficients in every lane.
The sources are disjoint from the destinations. In characteristic two
the same operation undoes the change. Sumcheck still uses the original
word. The verifier applies the corresponding change to the weights
in the two links. See the [basis and dual](../../src/outer/shear.rs).

The [prover](../../src/outer/protocol.rs) accepts low-bit pairs. Its
privacy checks compare field elements, as specified by
[Pass](../../verification/RankFree/Privacy.lean). The prover knows the
terminal word and sends its last 96 values. Only the
[verifier](../../src/outer/terminal.rs) solves the 32 equations for the
omitted values. A singular system can therefore yield a published proof
that fails verification.

## What Lean checks

Fix any three lists of distinct positions and the fold and mixing coins.
After fixing a fold exit, the odd member of each mask pair determines
the even member. Vary those odd members while keeping new openings fixed.
The change in old readings is A + z B. By interpolation, B alone can
supply every requested old reading. Restrict to a right inverse of B.
The resulting square matrix has the form M + z I. Its determinant is
monic, so at most 56 or 38 values of z can fail at the respective links.
This argument covers consecutive positions too.

* [The RS code bounds](../../verification/RankFree/ShearedCode.lean)
  hold for every scalar. At most 94 scalars can fail either link.
  Converting this count to a probability requires the honest uniform draw.
  Choosing a fixed scalar at setup needs a separate argument.
* [Simulation](../../verification/RankFree/Privacy.lean) includes public
  refusal. For u prior and v subsequent leaf calls, the advantage is at
  most `(u+v)/2^384 + 13·2^19/2^256 + 318/2^128`. The last term pays
  for both links (94) and singular terminal reconstruction (224).
  The bound allows publication on exceptional draws.
* [Field loss](../../verification/RankFree/Availability.lean) is at most
  `1340/2^128` for every basis scalar and sample pattern, averaging over
  uniform field and fold draws. This contributes to completeness.
  It excludes nonce exhaustion and does not prove full verifier acceptance.

| Event | Completeness charge × 2¹²⁸ | Privacy charge × 2¹²⁸ |
|---|---:|---:|
| Zero mask multiplier | 1 | 0 |
| OOD coordinate equals one | 1,041 | 0 |
| Carried point collides with a fold challenge | 48 | 0 |
| Fold challenge equals zero or one | 26 | 0 |
| Singular terminal system | 224 | 224 |
| Exceptional link scalar | 0 | 94 |

The first four events give a [refusal bound](../../verification/RankFree/Availability.lean)
of `1116/2^128`. Both experiments return the same refusal on these
draws. Only [48 of the 248 probes](../../verification/Review/PointLoss.lean)
come from a preceding fold. The terminal charge covers all singular
draws, including any already counted among refusals. A published proof
can fail verification and also fall outside the simulation argument.
The remaining leaf and local algebraic terms appear only in simulation.

Run `cd verification && lake --wfail build RankFree Review.System` to
check both versions and the [axiom audit](../../verification/RankFree/Audit.lean).
The [dense replay](rank.md#sampling-the-rust-sender) is a Rust test.

## Remaining high-level proof

Bind z to the first commitment in the typed oracle. Show that fresh
answers and the nonce searches justify the independent-draw calculation,
including prior queries and refusals. Prove honest verifier replay
and compose with the bridge. For extraction, handle a prover-selected z
in every commitment context and recover the original coefficients in
the costed extractor. The fixed-code bounds alone do not prove that step.
Concrete hashing and Rust correspondence are outside this target.

## Local regression measurements

On arm64 macOS, run the release Recovery example with eight workers
and the same pinned circuit. Each process prepares the key once. Omit
the first proof from timings. All proofs verified. Times are medians
in milliseconds, and peak is the largest process footprint through
verification in decimal MB.

| Alternating batches | Version | Proofs timed | Prove | Verify | Peak |
|---|---|---:|---:|---:|---:|
| Two launches of ten per version | RSM3 | 18 | 182.8 | 7.73 | 203.8 |
| | RSM4 | 18 | 202.8 | 8.97 | 202.8 |
| Eight launches of four per version | RSM3 | 24 | 190.9 | 7.79 | 196.5 |
| | RSM4 | 24 | 193.3 | 8.29 | 195.1 |

The RSM3 batch medians alone varied from 153.5 to 199.9 ms in the
longer run. The short runs used ABBA then BAAB twice to reduce drift.
The difference in verification time merits a more stable comparison.
