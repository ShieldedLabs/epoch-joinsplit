# Recovery with ordinary Reed–Solomon

Recovery uses ordinary Reed–Solomon codes in all three stages.
Public setup is empty.
The prover and verifier use the same pinned circuit, stage parameters
and public statement encoding.

The verifier accepts one wire tag, `RSM3`. It identifies this proof
format and binds the transcript to it. All three stages use the same
decoder and are part of one knowledge extraction procedure.

## Encoding and schedule

The [encoder](../../src/outer/encoder/domain.rs) evaluates on the binary
subspace spanned by the low bits of GF(2⁶⁴), in integer order. At level i,
normalize the vanishing polynomial of the first i basis directions to take
value one on direction i. Basis element j is the product of the normalized
polynomials selected by the bits of j. It has degree j. Each lane therefore
represents an ordinary polynomial of degree below k. There are no window
checks. The streaming butterfly and Merkle cap code serve all three stages.

| Stage | k | log₂ n | Lanes | Entry anchors | Fresh points per fold | Queries | Fold / query bits |
|---|---:|---:|---:|---:|---|---:|---|
| 1 | 65,536 | 20 | 16 | 2 | 4, 4, 4, 4 | 56 | 12 / 18 |
| 2 | 4,096 | 18 | 16 | 2 | 4, 4, 4, 4 | 38 | 12 / 18 |
| 3 | 128 | 17 | 32 | 27 | 3, 3, 3, 3, 5 | 11 | 15 / 18 |

The first two agreement thresholds are 268,407 and 33,643. The final
threshold is 134, below the Johnson agreement threshold since
134² < 2¹⁷ × 127. Any 128 matching positions determine the polynomials
in all lanes. The extra out-of-domain points are intended to distinguish
the larger list of candidates. This is an extraction parameter choice.
Privacy separately requires freedom in the joint view after the additional
evaluations.

## Transcript

The parameter digest first binds the [stage metadata](../../src/outer/mod.rs)
under `epoch-joinsplit/RSM3/rs/v1`, then binds the thirteen mask prefix counts
as little-endian 32-bit words under `epoch-joinsplit/rs-query/v1`.
The [channel](../../src/transcript/channel.rs)
binds the wire tag, kernel digest, parameter digest and inner work bits.
The domain strings in the transcript and blinding code are fixed protocol
inputs. Changing them would invalidate the published vector.
The first root and two entry answers precede the inner challenges.
The public mask weights and the private masks each cover 2,696 marked
addresses in increasing order.

## Wire

The [wire layout](../../src/composition/wire.rs) uses the counts above. The fixed prefix through
the first root, mask evaluation and mask nonce occupies 2,004 bytes. The
last stage sends 96 terminal coefficients and 31 lane values per opened
position. The maximum is 83,564 bytes and the length is 12 modulo 32.
Run `python3 benchmarks/codes/recovery.py` to reproduce the cost calculation.

With the [fixture](../../fixtures/recovery/README.md) and 32 private seed
bytes all equal to 0x5a, the [test vector](../../fixtures/recovery/rsm3.txt)
has 81,548 bytes. Run `./check integration` after `./check prepare` to
reproduce this vector. These tests cover execution and rejection cases.

## Why the extra 928 bytes?

The [fixed-word proof](../../verification/Ironwood/Outer/ReedSolomon.lean)
reduces all three stages to the same [agreement-set bound](https://github.com/ShieldedLabs/drift/blob/8d8751d017a6933429ff3126f40306d7185a0b25/Drift/Coding/ListBounds.lean).
Two distinct candidates share fewer than the code dimension in agreeing
positions. The first two stages use Johnson counting. At the exit, each
candidate owns a disjoint family of 128-subsets of its 134 or more hits.
Entry checks distinguish candidate polynomials. Fresh points constrain
the possible parent and child pairs at each fold.
The earlier RSM1 schedule falls outside these sufficient bounds.

* Two first-stage answers plus two slopes at each of four folds add 10 field elements.
* Three more points with two endpoints at each of eight folds add 48 field elements.

At 16 bytes each the 58 elements cost 928 bytes before path sharing.
Compare expected sizes with `python3 benchmarks/codes/recovery.py --rsm1`.
The transcript domain and mask layout also change. The verifier rejects
the old tag. The [knowledge theorem](../verification/rs-knowledge.md)
covers the new schedule in the typed Fiat–Shamir model.

## Proof release

RSM3 keeps the RSM2 encoding, OOD schedule, query counts and field
messages. It changes the prefix counts, placement, transcript domains
and tag. Earlier proofs are incompatible. The new [sender check](../../src/outer/query.rs)
uses the three public position lists. Failure returns an error and no
proof. There is no retry loop. The verifier need not rerun this check.
The sender requires a nonzero mask multiplier and invertible terminal
system. Each fold must lie outside the 64-bit subfield and differ from
the head of each incoming projected point. The sender also rejects
OOD coordinates equal to one. The prefix counts are
`520,260,130,69 / 520,260,130,65 / 272,144,88,60,50`. Changing them
changes the parameter digest even with the same wire tag.

The [privacy theorem](../../verification/Privacy/RSEndToEnd.lean)
uses ideal challenges and an ideal indexed leaf oracle. Parent hashing
can be any public deterministic function for privacy. The [rank
argument](../verification/rs-rank.md) is part of the review boundary.

## Packing

The committed word contains 1,048,576 field elements. The layout reserves
the first 16,384, uses 981,904 private pairs, 693 mask addresses outside
the prefix, 114 pads and three bridge helpers. This leaves 49,478 unused
elements. The public statement has 200 bytes. Its 13 packed elements are
restored from public input. The [placement test](../../src/composition/recovery.rs)
compares the placed witness with a dense evaluation.
