# Recovery with ordinary Reed–Solomon

Recovery uses one Reed–Solomon construction at three sizes.
Public setup is empty.
The prover and verifier use the same pinned circuit, stage parameters
and public statement encoding.

The verifier accepts one proof format, `RSM4`. The digit identifies the
protocol revision. The transcript binds this tag. See the [RSM4 proof status](../verification/rank-free.md)
before applying any earlier security claim to this version.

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
under `epoch-joinsplit/RSM4/rs/v1`, then binds the thirteen mask prefix counts
as little-endian 32-bit words under `epoch-joinsplit/rs-shear/v1`.
The [channel](../../src/transcript/channel.rs)
binds the wire tag, kernel digest, parameter digest and inner work bits.
The domain strings in the transcript and blinding code are fixed protocol
inputs. Changing them would invalidate the published vector.
Before the first root the prover absorbs a fresh public field scalar,
drawn independently of its private seed. The [basis change](../../src/outer/shear.rs)
uses that scalar for both of the first two encoders. The final stage
uses the original basis. The first root and two entry answers precede
the inner challenges.
The public mask weights and the private masks each cover 2,696 marked
addresses in increasing order.

## Wire

The [wire layout](../../src/composition/wire.rs) uses the counts above. The fixed prefix through
the first root, mask evaluation and mask nonce occupies 2,020 bytes. The
last stage sends 96 terminal coefficients and 31 lane values per opened
position. The maximum is 83,580 bytes and the length is 28 modulo 32.
Run `python3 benchmarks/codes/recovery.py` to reproduce the cost calculation.

With the [fixture](../../fixtures/recovery/README.md) and 32 private seed
bytes all equal to 0x5a and public scalar `F128::new(37, 53)`, the [test vector](../../fixtures/recovery/proof.txt)
has 80,156 bytes. Run `./check integration` after `./check prepare` to
reproduce this vector. These tests cover execution and rejection cases.

## Why these agreement thresholds?

The [fixed-word proof](../../verification/Ironwood/Outer/ReedSolomon.lean)
reduces all three stages to the same [agreement-set bound](https://github.com/ShieldedLabs/drift/blob/48de97a207ba9d7ada3ec2e9745b6f1b57c28de5/Drift/Coding/ListBounds.lean).
Two distinct candidates share fewer than the code dimension in agreeing
positions. The first two stages use Johnson counting. At the exit, each
candidate owns a disjoint family of 128-subsets of its 134 or more hits.
Entry checks distinguish candidate polynomials. Fresh points constrain
the possible parent and child pairs at each fold.
The [knowledge theorem](../verification/knowledge.md) uses the RSM3 bases.
The [RSM4 outer extractor](../../verification/Review/RSM4/Knowledge.lean)
allows any public scalar fixed by the first stamp. The [Recovery extractor](../../verification/Review/RSM4/Extract.lean)
uses the low 128 state bits and proves extraction through the bridge
to the original opening predicate.

## Proof release

The prover uses distinct positions and allows low-bit pairs in every
stage. It checks a nonzero mask multiplier, excludes one in the last
9, 5 or 2 coordinates of each OOD point in stages one, two and three
respectively, and rejects fold challenges equal to zero, one or the
head of an incoming projected point. It sends the last 96 terminal
values. Only the verifier solves for the omitted 32 and rejects a
singular system. There is no runtime privacy rank test or resampling
based on rank. The 13 mask prefix counts remain
`520,260,130,69 / 520,260,130,65 / 272,144,88,60,50`.

## Packing

The committed word contains 1,048,576 field elements. The layout reserves
the first 16,384, uses 981,904 private pairs, 693 mask addresses outside
the prefix, 114 pads and three bridge helpers. This leaves 49,478 unused
elements. The public statement has 200 bytes. Its 13 packed elements are
restored from public input. The [placement test](../../src/composition/recovery.rs)
compares the placed witness with a dense evaluation.
