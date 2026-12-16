# Recovery with ordinary Reed–Solomon

RSM1 uses ordinary Reed–Solomon codes throughout. Public setup is empty.
The prover and verifier use the same pinned circuit, stage parameters
and public statement encoding. The wire tag is `RSM1`.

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
| 1 | 65,536 | 20 | 16 | 0 | 1, 1, 1, 1 | 56 | 12 / 18 |
| 2 | 4,096 | 18 | 16 | 2 | 1, 1, 1, 1 | 38 | 12 / 18 |
| 3 | 128 | 17 | 32 | 27 | 3, 3, 3, 3, 5 | 11 | 15 / 18 |

The first two agreement thresholds are 268,407 and 33,643. The final
threshold is 134, below the Johnson agreement threshold since
134² < 2¹⁷ × 127. Any 128 matching positions determine the polynomials
in all lanes. The extra out-of-domain points are intended to distinguish
the larger list of candidates. This is an extraction parameter choice.
Privacy separately requires freedom in the joint view after the additional
evaluations.

## Transcript

The parameter digest uses `epoch-ironwood/RSM1/rs/v1` and the
[stage metadata](../../src/outer/mod.rs). The [channel](../../src/transcript/channel.rs)
binds the wire tag, kernel digest, parameter digest and inner work bits.
The domain strings in the transcript and blinding code are fixed protocol
inputs. Changing them would invalidate the published vector.
The first root precedes inner challenges and carries no entry answers.
The public mask weights and the private masks each cover 3,362 marked
addresses in increasing order.

## Wire

The [wire layout](../../src/composition/wire.rs) uses the counts above. The fixed prefix through
the first root, mask evaluation and mask nonce occupies 1,972 bytes. The
last stage sends 96 terminal coefficients and 31 lane values per opened
position. The maximum is 82,636 bytes and the length is 12 modulo 32.
Run `python3 benchmarks/codes/recovery.py` to reproduce the cost calculation.

With the [fixture](../../fixtures/recovery/README.md) and 32 private seed
bytes all equal to 0x5a, the [test vector](../../fixtures/recovery/rsm1.txt)
has 79,148 bytes. Run `./check integration` after `./check prepare` to
reproduce this vector. These tests cover execution and rejection cases.
End-to-end extraction and zero knowledge for RSM1 remain open.

## Packing

The committed word contains 1,048,576 field elements. The layout reserves
the first 16,384, uses 981,904 private pairs, 1,652 mask addresses outside
the prefix, 114 pads and three bridge helpers. This leaves 48,519 unused
elements. The public statement has 200 bytes. Its 13 packed elements are
restored from public input. The [placement test](../../src/composition/recovery.rs)
compares the placed witness with a dense evaluation.
