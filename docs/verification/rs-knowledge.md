# RSM2 knowledge soundness

## Start with the protocol

Run `./check rs-knowledge` and open [Typed.lean](../../verification/Boundary/Typed.lean).
The [Lean audit](../../verification/AuditTyped.lean) lists the definitions
to read. This check is independent of byte replay and Rust extraction.

For any adaptive run of at most *q* calls, the probability that **any**
accepted transcript in its log fails to yield a valid opening is at most
`q / 2^128 + 4 q (q + 1) / 2^256`. The budget covers the entire run,
including verification. A structured trial can supply many field elements
in one call. A position query returns a work tag and an ordered sample
of distinct positions. The byte sampler and its exhaustion behavior
are outside this model. A Merkle compression costs one call.

A rule binds the 200 public bytes using the history strictly before the
first inner or bridge trial for that branch. The adversary can choose
which branch to submit after seeing all answers. Relating the Rust
parser and streaming hash to this experiment is a separate obligation.

## How does extraction work?

1. The acceptance relation checks replay under every interpretation of
   the masked inner messages. Save the three roots, fold paths and final
   column from verification. The 27 entry and five final equations
   determine the 32 missing coordinates alongside the 96 supplied.
2. Index the completed Merkle compression log. The
   [backward pass](../../verification/Boundary/BackwardPass.lean) uses
   no new oracle calls or prover rewinds.
3. Recover partial words from the three Merkle roots. The log argument
   proves that, outside the charged events, these words agree with
   the earlier snapshots used in the soundness proof. The extractor
   can wait for the completed log.
4. Work backwards through the [three stages](../protocol/rs.md).
   At each stage the recovered child and the fold path select the
   agreement set. Use that set to decode each parent lane. The
   [list bounds](../../verification/Ironwood/Outer/ReedSolomon.lean) control error
   probabilities. The algorithm never enumerates those lists.
5. Restore the packed witness using the placement, then extract the
   original transfer using the circuit certificate.

The [normalized additive basis](../../verification/Ironwood/Outer/Additive.lean)
multiplies the normalized vanishing factors selected by the bits of
each coefficient index. Its elements have distinct degrees from zero
to *k* − 1. Lean proves that the resulting linear map is invertible.
The [decoder](../../verification/Ironwood/Outer/ReedSolomon.lean)
returns to those coordinates after polynomial recovery.

## What is counted?

[`Typed.counted`](../../verification/Boundary/Typed.lean)
starts after verification, including its terminal solve. For *h* Merkle
log entries the bounds are 1,152 *h* index edges, 7,733,245 reverse
probes and 342 witness reads.
Once the [backward pass](../../verification/Boundary/DecodeInventory.lean)
starts, it charges these 64 full-field column decodes, even if transfer
conversion fails.

| Stage in reverse order | Positions per word | Degree below | Decodes |
|---|---:|---:|---:|
| 3 | 131,072 | 128 | 32 |
| 2 | 262,144 | 4,096 | 16 |
| 1 | 1,048,576 | 65,536 | 16 |

These are mathematical operations. Implementing and pricing the solvers,
basis conversion, support selection and field arithmetic remains a human
review task. This is not a machine-time or memory bound.
