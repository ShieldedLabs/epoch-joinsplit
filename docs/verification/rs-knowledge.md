# RSM2 knowledge soundness

## Start with the protocol

Run `./check rs-typed` and open [Typed.lean](../../verification/Boundary/Typed.lean).
The [Lean audit](../../verification/AuditTyped.lean) lists the definitions
to read. This check is independent of byte replay and Rust extraction.

For any adaptive run of at most *q* calls, the probability that **any**
accepted transcript in its log fails to yield a valid opening is at most
`q / 2^128 + 4 q (q + 1) / 2^256`. The budget covers the entire run,
including verification. A structured trial can supply many field elements
in one call. A Merkle compression costs one call. These units differ from
the byte theorem below.

The verifier checks a transcript relation, including replay under every
interpretation of the masked inner messages. It already reconstructs the
terminal column. Keep that result and the checked roots and fold paths.
The [shared backward pass](../../verification/Boundary/BackwardPass.lean)
then needs only the public statement and completed Merkle log. Its cost
starts at step 3 below, plus indexing. No assumption grants access to a
committed word or a valid decoding.

## Add the streaming verifier

Run `./check rs-knowledge` from the repository root. The
[audit](../../verification/AuditRSKnowledge.lean) prints
[`Ironwood.Boundary.RSM2.end_to_end`](../../verification/Boundary/EndToEnd.lean)
and checks its dependencies. No Rust build or circuit artifact is needed.

The [agreement audit](../../verification/AuditAgreement.lean) compares
both experiments on a common probability space. For nontrivial budgets
the byte view has exactly its original distribution. Except within the
byte theorem’s error bound, acceptance gives a typed replay on the same
statement and both extractors return the same valid transfer.

## What does acceptance imply?

Fix a certified Recovery circuit, a checked placement of the private
values and pads, and an initial chaining value. An adversary can ask
up to *q* adaptive queries to the [random compression function](../../lean/Security/Experiment.lean)
and then choose a 200-byte public input and arbitrary proof bytes.
The streaming Lean verifier uses the same function and at most 2²⁰ calls.
It rejects proofs larger than 83,564 bytes.

Let *n* = *q* + 2²⁰. The probability that the verifier **accepts and
the specified extractor fails** is at most

```text
n / 2^128 + 8 n (n + 1) / 2^256.
```

Success means the extractor returns a private transfer satisfying
[`RecoveryJoinSplit.opens Orchard.parameters`](../../lean/Spec/RecoveryJoinSplit.lean)
for a statement that decodes from and re-encodes to the exact public
input. This includes SigHash. The bound is on the joint event over
the experiment. Conditioning on acceptance would require dividing by
the acceptance probability.

The [RS encoder](../../verification/Ironwood/Outer/Profile.lean)
is deterministic. The shared experiment has a setup argument, so the
wrapper supplies a fixed dummy value that neither the encoder nor
the seed function reads. There is no setup exception or setup input
in the RS statement or extractor encoding.

## How does extraction work?

1. Index the completed first-answer log, including the verifier's calls.
   Replay the relevant transcript challenges to recover the roots, fold
   paths and terminal data. There are no new oracle calls or prover rewinds.
2. Solve the 32 missing coordinates of the final column using the 27
   entry equations and five final equations. The proof supplies the
   other 96 coordinates.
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

[`RSM2.counted`](../../verification/Boundary/EndToEnd.lean)
covers every input and history, including malformed proofs. For *h*
log entries the bounds are 1,152 *h* index edges, 1,535 forward probes,
one terminal system, 7,733,245 reverse probes and 342 witness reads.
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

The [sampler estimate](../../verification/Boundary/Exhaustion.lean)
is separate. For one uniform tape of 64 draws, exhaustion probabilities
are bounded by 2⁻⁹³, 2⁻²⁸⁵ and 2⁻⁷⁰¹ respectively. The adaptive estimate
multiplies each by *n*. Exhaustion rejects. These bounds alone do not
establish honest completeness.

## How to audit the profile

Start in [Review.lean](../../verification/Review.lean). Section A identifies
the theorem and its model. Section B identifies what an implementation of
the extractor must price. Section C lists what to compare with a deployed
verifier. The sources are ordinary modules of the verification package.

The audit compares the import graph with [the module list](../../verification/rs-knowledge-modules.txt),
checks the parameters and the public claim against the streaming verifier and
counted extractor, and permits only Lean's usual propositional
extensionality, classical choice and quotient soundness axioms.

Run `./check prepare` and then `./check rs-placement` to test the
actual Rust placement against the circuit and the Lean mask layout.
This checks one export. The theorem quantifies over certified circuits
and checked placements.

The [privacy placement adapter](../../verification/Boundary/PrivacyPlacement.lean)
also uses the circuit coverage check and a satisfying witness. Lean
proves that trimming omitted witness pairs preserves the statement,
that the packed witness, 114 pads and three helpers are read back
correctly, and that adding the 3,597 masks leaves those reads unchanged.
Each mask lands in the designated slot in increasing address order.
These extra premises are only needed for the honest sender adapter.

Full correspondence with the Rust
verifier, the loader and the concrete hash is outside its scope.
See the [separate privacy analysis](rs-rank.md) for the rank condition.
