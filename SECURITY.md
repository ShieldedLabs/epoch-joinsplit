# Verification boundary

This is research software. Do not use it to protect funds or private
transaction data.

## Circuit soundness

The [transaction relation](lean/Spec/RecoveryJoinSplit.lean) describes the
public statement and what counts as a valid opening. Given a certificate and
a satisfying assignment, [the theorem](lean/Proofs/Recovery/Soundness.lean)
extracts such an opening. The [checker](lean/Proofs/Recovery/Check.lean)
certifies a concrete layout and compares its encoding with the local circuit
file. The Rust code checks the [pinned digest](fixtures/recovery/kernel.blake3).

The five local Sinsemilla computations have [completeness proofs](lean/Proofs/Recovery/Completeness.lean).
Constructing a single satisfying packed witness for every valid opening
remains open. The loader, serializer, allocator and witness generator are
outside the circuit theorem.

## Proof system

The [inner theorem](docs/verification/inner.md) fixes the statement and
assignment before the adversary runs. It charges errors to distinct trials
in an ideal tagged experiment. A verifier accepting a serialized proof does
not by itself supply the fixed assignment required by that theorem.

In the [RSM2 experiment](verification/Boundary/Reference.lean) an adaptive
adversary submits 200 public bytes and typed prover messages. The verifier
draws challenges from the same oracle, checks the openings and computes
the final column. Lean proves that success supplies the replays needed
for extraction, including every interpretation of the inner pads.

Structured trials bind the full statement in their keys. Merkle
compression occupies a separate random domain. A masked inner key
includes a function of possible pads. These are intermediate objects used in the
[typed proof](docs/verification/rs-knowledge.md).

For a certified circuit and any fixed layout shared by verification
and extraction, the probability of
acceptance together with failure to recover a transfer opening those
exact bytes is at most `q / 2^128 + 4 q (q + 1) / 2^256`. Count every
oracle call, including retries and verification, in `q`. The
[operation inventory](docs/verification/rs-knowledge.md) starts after
verification and leaves solver costs to human review.

The [single-oracle theorem](verification/Boundary/Compression.lean) takes
arbitrary proof bytes. The adversary, transcript and Merkle checks share one
ideal random compression function. Fix the certified circuit, layout and
domain digest before the attack. For `q` adversary calls and `N = q + 2^20`,
the same joint failure event has probability at most
`N / 2^128 + 8 N (N + 1) / 2^256`. The verifier allowance is included in
`N`. Extraction sees the ordered first-answer history. The theorem gives no
time bound for that computation.

The [Rust theorem](verification/Rust/Knowledge.lean) proves this bound
**conditional on suffix correspondence**. The production frame reader,
public absorption, first entry binding, inner transcript, algebraic replay,
bridge and final length check are connected. Successful execution from the outer stages
through the terminal equation must match the Lean continuation and its
history. The [review guide](docs/verification/rs-compression.md)
lists the unproved call sites and representation assumptions. This does
not prove security for the concrete BLAKE3 function or compiled machine code.

The [privacy theorem](verification/AuditRSM2.lean) assumes a satisfying
assignment, a covering placement, an ideal challenge tape and an ideal
oracle for stage- and position-tagged leaves. Internal compression may be
any public deterministic function. Both experiments include rejection.
The probability of an honest abort remains open. The [deterministic rank
check](docs/verification/rs-rank.md) must implement the three conditions
in Lean's `Plan.Check`. That correspondence requires human review.

See the [typed](verification/AuditTyped.lean), [compression](verification/AuditCompression.lean)
and [Rust](verification/AuditRust.lean) audits for the exact statements.
The raw-compression privacy and completeness definitions in
[Security.Recovery](lean/Security/Recovery.lean) remain targets.

The fixture spending key and deterministic regression seed are public test
inputs. The example generates fresh proving randomness on each invocation.
