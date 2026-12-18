# Verification boundary

> **The Rust implementation uses RSM4.** Its typed-oracle proofs cover
> extraction, honest acceptance and statistical zero knowledge.
> The guarded system and translated Rust results describe RSM3.

This is research software. Do not use it to protect funds or private
transaction data.

The [verification guide](verification/README.md) explains how to reproduce
each check. The circuit theorem, typed oracle proofs and translated Rust
result have different hypotheses. No theorem here establishes end-to-end
security for the compiled Rust system.

| Review question | Scope |
| --- | --- |
| Does the circuit enforce the transaction rules? | [Circuit soundness and completeness](#circuit-soundness-and-completeness) |
| Which results cover the current protocol? | [RSM4](#rsm4) |
| What does the guarded RSM3 system guarantee? | [Recovery on a typed oracle](#recovery-on-a-typed-oracle) |
| How far does extraction extend to serialized proof bytes? | [Compression and Rust](#compression-and-rust) |
| Which assumptions change in the component proofs? | [Separate experiments](#separate-experiments) |

The fixture spending key and deterministic regression seed are public test
inputs. The [example](examples/transfer.rs) generates fresh proving randomness.

## Circuit soundness and completeness

The [transaction relation](lean/Spec/RecoveryJoinSplit.lean) describes the
public statement and what counts as a valid opening. Given a certificate and
a satisfying assignment, [the theorem](lean/Proofs/Recovery/Soundness.lean)
extracts such an opening. The [checker](lean/Proofs/Recovery/Check.lean)
certifies a concrete layout and compares its encoding with the local circuit
file. Its [digest](fixtures/recovery/kernel.blake3) identifies the circuit in
the transcript. The Rust deployment loader checks a [second digest](fixtures/recovery/packed.blake3)
before decoding the precompiled image and checks the source identity inside it.
The packer and its correspondence to the certified export are trusted.
`./check review` reproduces the image and compares the two decoded circuits.

For every valid opening, Lean [constructs one packed assignment](lean/Proofs/Recovery/Completeness.lean)
with the correct public input that decodes to the original transfer.
It satisfies **every gate and copy equation**. The checker covers all
4,528 active frame invocations and all nonempty lanes of the 70,578
stored copy ports. The [proof](docs/verification/circuit.md) also covers
padding. The loader, serializer, allocator and Rust witness generator
are outside the circuit theorem.

## RSM4

On successful loading, [`loadSession`](verification/Review/RSM4/Load.lean)
gives three guarantees for one checked circuit and key in the typed
random oracle model.

- **Extraction.** Acceptance without extracting a valid opening costs at
  most `q / 2^128 + 4q(q + 1) / 2^256` for q total prover and verifier calls.
- **Honest acceptance.** For a satisfying witness and a covering placement,
  refusal or rejection costs at most `690 / 2^128 + h / 2^256` per attempt
  with h prior typed queries.
- **Statistical zero knowledge.** With up to 2⁶³ adaptive observer queries
  in total, distinguishing advantage for one attempt is at most
  `977 / 2^128`. The observer can choose a covering placement, public input
  and satisfying witness after its prior queries. It can query again after
  seeing the trial identifier and either a proof or a refusal.

The [simulator](verification/Review/RSM4/ZeroKnowledge.lean) receives the
placement, public input, prior log and trial identifier. It samples the
outcome and continued log before the observer resumes. It uses no witness
and preserves every prior reply. Lean proves existence of a finite sampler
without a runtime bound. The [proof guide](docs/verification/rank-free.md#statistical-zero-knowledge)
explains the error terms. The theorem covers a single attempt. Applications
that retry or compose attempts need their own analysis.

## Recovery on a typed oracle

This section and the component results below concern RSM3.

### Extraction

In the [typed knowledge experiment](verification/Boundary/Reference.lean) an adaptive
adversary submits 200 public bytes and typed prover messages. The verifier
draws challenges from the same oracle, checks the openings and computes
the final column. Lean proves that success supplies the replays needed
for extraction, including every interpretation of the inner pads.

Structured trials bind the full statement in their keys. Merkle
compression occupies a separate random domain. A masked inner key
includes a function of possible pads. These are intermediate objects used in the
[typed proof](docs/verification/knowledge.md).

For a certified circuit and any fixed layout shared by verification
and extraction, the probability of
acceptance together with failure to recover a transfer opening those
exact bytes is at most `q / 2^128 + 4 q (q + 1) / 2^256`. Count every
oracle call, including retries and verification, in `q`. The
[extractor bound](verification/Review/Knowledge.lean) is 2⁵⁴ abstract
units under the [circuit model](verification/Review/Cost.lean), including
decoder arithmetic. Verification and the one-time scan to index the
compression log are separate. Each retained entry takes 256 trie edges.

### Honest acceptance and zero knowledge

The [contract](verification/Review/Contract.lean) binds all three guarantees
to the same sender and verifier. Existence of a valid opening is equivalent to
satisfiability of the binary equations on the returned key. The honest
input condition checks those equations after clearing omitted pairs.
The loader checks one public placement for the whole circuit.
`System.Secure.honest` gives every valid opening a witness on that
placement with failure probability at most 9.216% on a fresh attempt.
[Lean also proves](verification/Review/System.lean) that the
returned verifier equals the high-level algorithm on the returned key.
The [simulator](verification/Review/Observation.lean) draws a finite outcome
before the observer resumes. Its running time is unbounded by the theorem.

The [guarded Recovery algorithms](verification/Review/Rank/Session.lean)
cover the full attempt on the shared typed oracle. The sender samples all
inner and bridge challenges and withholds proofs that fail the public rank
check. With a covering placement and satisfying witness, a fresh attempt
fails to release an accepting proof with probability at most 9.216%.
For simulation the observer can use prior answers to choose the statement,
placement and witness. Every possible first-phase state must select a
covering placement and satisfying witness. The observer keeps that state
and receives the identifier and either a proof or a refusal. The prior
call bound plus a uniform bound on later calls may total up to 2⁶³.
The [witness-free simulator](verification/Review/Rank/Simulation.lean)
preserves the prior history even on refusal. The difference in positive
response probabilities is at most 3561 / 2¹²⁸, or 3560 / 2¹²⁸ for fixed
sender inputs. Neither side conditions on release.

## Compression and Rust

The [single-oracle theorem](verification/Boundary/Compression.lean) takes
arbitrary proof bytes. The adversary, transcript and Merkle checks share one
ideal random compression function. Fix the certified circuit, layout and
domain digest before the attack. For `q` adversary calls and `N = q + 2^20`,
the probability of acceptance without a valid extracted opening is at most
`N / 2^128 + 8 N (N + 1) / 2^256`. The verifier allowance is included in
`N`. Extraction sees the ordered first-answer history. The theorem gives no
time bound for that computation.

The [Rust theorem](verification/Rust/Prepared.lean) covers successful calls
to the translated verifier, including the outer stages and final equation.
It assumes circuit preparation, dimensions and the [circuit pairing](verification/Rust/Application.lean).
The [review guide](docs/verification/compression.md) lists the precise hypotheses
and representation assumptions. Concrete BLAKE3 and compiled machine code
remain outside this result.

See the [compression](verification/AuditCompression.lean) and
[Rust](verification/AuditRust.lean) audits for the precise statements.
The raw-compression privacy and completeness definitions in
[Security.Recovery](lean/Security/Recovery.lean) remain targets.

## Separate experiments

### Inner reduction

The [inner theorem](docs/verification/inner.md) fixes the statement and
assignment before the adversary runs. It charges errors to distinct trials
in an ideal tagged experiment. A verifier accepting a serialized proof does
not by itself supply the fixed assignment required by that theorem.

### Recovery without the rank guard

The [honest Recovery prover](verification/Review/Sender/RecoveryComplete.lean)
uses this same typed verifier. Start with a satisfying circuit witness,
a covering placement and any fixed private pads, helpers and mask.
For a uniform session identifier and n prior calls, refusal or rejection
costs at most 289 / 2¹²⁸ + n / 2²⁵⁶. The [proof](docs/readers/Recovery.md)
includes the inner and bridge searches and all outer stages. This sender
has no rank guard.

The [adaptive comparison](verification/Review/Simulation/RecoveryObserver.lean)
allows prior responses to determine the statement, witness and placement.
The observer can query again after seeing the session identifier and
either the proof or refusal. Replacing structured sender draws with
independent samples costs at most the prior call bound divided by 2²⁵⁶.
Both experiments retain cached compression and use the witness.
[Simulating both searches](verification/Review/Simulation/RecoveryHybrid.lean)
while keeping the real outer word costs at most twice that bound in total.

The [unguarded Recovery comparison](verification/Review/Simulation/RecoveryPrivacy.lean)
starts with an empty history. The simulator takes no witness and samples
the inner and bridge searches. It reconstructs the full proof and oracle
history from the field disclosure and three commitment trees. The real
observer may query after release or refusal, with up to 2⁶³ calls on
release. The simulated score counts only releases. The difference is
bounded by 9.216%, including all real refusals and the conservative rank
estimate. This does not establish negligible distinguishing advantage.
With the stamp, entry evaluations and mask fixed before sampling private
seeds, the [searches alone](verification/Review/Simulation/PrefixObserver.lean)
admit exact simulation on any prior oracle cache.

### Outer prover

For the [standalone outer prover](verification/Review/Outer/Prove.lean), Lean
proves acceptance on release for a true linear claim. One uniformly
sampled 256-bit public state names the attempt. Each stage uses its own
typed context and commitment root. [Challenge replacement](verification/Review/Outer/Games.lean)
changes the expectation of any observation in [0,1] by at most the
prior query count divided by 2²⁵⁶. Both games use the witness and retain
the compression oracle.

For a checked covering placement and satisfying witness,
[honest outer acceptance](verification/Review/Challenges/JointComplete.lean) allows
the inner and bridge challenges to depend on the first stamp and entry
evaluations. From a prior history of length n, refusal or rejection costs
at most 255 / 2¹²⁸ + n / 2²⁵⁶. This covers the outer verifier only.

The [joint simulation](verification/Review/Challenges/JointPrivacy.lean) starts with
an empty history. The observer sees the inner ciphertext and responses
and may query the typed oracle adaptively after the attempt. For at most
2⁶³ calls on release, the comparison costs at most 9.216%. This loose
bound charges [rank failure](verification/Review/Rank/PositionLoss.lean) for
uniform distinct positions to privacy. The real observation includes refusals and
the simulated score counts only releases.

The [guarded variant](verification/Review/Rank/GuardedJoint.lean) withholds
the proof on rank failure. Both sides include refusals and allow up to
2⁶³ adaptive calls in total before commitment and after either outcome.
The observer may retain its state across the attempt. Sender inputs are
fixed before the first call. The advantage is at most
7560 / 2¹²⁸. With uniform mask weights and multiplier, the honest
failure bound is 9.216% + n / 2²⁵⁶ for a prior history of length n.
This [upper bound](docs/readers/Guarded.md) includes rank failure.
Both outer-only simulations fix the inner tape and three bridge scalars
with a nonzero response challenge. The full guarded experiment above
samples these challenges on the shared oracle.

### Privacy with ideal leaf hashing

The [privacy theorem](verification/AuditPrivacy.lean) assumes a satisfying
assignment, a checked covering placement, ideal independent field draws
and an ideal oracle for indexed leaves. The parent hash may be any public
deterministic function. Lean derives the [rank bounds](verification/Privacy/Query.lean)
from the mathematical sender, its two public position checks and the
independent field draws. For every fixed choice of positions, fold
challenges and mixing scalars, distinguishing advantage including
rejection is at most `(a + b) / 2^384 + 13 * 2^19 / 2^256`. Here `a`
bounds prior leaf queries and `b` bounds subsequent ones. With at most
`2^128` total leaf queries this is below `2^-233` per attempt. The field term
averages over uniform OOD coordinates, mask weights and the mask multiplier.
An exceptional field draw can go undetected. The theorem gives no
honest rejection bound. The [RSM3 argument](docs/verification/rank.md) relies on position
checks that the RSM4 prototype removes. Seed expansion, Fiat–Shamir and concrete BLAKE3 security
remain outside this privacy result.
