# Verification boundary

This is research software. Do not use it to protect funds or private
transaction data.

## Circuit soundness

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

Lean [constructs one packed assignment](lean/Proofs/Recovery/Completeness.lean)
for the transaction, keys, notes, expansions, balance, paths and both
Poseidon permutations with their arithmetic children. It also places
the fixed-base, variable-base and private point batches on that assignment.
For the five Sinsemilla chains, Lean proves the local gates of all 2,415
frame invocations and the physical copy equations for their inputs,
internal connections and results. Lean also proves the 510 return bits for
each of the nine fixed-base multiplications and places all eight final
blinding additions with their arithmetic children and caller connections.
The viewing keys share one cached square. Lean places that square and
the six others for notes and nullifiers on the same assignment.
Constructing a single satisfying packed witness for every valid opening
remains open. The loader, serializer, allocator and witness generator are
outside the circuit theorem.

## Proof system

The [inner theorem](docs/verification/inner.md) fixes the statement and
assignment before the adversary runs. It charges errors to distinct trials
in an ideal tagged experiment. A verifier accepting a serialized proof does
not by itself supply the fixed assignment required by that theorem.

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

The [honest Recovery prover](verification/Review/RecoveryComplete.lean)
uses this same typed verifier. Start with a satisfying circuit witness,
a covering placement and any fixed private pads, helpers and mask.
For a uniform session identifier and n prior calls, refusal or rejection
costs at most 289 / 2¹²⁸ + n / 2²⁵⁶. The [proof](review/Recovery.md)
includes the inner and bridge searches and all outer stages. This sender
has no rank guard. Constructing a satisfying witness for every valid
transfer remains open.

The [adaptive comparison](verification/Review/RecoveryObserver.lean)
allows prior responses to determine the statement, witness and placement.
The observer can query again after seeing the session identifier and
either the proof or refusal. Replacing structured sender draws with
independent samples costs at most the prior call bound divided by 2²⁵⁶.
Both experiments retain cached compression and use the witness.
[Simulating both searches](verification/Review/RecoveryHybrid.lean)
while keeping the real outer word costs at most twice that bound in total.

The [checked system](review/System.md) gives all three guarantees for one
sender and verifier. The binary equations on the returned key are equivalent
to packed satisfaction. The honest input condition checks those equations
after clearing omitted pairs. A covering placement preserves every satisfying
assignment. [Lean also proves](verification/Review/System.lean) that the
returned verifier equals the high-level algorithm on the returned key.
The [simulator](verification/Review/Sampler.lean) draws a finite outcome
before the observer resumes. Its running time is unbounded by the theorem.

The [guarded Recovery algorithms](verification/Review/RankSession.lean)
cover the full attempt on the shared typed oracle. The sender samples all
inner and bridge challenges and withholds proofs that fail the public rank
check. With a covering placement and satisfying witness, a fresh attempt
fails to release an accepting proof with probability at most 9.216%.
For simulation the observer can use prior answers to choose the statement,
placement and witness. Every possible first-phase state must select a
covering placement and satisfying witness. The observer keeps that state
and receives the identifier and either a proof or a refusal. The prior
call bound plus a uniform bound on later calls may total up to 2⁶³.
The [witness-free simulator](verification/Review/RankSimulation.lean)
preserves the prior history even on refusal. The difference in positive
response probabilities is at most 3561 / 2¹²⁸, or 3560 / 2¹²⁸ for fixed
sender inputs. Neither side conditions on release.

The [unguarded Recovery comparison](verification/Review/RecoveryPrivacy.lean)
starts with an empty history. The simulator takes no witness and samples
the inner and bridge searches. It reconstructs the full proof and oracle
history from the field disclosure and three commitment trees. The real
observer may query after release or refusal, with up to 2⁶³ calls on
release. The simulated score counts only releases. The difference is
bounded by 9.216%, including all real refusals and the conservative rank
estimate. This does not establish negligible distinguishing advantage.
With the stamp, entry evaluations and mask fixed before sampling private
seeds, the [searches alone](verification/Review/PrefixObserver.lean)
admit exact simulation on any prior oracle cache.

The [single-oracle theorem](verification/Boundary/Compression.lean) takes
arbitrary proof bytes. The adversary, transcript and Merkle checks share one
ideal random compression function. Fix the certified circuit, layout and
domain digest before the attack. For `q` adversary calls and `N = q + 2^20`,
the same joint failure event has probability at most
`N / 2^128 + 8 N (N + 1) / 2^256`. The verifier allowance is included in
`N`. Extraction sees the ordered first-answer history. The theorem gives no
time bound for that computation.

The [Rust theorem](verification/Rust/Prepared.lean) covers successful calls
to the translated verifier, including the outer stages and final equation.
It assumes circuit preparation, dimensions and the [circuit pairing](verification/Rust/Application.lean).
The [review guide](docs/verification/compression.md) lists the precise hypotheses
and representation assumptions. Concrete BLAKE3 and compiled machine code
remain outside this result.

For the [standalone outer prover](verification/Review/Prove.lean), Lean
proves acceptance on release for a true linear claim. One uniformly
sampled 256-bit public state names the attempt. Each stage uses its own
typed context and commitment root. [Challenge replacement](verification/Review/Games.lean)
changes the expectation of any observation in [0,1] by at most the
prior query count divided by 2²⁵⁶. Both games use the witness and retain
the compression oracle.

For a checked covering placement and satisfying witness,
[honest outer acceptance](verification/Review/JointComplete.lean) allows
the inner and bridge challenges to depend on the first stamp and entry
evaluations. From a prior history of length n, refusal or rejection costs
at most 255 / 2¹²⁸ + n / 2²⁵⁶. This covers the outer verifier only.

The [joint simulation](verification/Review/JointPrivacy.lean) starts with
an empty history. The observer sees the inner ciphertext and responses
and may query the typed oracle adaptively after the attempt. For at most
2⁶³ calls on release, the comparison costs at most 9.216%. This loose
bound charges [rank failure](verification/Review/PositionLoss.lean) for
uniform distinct positions to privacy. The real observation includes refusals and
the simulated score counts only releases.

The [guarded variant](verification/Review/GuardedJoint.lean) withholds
the proof on rank failure. Both sides include refusals and allow up to
2⁶³ adaptive calls in total before commitment and after either outcome.
The observer may retain its state across the attempt. Sender inputs are
fixed before the first call. The advantage is at most
7560 / 2¹²⁸. With uniform mask weights and multiplier, the honest
failure bound is 9.216% + n / 2²⁵⁶ for a prior history of length n.
This [upper bound](review/Guarded.md) includes rank failure.
Both outer-only simulations fix the inner tape and three bridge scalars
with a nonzero response challenge. The full guarded experiment above
samples these challenges on the shared oracle.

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
honest rejection bound. The [implementation review](docs/verification/rank.md)
still needs to relate Rust to this sender, including the optimized
position checks. Seed expansion, Fiat–Shamir and concrete BLAKE3 security
remain outside this privacy result.

For both high-level guarantees, run `./check security` and follow
the [outer](review/Outer.md) or [Recovery](review/Knowledge.md) guide. The [reference audit](verification/AuditTyped.lean)
expands the internal construction for maintainers. See the
[compression](verification/AuditCompression.lean) and [Rust](verification/AuditRust.lean)
audits for the exact single-oracle statements. The raw-compression privacy
and completeness definitions in [Security.Recovery](lean/Security/Recovery.lean) remain targets.

The fixture spending key and deterministic regression seed are public test
inputs. The example generates fresh proving randomness on each invocation.
