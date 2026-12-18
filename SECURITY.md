# Verification boundary

This is research software. Do not use it to protect funds or private
transaction data.

The [verification guide](verification/README.md) explains how to reproduce
each check. The circuit theorem, typed oracle proofs and translated Rust
result have different hypotheses. No theorem here establishes end-to-end
security for the compiled Rust system.

| Review question | Scope |
| --- | --- |
| Does the circuit enforce the transaction rules? | [Circuit soundness and completeness](#circuit-soundness-and-completeness) |
| What does the typed oracle model guarantee? | [Recovery](#recovery) |
| How far does extraction extend to serialized proof bytes? | [Compression and Rust](#compression-and-rust) |
| Which assumptions change in the component proofs? | [Separate experiments](#separate-experiments) |

The fixture spending key and deterministic regression seed are public test
inputs. The [example](examples/transfer.rs) generates fresh proving randomness.

## Circuit soundness and completeness

[Circuit.lean](verification/Review/Circuit.lean) defines the circuit and
[transaction](lean/Security/Opening.lean) witness relations and the bridge
between them. The circuit checks both `(Aw) ⊙ (Bw) = Cw` and `Dw = 0`
over the binary field, where D is the copy matrix. The same decoder works for every
public input. Every satisfying assignment decodes to a valid transfer for
the supplied 200 bytes. Every valid transfer has a satisfying assignment
that decodes to it. [Lean checks both directions](verification/Review/Proof/Circuit.lean)
for every successful read of [the circuit](verification/Review/Circuit.lean).
[`loadSession_reads_circuit`](verification/Review/ProofSystem.lean) proves that
the session uses those matrices. [`solves_iff_satisfies`](verification/Review/Proof/Circuit.lean)
proves that its packed witness satisfies the proof system's relation exactly
when the same bits satisfy the circuit for the same public bytes.

Section 4 selects `circuits/recovery.iwk`. The [checker](lean/Proofs/Recovery/Check.lean)
certifies the compiled layout and compares its encoding byte for byte with that
file at runtime. Its [digest](fixtures/recovery/kernel.blake3) identifies the circuit in
the transcript. The Rust deployment loader checks a [second digest](fixtures/recovery/packed.blake3)
before decoding the precompiled image and checks the source identity inside it.
The packer and its correspondence to the certified export are trusted.
`./check review` reproduces the image and compares the two decoded circuits.

The checker covers all
4,528 active frame invocations and all nonempty lanes of the 70,578
stored copy ports. The [proof](docs/verification/circuit.md) also covers
padding. The loader, serializer, allocator and Rust witness generator
are outside the circuit theorem.

## Recovery

On successful loading, [`loadSession`](verification/Review/ProofSystem.lean)
gives three guarantees for one checked circuit and key in the typed
random oracle model.

- **Extraction.** Acceptance without extracting a valid opening costs at
  most `q / 2^128 + 4q(q + 1) / 2^256` for q total prover and verifier calls.
  `WitnessKnowledge` gives the same probability bound for recovering the full
  R1CS assignment and decoding a valid transfer for the submitted bytes.
  The extraction cost bound applies only to the transfer payload.
- **Honest acceptance.** For a satisfying witness and a covering placement,
  refusal or rejection costs at most `690 / 2^128 + h / 2^256` per attempt
  with h prior typed queries.
- **Statistical zero knowledge.** With up to 2⁶³ adaptive observer queries
  in total, distinguishing advantage for one attempt is at most
  `977 / 2^128`. The observer can choose a covering placement, public input
  and satisfying witness after its prior queries. It can query again after
  seeing the trial identifier and either a proof or a refusal.

The [simulator](verification/Review/Protocol/ZeroKnowledge.lean) receives the
placement, public input, prior log and trial identifier. It samples the
outcome and continued log before the observer resumes. It uses no witness
and preserves every prior reply. Lean proves existence of a finite sampler
without a runtime bound. The [proof guide](docs/verification/knowledge.md#statistical-zero-knowledge)
explains the error terms. The theorem covers a single attempt. Applications
that retry or compose attempts need their own analysis.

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
