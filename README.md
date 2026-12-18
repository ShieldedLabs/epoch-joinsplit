# Epoch JoinSplit

A Rust prover and verifier for **Orchard Recovery JoinSplit**, with a Lean
specification of the transaction, a certified binary circuit and proofs
of the protocol’s security properties under explicit oracle models.

[Lean sources](lean/README.md) · [Protocol](docs/protocol/recovery.md) · [Verification](verification/README.md) · [Benchmarks](benchmarks/README.md)

> **Research software.** The test spending key is public. Never use this
> implementation for real funds or private transactions.
> [What the proofs cover](SECURITY.md)

## Prove one transfer

The [example](examples/transfer.rs) spends two notes worth **9 + 5**, creates
two notes worth **7 + 6** and releases **1** from the pool.
The [fixture](fixtures/recovery/README.md) supplies the witness. The verifier
receives a 200-byte public statement and the proof.

Install [rustup](https://rustup.rs/) and [elan](https://github.com/leanprover/elan).
Run both commands from the repository root.

```sh
./check prepare
cargo run --release --locked --example transfer
```

Both toolchains are pinned. Preparation builds the Lean circuit exporter and
packs its output into `circuits/recovery.bin`. Run it once per circuit version.

On success the example prints **Verified Recovery JoinSplit** and the proof
size. Each attempt uses fresh randomness. The [sender checks](docs/protocol/recovery.md#proof-release)
can refuse an attempt before releasing a proof. The example reports the error
and stops.

## What Lean proves

The [circuit](docs/verification/circuit.md) and the [transaction rules](lean/Spec/RecoveryJoinSplit.lean)
agree in both directions.

The [Recovery theorems](docs/verification/knowledge.md) use a **typed random oracle**.
Extraction, honest acceptance and statistical zero knowledge refer to the same
checked circuit and key.

| Question | Result |
| --- | --- |
| Can an accepted proof fail to yield a valid transfer opening? | The probability of acceptance with extraction failure is at most q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶ for q total prover and verifier calls. |
| Can an honest attempt fail? | Given a satisfying witness and covering placement, refusal or rejection costs at most 690 / 2¹²⁸ + h / 2²⁵⁶ per attempt for h prior calls. |
| Is the full proof zero knowledge? | Yes. For one attempt and up to 2⁶³ adaptive observer calls, [distinguishing advantage](docs/verification/knowledge.md#statistical-zero-knowledge) is at most 977 / 2¹²⁸. This includes refusal. |

The [security boundary](SECURITY.md#recovery) explains the oracle assumptions,
the absence of a simulator runtime bound and the remaining gap to compiled
Rust and concrete hashing.

## Review the proofs in Lean

Start with [AuditContract.lean](verification/AuditContract.lean) for the full
proof system. It checks the circuit, the [inner reduction](verification/Boundary/InnerSoundness.lean),
the [outer argument](verification/Ironwood/Outer/ReedSolomon.lean), the
[composed protocol](verification/Review/Protocol/Load.lean) and the
[ideal compression result](verification/AuditCompression.lean).

For circuit correctness alone, [Circuit.lean](verification/Review/Circuit.lean)
puts the generic R1CS, the JoinSplit predicate and the witness bridge together.
[The proof](verification/Review/Proof/Circuit.lean) constructs the checked key
and decoder. The [source map](lean/README.md) links to each implementation.

Run `./check proofs` to check the statements and audit their axioms.
The [verification guide](verification/README.md) also covers the translated
Rust verifier and the optional offline readers.
