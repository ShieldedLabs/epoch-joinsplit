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

Start with two Lean files. Both use the same binary R1CS with linear copy
constraints and the same 200 public bytes.

1. [Circuit.lean](verification/Review/Circuit.lean) defines satisfaction, expands
   the JoinSplit specification and states both directions of the witness
   bridge. Section 4 names `circuits/recovery.iwk`. [The proof](verification/Review/Proof/Circuit.lean)
   covers every successful read and proves that the proof system interprets
   the equations the same way for every witness.
2. [ProofSystem.lean](verification/Review/ProofSystem.lean) takes a satisfying
   witness through the prover and verifier. In the reverse direction, it
   bounds the chance of accepting without recovering a satisfying witness
   that decodes to a valid transfer. The file ends with the checked session
   and its typed random oracle guarantees.

[AuditContract.lean](verification/AuditContract.lean) checks both files and
links the [inner reduction](verification/Boundary/InnerSoundness.lean),
[outer argument](verification/Ironwood/Outer/ReedSolomon.lean),
[composed verifier](verification/Review/Verifier.lean) and
[ideal compression result](verification/AuditCompression.lean).

Run `./check proofs` to check the statements and audit their axioms.
The [verification guide](verification/README.md) also covers the translated
Rust verifier and the optional offline readers.
