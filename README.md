# Epoch JoinSplit

A Rust prover and verifier for **Orchard Recovery JoinSplit**, with a Lean
specification of the transaction, a certified binary circuit and proofs
of the protocol’s security properties under explicit oracle models.

[Transaction rules](lean/README.md) · [Protocol](docs/protocol/recovery.md) · [Verification](verification/README.md) · [Benchmarks](benchmarks/README.md)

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

## Review the guarantees

Lean proves that the [circuit](docs/verification/circuit.md) and the
[transaction rules](lean/Spec/RecoveryJoinSplit.lean) agree in both directions.

The Rust example uses [RSM4](docs/verification/rank-free.md). Lean checks
extraction and honest acceptance for the RSM4 typed verifier. Its full
zero-knowledge proof is still in progress.

The [RSM3 system](verification/Review/Contract.lean) gives three guarantees
for one sender and verifier sharing a **typed random oracle**.

| Guarantee | Bound |
| --- | --- |
| Knowledge extraction | Acceptance without extracting a valid opening has probability at most q / 2¹²⁸ + 4q(q + 1) / 2²⁵⁶, counting prover and verifier calls in q. |
| Honest acceptance | For each valid opening there is a witness with success probability at least 90.784% on a fresh attempt. Refusal and rejection both count as failure. |
| Zero knowledge | With at most 2⁶³ adaptive calls, distinguishing advantage is at most 3561 / 2¹²⁸. The theorem gives no simulator runtime bound. |

The [translated Rust verifier](docs/verification/compression.md) has a separate,
conditional extraction result. End-to-end security and zero knowledge for
the compiled Rust implementation remain open.

Run `./check security` to collect the exact definitions used by the theorem.
Read `target/system.md` and `target/system-verifier.md`, or follow the
[verification guide](verification/README.md) to build one offline HTML file.
No circuit preparation is required.
