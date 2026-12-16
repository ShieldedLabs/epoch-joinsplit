# Epoch JoinSplit

A research implementation of **Orchard Recovery JoinSplit**. The circuit checks
that two input notes can be spent, two output notes are formed correctly, and
the signed balance agrees with the public transaction. A Rust prover and
verifier run the complete protocol using ordinary Reed–Solomon codes.

[Transaction specification](lean/README.md) · [Circuit proof](docs/verification/circuit.md) · [Inner proof](docs/verification/inner.md) · [RS protocol](docs/protocol/rs.md) · [Benchmarks](benchmarks/README.md)

## Run one transaction

Use Rust via rustup and Lean via elan. Both toolchains are pinned. The first
Lean build downloads dependencies and compiles the circuit exporter.
Run these commands from the repository root.

```sh
./check prepare
cargo run --release --locked --example recovery -- 8 1
```

The example loads the circuit, constructs a witness, generates one proof with
eight prover workers, and verifies it twice with different worker counts.
The [public test fixture](fixtures/recovery/README.md) spends notes worth 9 and
5, creates notes worth 7 and 6, and releases 1 from the pool. Its spending key
is public. Never use it for real funds.

For single-transaction latency, read `load_to_first_proof_ms` on stderr.
This includes preparation through serialization and stops before verification.
The CSV on stdout breaks down proving time and reports proof size.

## Verification status

**Experimental.** The Lean results cover specific mathematical statements.
There is no end-to-end security or zero-knowledge theorem for the Rust system.

| Component | What is established |
| --- | --- |
| [Circuit](lean/Proofs/Recovery/Soundness.lean) | Every satisfying witness for the certified circuit yields a transfer that opens the same public statement. Full circuit completeness remains open. |
| [Batched evaluation](lean/Proofs/Recovery/Batched.lean) | Grouping pins by source word and processing consecutive frame invocations in batches preserves the modeled equations. |
| [Inner reduction](verification/Boundary/InnerSoundness.lean) | Lean bounds the error of the tagged inner reduction for a fixed statement and packed assignment in the ideal experiment. |
| [Knowledge from a typed transcript](verification/Boundary/Typed.lean) | Lean checks backwards extraction against adaptive Fiat–Shamir trials and a separate random Merkle compression function. |
| [Knowledge from proof bytes](verification/Boundary/EndToEnd.lean) | For the Lean RSM2 byte verifier, Lean bounds the probability of acceptance without recovering a valid transfer from the completed random compression log. |
| [Privacy](verification/Privacy/RSEndToEnd.lean) | For a satisfying assignment and covering placement, Lean bounds the distinguishing advantage including rejection in the ideal challenge and Merkle model. |

Start with [the typed theorem](verification/Boundary/Typed.lean) and its
[Lean review guide](verification/AuditTyped.lean). For the additional
argument from the streaming verifier, follow [the byte review](verification/Review.lean).
The Rust prover checks rank before release. The optional `rs-privacy-trial` feature also replays the
[full randomized check](docs/verification/rs-rank.md).

See [the verification boundary](SECURITY.md) for assumptions and open questions.

## Reproduce the checks

| Command | What it checks |
| --- | --- |
| `./check circuit` | Rebuilds the circuit proofs, audits axioms and matches the generated circuit byte for byte. Run after preparation. |
| `./check inner` | Builds the inner reduction and audits its dependencies. |
| `./check rs` | Audits the fixed-word RS proof and its dependency list. |
| `./check rs-typed` | Checks typed knowledge soundness, the shared backwards extractor and its costs independently of the byte verifier. |
| `./check rs-knowledge` | Checks the joint failure bound, verifier limits, extraction inventory and agreement with the typed proof. |
| `./check rs-placement` | Checks the Rust allocation against the circuit, transfer addresses and mask layout after preparation. |
| `./check rs-privacy` | Checks the ideal privacy theorem, rank tests and full trial on the fixture after preparation. |
| `./check proofs` | Builds the verification package and audits circuit, inner, RS knowledge and privacy theorems. |
| `./check arithmetic` / `./check rust` | Re-extracts and checks selected Rust kernels. Requires [AArch64 and Aeneas](docs/verification/rust.md). |
| `./check integration` | Exercises the Rust implementation, deterministic proof vector, altered inputs and rejection cases. Run after preparation. |
| `./check pricing` | Checks the RS schedule and calculates wire costs with Python 3. |

The [Rust example](examples/recovery.rs) is the shortest tour of the API.
The [inner paper](docs/protocol/inner.pdf) explains the reduction. The
[Lean guide](lean/README.md) maps each transaction rule to its proof.
