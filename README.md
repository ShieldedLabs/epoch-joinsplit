# Epoch JoinSplit

A research implementation of **Orchard Recovery JoinSplit**. The circuit checks
that two input notes can be spent, two output notes are formed correctly, and
the signed balance agrees with the public transaction. A Rust prover and
verifier run the complete protocol using ordinary Reed–Solomon codes.

[Transaction specification](lean/README.md) · [Circuit proof](docs/verification/circuit.md) · [Inner proof](docs/verification/inner.md) · [Protocol](docs/protocol/recovery.md) · [Benchmarks](benchmarks/README.md)

## Run one transaction

Use Rust via rustup and Lean via elan. Both toolchains are pinned. The first
Lean build downloads dependencies and compiles the circuit exporter.
Run these commands from the repository root.

```sh
./check prepare
cargo run --release --locked --example recovery -- 8 1
```

Preparation keeps the certified export in `circuits/recovery.iwk` for review.
The [packer](src/r1cs/circuit/kernel/packed.rs) derives `circuits/recovery.bin`
from that file. Only the smaller file is needed to load the circuit at runtime.
After switching from the older LZ4 image, regenerate the file with
`cargo run --release --locked --example pack` if you already have the pinned export.
See the [circuit guide](docs/verification/circuit.md) for the two digest checks.

The example loads the circuit, constructs a witness, generates one proof with
eight prover workers, and verifies it in the same pool.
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
| [Typed knowledge extraction](verification/Review/Knowledge.lean) | One fixed circuit extracts a transfer for the submitted bytes. Lean bounds the joint probability of acceptance and extraction failure for any adaptive prover in the typed oracle model. |
| [Typed honest acceptance](verification/Review/RecoveryComplete.lean) | Given a satisfying assignment and covering placement, the unguarded prover refuses or the Recovery verifier rejects with probability at most 289 / 2¹²⁸ + n / 2²⁵⁶ for n prior queries. This includes the inner and bridge searches. |
| [Guarded Recovery](review/System.md) | On the shared typed oracle, `loadSystem` gives extraction, honest acceptance of at least 90.784% and witness-free simulation within 3561 / 2¹²⁸. The observer can use prior answers to choose the statement, covering placement and satisfying witness. Its 2⁶³ calls span both input selection and queries after release or refusal. |
| [Unguarded Recovery](verification/Review/RecoveryPrivacy.lean) | The original sender has a much looser 9.216% comparison to a public release simulator. It charges all real refusals and position rank failure. |
| [Single-oracle extraction](verification/Boundary/Compression.lean) | For arbitrary proof bytes and one ideal BLAKE3-shaped compression function, Lean bounds acceptance together with failure to extract a valid private transfer opening the exact 200 public bytes. |
| [Rust correspondence](verification/Rust/Prepared.lean) | Lean transfers the single-oracle bound to a successful call of the [translated Rust driver](verification/Rust/Verification.lean), including key assembly, all three stages, the final comparison and exact consumption. The result is conditional on circuit preparation, dimensions and the production [circuit evaluation](verification/Rust/Application.lean). |
| [Standalone outer prover](verification/Review/Prove.lean) | Every released proof for a true linear claim replays on the public verifier. For a uniform public trial identifier, replacing all structured draws with independent ones costs at most the prior query count divided by 2²⁵⁶. |
| [Certified outer attempt](verification/Review/Load.lean) | For a satisfying witness and covering placement, Lean bounds refusal or rejection by the typed outer verifier. With the [public rank check](review/Guarded.md), the simulation bound is below 2⁻¹¹⁵ for up to 2⁶³ adaptive observer calls before and after commitment. Sender inputs, inner tape and bridge scalars are fixed with a nonzero response challenge. With uniform mask weights and multiplier and an empty prior log, honest acceptance is at least 90.784%. |
| [Privacy](verification/Privacy/RSEndToEnd.lean) | For any satisfying assignment and checked placement, Lean proves privacy of the mathematical sender, including refusal, with ideal challenges and indexed leaf hashing. |

Run `./check security` and start with `target/system.md` for
[extraction, honest acceptance and simulation](review/System.md).
The reader follows every definition reached from the checked result type.
`target/system-verifier.md` adds the equality with the
[high-level verifier](verification/Review/Verifier.lean).
`target/recovery.md` expands the [sender and simulator](review/Recovery.md).

Open `target/guarded.md` for
the [outer-only experiment](review/Guarded.md) and both extraction claims.
The [outer reader](review/Outer.md) in `target/outer.md` explains the
[sender](verification/Review/Prove.lean) and its
[challenge replacement theorem](verification/Review/Games.lean).
Open `target/knowledge.md` for the [Recovery guarantees](verification/Review/Load.lean)
with ideal privacy. See `target/outer-joint.md` for the remaining definitions
used by the original typed sender.
With `markdown-it-py` and `Pygments` installed, all five readers have HTML
versions with links between calls and expandable Lean signatures.

For the shared compression function
and the production correspondence, see the [single-oracle guide](docs/verification/compression.md).

The [privacy audit](verification/AuditPrivacy.lean) shows the real
experiment and simulator. Lean proves a per-attempt advantage below
2⁻²³³ for up to 2¹²⁸ leaf queries. The prover uses 2,696 masks and
checks two [position matrices](src/outer/query.rs). Lean derives the
remaining rank bounds across all thirteen folds. Rust correspondence,
seed expansion, Fiat–Shamir and BLAKE3 security are outside this
privacy theorem. The optional [sample audit](docs/verification/rank.md#sampling-the-rust-sender)
checks field disclosures and hidden leaves on individual challenge tapes.
Knowledge and privacy use the same placement.

See [the verification boundary](SECURITY.md) for assumptions and open questions.

## Reproduce the checks

| Command | What it checks |
| --- | --- |
| `./check circuit` | Rebuilds the circuit proofs, audits axioms and matches the generated circuit byte for byte. Run after preparation. |
| `./check inner` | Builds the inner reduction and audits its dependencies. |
| `./check outer` | Audits the Reed–Solomon agreement bound and its dependencies. |
| `./check security` | Builds the high-level extraction and privacy reader and checks dependency budgets without preparing any artifacts. |
| `./check review` | Matches the Recovery kernel and parameters, audits the costed theorem and builds the reader. Run after preparation. |
| `./check reference` | For maintainers, audits the reference implementation behind the knowledge theorem. |
| `./check compression` | Audits the single-oracle byte verifier, extractor and implementation transfer theorem. |
| `./check rust` | Regenerates the Rust translation, checks correspondence lemmas and audits the conditional bound. Requires [Charon and Aeneas](docs/verification/compression.md). |
| `./check placement` | Exports one Rust allocation and checks its addresses in Lean against the pinned circuit and mask layout. Run after preparation. |
| `./check privacy` | Audits the ideal privacy theorem, fold dimensions, query checks and fixture replay after preparation. |
| `./check privacy-sample` | Samples two tapes and solves for matching masks and three independent hidden changes. Run after preparation. |
| `./check proofs` | Builds the verification package and audits circuit, inner, knowledge and privacy theorems. |
| `./check integration` | Exercises the Rust implementation, deterministic proof vector, altered inputs and rejection cases. Run after preparation. |
| `./check pricing` | Checks the Recovery schedule and calculates wire costs with Python 3. |

The [Rust example](examples/recovery.rs) is the shortest tour of the API.
The [inner paper](docs/protocol/inner.pdf) explains the reduction. The
[Lean guide](lean/README.md) maps each transaction rule to its proof.
