# Measuring one Recovery JoinSplit

Run `./check prepare` once to generate the public parameter tables and circuit
files. Each fresh prover process reads `circuits/recovery.bin`, checks its
digest, decodes the operand programs and derives the copy wiring. The offline
conversion from the Lean export is excluded.

For a short, untimed API example, see [one transfer](../examples/transfer.rs).

## Desktop

```sh
cargo build --release --locked --example recovery
target/release/examples/recovery 8 1
```

The [timing harness](recovery.rs) takes a worker count and proofs per process.
One Rayon pool runs the entire session, including file reads, hashing,
decoding, setup, proving and verification. The worker count bounds parallelism. Sequential operations
can leave some workers idle. To measure one transaction
per session, launch the binary again for each sample. Keep the second argument
at 1. A larger value measures additional proofs with the same prepared circuit.

| Output | Measurement |
| --- | --- |
| `prep_ms` | Pool creation through the prepared Recovery key, before witness generation. |
| `load_including_operands_ms` | Pool creation plus reading, authenticating and preparing the circuit operands. |
| `load_to_first_proof_ms` | Start of loading through the first serialized proof, excluding verification. |
| `prove_ms` | One proof after preparation, including fresh randomness. |
| `witness_ms`, `inner_bridge_ms`, `outer_ms` | Proving phases measured inside the worker pool. |
| `verify_ms` | Verify the serialized proof with the same pool. |

Memory figures on macOS are process-wide physical footprint in bytes.
Keep the kernel digest, parameter domain, build, CPU and worker counts with each
measurement.

To time [loading alone](load_bench.rs), run each command in a fresh process.
The optional last argument repeats the load in the same worker pool.

```sh
cargo run --release --locked --example load_bench -- circuits/recovery.iwk 8
cargo run --release --locked --example load_bench -- circuits/recovery.bin 8
```

## iPhone

The archived phone report is pinned to its original source and wire layout.

An attached iPhone, a signing identity, Xcode and the iOS Rust target
are required. Run the following from the repository root with your own
device identifier, bundle identifier and signing team.

```sh
rustup target add aarch64-apple-ios
python3 benchmarks/joinsplit_phone/build.py
python3 benchmarks/joinsplit_phone/sweep.py --device "$DEVICE" --bundle "$BUNDLE" --team "$TEAM"
python3 benchmarks/joinsplit_phone/report.py
```

The sweep launches separate processes at 1, 4 and 8 workers. The report
checks each sample against the selected circuit digest and protocol.

## Proof size

Run `./check pricing` to reproduce the [schedule](codes/schedule.csv)
and the calculated wire costs. The model predicts 80,859 bytes on average
with an upper bound of 83,576 bytes. The [deterministic test proof](../fixtures/recovery/proof.txt)
is 80,568 bytes. Shared authentication paths make the length vary by proof.

## Comparisons and experiments

The [comparison runner](comparison/README.md) measures Epoch and Hinoki on
the same public input. Use `epoch` to measure this checkout. The
[recorded results](results/README.md) cover historical builds on iPhone 16
and MacBook Air M4, including the raw launches and phase timings.

The [Merkle layout experiment](merkle/README.md) compares the placement of
the conditional swaps in the circuit.
