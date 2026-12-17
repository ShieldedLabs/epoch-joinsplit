# Measuring one Recovery JoinSplit

Run `./check prepare` once to generate the public parameter tables and circuit
file. The file is part of the deployed input. Every fresh prover process
still pays for loading it, checking its digest and compiling the operands.

## Epoch and Hinoki

[View the current comparison](comparison/current/Epoch-vs-Hinoki.pdf) · [Measurements and methods](comparison/current/README.md)

The slides compare Epoch Fast and Compact with Hinoki on an iPhone 16
and a MacBook Air M4.
They separate preparation, proving and verification, then break down the
prover and verifier costs in milliseconds. The [earlier Fast and Compact
slides](comparison/Epoch-benchmarks.pdf) and [historical measurements](comparison/README.md#earlier-measurements)
remain available.

## Desktop

```sh
cargo build --release --locked --example recovery
target/release/examples/recovery 8 1
```

Arguments are workers and proofs per process. One Rayon pool runs the entire
session, including file reads, hashing, operand compilation, setup, proving
and verification. The worker count bounds parallelism. Sequential operations
can leave some workers idle. To measure one transaction
per session, launch the binary again for each sample. Keep the second argument
at 1. A larger value measures additional proofs with the same prepared circuit.

| Output | Measurement |
| --- | --- |
| `prep_ms` | Pool creation through the prepared Recovery key, before witness generation. |
| `load_including_operands_ms` | Pool creation plus reading, hashing, decoding and compiling the circuit. |
| `load_to_first_proof_ms` | Start of loading through the first serialized proof, excluding verification. |
| `prove_ms` | One proof after preparation, including fresh randomness. |
| `witness_ms`, `inner_bridge_ms`, `outer_ms` | Proving phases measured inside the worker pool. |
| `verify_ms` | Verify the serialized proof with the same pool. |

Memory figures on macOS are process-wide physical footprint in bytes.
Keep the kernel digest, wire tag, build, CPU and worker counts with each
measurement.

## iPhone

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

Run `./check pricing` to reproduce the [schedule](codes/rs-schedule.csv)
and the calculated wire costs. The model predicts 80,847 bytes on average
with an upper bound of 83,564 bytes. The [deterministic test proof](../fixtures/recovery/rsm2.txt)
is 80,652 bytes. Shared authentication paths make the length vary by proof.

## Other experiments

The [Merkle layout experiment](merkle/README.md) compares the placement of
the conditional swaps in the circuit. The [shared RS comparison](common-outer/README.md)
contains paired samples from a separate historical setup. Neither changes
the current parameters.
