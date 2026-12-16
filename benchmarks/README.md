# Measuring one Recovery JoinSplit

Run `./check prepare` once to generate the public parameter tables and circuit
file. The file is part of the deployed input. Every fresh prover process
still pays for loading it, checking its digest and compiling the operands.

## Epoch and Hinoki

[View the 12-slide comparison](comparison/Epoch-benchmarks.pdf) or
[inspect the data and run the benchmarks](comparison/README.md).
The slides compare Epoch Fast and Compact with Hinoki on an iPhone 16 and
a MacBook Air M4. They separate preparation, proving and verification, then
break down the prover and verifier costs in milliseconds. The slides and
CSVs cover RSM1 and upstream Hinoki. The comparison runner retains
`fast`, `compact` and `default` for those historical Epoch measurements.
Use `rsm2` for the current checkout and `hinoki` for the optimized fork.

## Desktop

```sh
cargo build --release --locked --example recovery
target/release/examples/recovery 8 1
```

Arguments are prover workers and proofs per process. To measure one transaction
per session, launch the binary again for each sample. Keep the second argument
at 1. A larger value measures additional proofs with the same prepared circuit.

| Output | Measurement |
| --- | --- |
| `load_including_operands_ms` | Read, hash, decode and compile the circuit. |
| `load_to_first_proof_ms` | Start of loading through the first serialized proof, excluding verification. |
| `prove_ms` | One proof after preparation, including fresh randomness. |
| `witness_ms`, `inner_bridge_ms`, `outer_ms` | Proving phases measured inside the worker pool. |
| `verify_default_ms`, `verify_one_ms` | Two independent verification timings for the same proof. |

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
is 80,748 bytes. Shared authentication paths make the length vary by proof.

## Other experiments

The [Merkle layout experiment](merkle/README.md) compares the placement of
the conditional swaps in the circuit. The [shared RS comparison](common-outer/README.md)
contains paired samples from a separate historical setup. Neither changes
the RSM2 parameters.
