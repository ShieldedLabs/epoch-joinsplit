# Epoch and Hinoki on Recovery JoinSplit

[View the 12-slide PDF](Epoch-benchmarks.pdf) · [Profile summaries](summary.csv) · [Worker medians](measurements.csv) · [Individual launches](runs.csv)

On 16 December 2026 we measured one Recovery JoinSplit per fresh process
on an iPhone 16 and a MacBook Air M4. The slides compare Epoch Fast and
Compact with Hinoki, with the two devices together for each profile.
The runner and CSVs also retain the published parameters as `default`.
The [original six slides and data](https://github.com/ShieldedLabs/epoch-joinsplit/tree/375905678ce97d85a99dc23654cddcb9237e38b7/benchmarks/comparison)
cover proving and verification after preparation.

Fast and Compact are experimental parameter choices for the same circuit.
The [runner](reproduce.py) stages each profile under `target/`, with separate
proof identifiers and transcript domains. The results compare implementations
and do not establish equivalent security guarantees. See the
[verification boundary](../../SECURITY.md).

## Getting Hinoki

The runner fetches the public [Orchard benchmark fixture](https://github.com/zcash/orchard/blob/b1914ed266ba738fe560aa1ad8272015daef4d0f/src/circuit/recovery/testing.rs)
and [Halo 2](https://github.com/zcash/halo2/tree/687299c0d0002c7cc9521eb68eef061ad8ff9f05)
from Zcash. This repository carries the benchmark wrappers and dependency
locks. Git and Cargo cache the upstream sources outside the tracked files.

| Upstream repository | Commit |
| --- | --- |
| [zcash/orchard](https://github.com/zcash/orchard) | `b1914ed266ba738fe560aa1ad8272015daef4d0f` |
| [zcash/halo2](https://github.com/zcash/halo2) | `687299c0d0002c7cc9521eb68eef061ad8ff9f05` |

Both wrappers build `RecoveryBenchmarkFixture` during preparation. The
[fixture check](check_public.inc) compares all 200 public input bytes with
[Epoch's fixture](../../fixtures/recovery/README.md) on both platforms.
The wrappers call `prove()`, `to_bytes()` and `decode_and_verify()` upstream.

## Hinoki preparation

The slides include preparation using upstream Halo 2 at the pin above.
The runner does not apply the five changes described in
[PR #3](https://github.com/ShieldedLabs/epoch-joinsplit/pull/3).

In a separate MacBook Pro M4 Pro experiment, Suyash Bagad reported that
the five commits on
[suyash67/halo2 `hinoki-prep-time`](https://github.com/suyash67/halo2/tree/hinoki-prep-time)
through [`110f6b5c`](https://github.com/suyash67/halo2/commit/110f6b5c533398ec4c11e130b372286dd5a31852)
reduced Hinoki key construction from about 7.2 s to 1.6 s at four or
eight workers while preserving the key digest. The MacBook Air and
iPhone results in the slides use the upstream implementation.

The branch sits on the head of [Hinoki's pull request](https://github.com/zcash/halo2/pull/1021),
[`15752abd`](https://github.com/zcash/halo2/commit/15752abd5e2a10f52499d444040a9e2409a43609),
which lacks the BLAKE2b gadgets that the Orchard fixture uses. To reproduce,
cherry-pick `15752abd..110f6b5c` onto the pinned Halo 2 commit.

## Run on a Mac

Use Git, Python 3.10 or newer, Xcode command line tools and rustup. The
repository pins Rust 1.97.1. Epoch also needs the Lean toolchain via elan
to generate the circuit. From the repository root, try Hinoki alone first.

```sh
python3 benchmarks/comparison/reproduce.py mac hinoki --workers 8 --repeats 1
```

To run all profiles, prepare Epoch once, then run the four commands sequentially.
The script writes CSV to standard output and build messages to standard error.

```sh
./check prepare
mkdir -p target/results
for profile in fast hinoki compact default; do
  python3 benchmarks/comparison/reproduce.py mac "$profile" > "target/results/$profile.csv"
done
```

The Mac sweep runs five launches per worker count for Epoch and three
for Hinoki at 1, 4, 6, 8 and 10 workers. For a quicker check, add
`--workers 1 8 --repeats 1`. The release build uses the native CPU, thin
LTO and one code generation unit. The commands above group launches by
profile. The recorded Epoch sweep interleaved the three profiles and
varied the worker order. Background activity affected Mac results.
For example, Fast verification at eight workers ranged from 9.6 to 21.1 ms.
Run on an otherwise idle machine when comparing small changes.

## Run on an iPhone

Prepare the circuit as above. Connect and unlock a development-enabled iPhone.
Set `DEVICE`, `BUNDLE` and `TEAM` to your device identifier, a dedicated benchmark
app bundle identifier and your Apple signing team. Each profile replaces the
previous benchmark app with that identifier.

```sh
rustup target add aarch64-apple-ios
for profile in fast hinoki compact default; do
  python3 benchmarks/comparison/reproduce.py iphone "$profile" \
    --device "$DEVICE" --bundle "$BUNDLE" --team "$TEAM"
done
```

The runner prints a directory under `target/` for each profile. Use the
verified records in `results/<number>/*.json`. The standard sweep runs three
launches per count plus two more at six workers. Epoch runs one additional
launch after installation in `results/warmup/`. Exclude it from the medians.
An explicit `--repeats` uses the requested number of launches per count
without a warmup. The release build targets `apple-a17` and iOS 18 or newer.

## Timing boundaries

- **Preparation** starts before worker pool creation. Epoch loads and checks
  the 388 MB precompiled circuit, compiles operands and prepares the key.
  On iPhone this also includes reading the fixture files. Hinoki builds the
  Orchard fixture, compiles its key and prepares membership paths on every
  launch. A wallet that reuses a prepared key can amortize this cost.
- **Proving** includes witness generation through serialization.
  **Verification** starts with proof bytes and a prepared key. Both use the
  same worker count as preparation.
- **First proof** is the sum of preparation and proving within each launch.
  Take the median of those sums for the worker charts. The timers exclude
  process startup and prior circuit export. File caches can persist.
- **Proof size and memory** use all worker counts for a device and profile.
  We report the median proof length and maximum proving footprint, including
  resident prepared state. iPhone samples every 2 ms and can miss short
  peaks. The [Mac driver](mac/driver.rs) resets the interval peak after
  preparation and reads it before verification. One MB is 1,000,000 bytes.

## Phase timings and loader experiments

The runner above measures whole calls. The [phase means](phases.csv) and
[individual phase trials](phase-trials.csv) come from instrumented builds.
The means use five launches per profile at six workers on iPhone and eight
on Mac, so the parts add to the totals up to rounding. Epoch uses the same
launches as the worker charts at those counts. The updated Epoch runs use
the merged parallel loader and the repeated-frame optimization in the
[verifier](../../src/frobenius/evaluate.rs). We retained the Hinoki worker
sweep and its separate instrumented trials from the same day.

The initial commitment includes the first encoding and tree. Later
commitments count toward the outer proof. Hinoki's inner proof includes
the reductions that form its opening claim. The outer proof times BEEP.
For verification, circuit evaluation covers Epoch's final equation or
Hinoki's Pallas projection, bit weights and binary projection. The remaining
time includes parsing, dispatch and cleanup.

Hinoki's [binary projection](https://github.com/zcash/halo2/blob/687299c0d0002c7cc9521eb68eef061ad8ff9f05/halo2_proofs/src/plonk/hinoki/proof/reductions/binary_sumcheck.rs#L324-L440)
rewrites the terminal binary sumcheck claims as a linear claim on the
committed witness bits. It accumulates coefficients from 1,049,872 gates,
substitutes 650,612 derived expressions in reverse order and maps the
coefficients to packed addresses. The weights depend on transcript
challenges, so verification pays this cost even with a prepared key.
The [opening verifier](https://github.com/zcash/halo2/blob/687299c0d0002c7cc9521eb68eef061ad8ff9f05/halo2_proofs/src/plonk/hinoki/pcs/mod.rs#L332-L357)
then batches this claim with the arithmetic claim before ring switching
and BEEP verification.

The projection timer covers construction of the bit coefficients. It
starts after the mask calculation and stops before the mask weights are
attached. The separate [ring switch](https://github.com/zcash/halo2/blob/687299c0d0002c7cc9521eb68eef061ad8ff9f05/halo2_proofs/src/plonk/hinoki/pcs/ring_switch/mod.rs#L25-L72)
timer includes the bit sumcheck, trace packing and assembly of the packed
claim. On both devices that took about 2.58 ms, compared with roughly
51 ms for the binary projection.

The [loader comparison](loader-scaling.csv) and [trials](loader-trials.csv)
isolate the shared circuit loader before and after the change in
[PR #2](https://github.com/ShieldedLabs/epoch-joinsplit/pull/2)
(`cf2c0ba` and `83ccf74`). The iPhone loader timer includes pool creation.
The Mac pool is already running. The [decoding comparison](cutoff.csv) uses
[paired trials](cutoff-trials.csv) with the same pool and varied order.
Each percentage is the median of per-pair changes. Negative changes mean
the candidate finished faster.
