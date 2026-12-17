# Epoch and Hinoki on Recovery JoinSplit

Choose `epoch` to benchmark this checkout or `hinoki` for the pinned
Orchard implementation. The [runner](reproduce.py) measures one system
at a time. See the [verification boundary](../../SECURITY.md) for the
assumptions behind the Epoch results.

## Four proof pairings

The [Recovery JoinSplit slides](crossed/Recovery-JoinSplit-Four-Pairings.pdf)
compare Hinoki and binary-field R1CS with both mixing and placement on
iPhone 16 and Mac Air M4. The [data guide](crossed/study/mixing-sweep/README.md)
identifies the worker sweeps behind each pairing and explains the timing
boundaries. See the [experiment and replay instructions](crossed/README.md)
for the benchmark revisions and experimental schedules.

## Getting Hinoki

The runner fetches the public [Orchard benchmark fixture](https://github.com/zcash/orchard/blob/b1914ed266ba738fe560aa1ad8272015daef4d0f/src/circuit/recovery/testing.rs)
from Zcash. It takes Halo 2 from a fork by default, or from
[Zcash](https://github.com/zcash/halo2/tree/687299c0d0002c7cc9521eb68eef061ad8ff9f05)
with `--halo2 upstream`. This repository carries the benchmark wrappers and dependency
locks. Git and Cargo cache the upstream sources outside the tracked files.

| Upstream repository | Commit |
| --- | --- |
| [zcash/orchard](https://github.com/zcash/orchard) | `b1914ed266ba738fe560aa1ad8272015daef4d0f` |
| [suyash67/halo2](https://github.com/suyash67/halo2), the default | `9a210b2287e187a3700e2582fe8e87203807939c` |
| [zcash/halo2](https://github.com/zcash/halo2), with `--halo2 upstream` | `687299c0d0002c7cc9521eb68eef061ad8ff9f05` |

The Hinoki wrappers build `RecoveryBenchmarkFixture` during preparation. The
[fixture check](check_public.inc) compares all 200 public input bytes with
[Epoch's fixture](../../fixtures/recovery/README.md) on each platform.
The wrappers call `prove()`, `to_bytes()` and `decode_and_verify()` upstream.

## Run on a Mac

Use Git, Python 3.10 or newer, Xcode command line tools and rustup. The
repository pins Rust 1.97.1. Epoch also needs the Lean toolchain via elan
to generate the circuit. From the repository root, try Hinoki alone first.

```sh
python3 benchmarks/comparison/reproduce.py mac hinoki --workers 8 --repeats 1
```

To run the current comparison, prepare Epoch once, then run both systems sequentially.
The script writes CSV to standard output and build messages to standard error.

```sh
./check prepare
mkdir -p target/results
for profile in epoch hinoki; do
  python3 benchmarks/comparison/reproduce.py mac "$profile" --repeats 5 > "target/results/$profile.csv"
done
```

Without `--repeats`, the Mac sweep runs five launches per worker count
for Epoch and three for Hinoki at 1, 4, 6, 8 and 10 workers. For a quicker check, add
`--workers 1 8 --repeats 1`. The release build uses the native CPU, thin
LTO and one code generation unit. The commands above group launches by
profile.
Run on an otherwise idle machine when comparing small changes.

## Run on an iPhone

Prepare the circuit as above. Connect and unlock a development-enabled iPhone.
Set `DEVICE`, `BUNDLE` and `TEAM` to your device identifier, a dedicated benchmark
app bundle identifier and your Apple signing team. Each profile replaces the
previous benchmark app with that identifier.

```sh
rustup target add aarch64-apple-ios
for profile in epoch hinoki; do
  python3 benchmarks/comparison/reproduce.py iphone "$profile" --repeats 5 \
    --device "$DEVICE" --bundle "$BUNDLE" --team "$TEAM"
done
```

The runner prints a directory under `target/` for each profile. Use the
verified records in `results/<number>/*.json`. Without `--repeats`, the sweep runs three
launches per count plus two more at six workers. Epoch runs one additional
launch after installation in `results/warmup/`. Exclude it from the medians.
An explicit `--repeats` uses the requested number of launches per count
without a warmup. The release build targets `apple-a17` and iOS 18 or newer.

## Run on an Android phone

Prepare the circuit as above. Install the Android NDK and platform tools,
enable USB debugging and connect the phone. Turn off battery saving, which
lowers the CPU frequency limits.

```sh
rustup target add aarch64-linux-android
export ANDROID_NDK_HOME=/path/to/ndk
mkdir -p target/results
for profile in epoch hinoki; do
  python3 benchmarks/comparison/reproduce.py android "$profile" > "target/results/$profile.csv"
done
```

The runner cross-compiles the Mac command-line wrappers with an
[Android driver](android/driver.rs), pushes them and the circuit to
`/data/local/tmp/epoch-comparison` and launches them through `adb shell`.
The sweep matches the Mac. Before each launch the runner waits up to 90
seconds for a thermal status of none and for the kernel to restore every
CPU frequency limit, and warns on standard error if the launch then starts
throttled. The last two columns record the thermal status before and after
the launch.

The binaries run as the shell user. Android may schedule them differently
from a foreground app. The release build targets `cortex-x3` with AES, SHA-2
and SHA-3 and without SVE, which suits the Snapdragon 8 Gen 2 in the
Galaxy S23. Change `ANDROID_CPU` in the runner for another phone. Afterwards,
`adb shell rm -r /data/local/tmp/epoch-comparison` frees about 400 MB.

## Timing boundaries

Epoch uses one worker pool for preparation, proving and verification.
The decoder reads the circuit on a pool worker.

- **Preparation** starts before worker pool creation. Epoch loads and checks
  the 17.68 MB image, reconstructs the lookup masks and wiring, and prepares
  the key. Earlier runs using the 388 MB source compiled the operands at load time.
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
  preparation and reads it before verification. The Android driver does
  the same with the peak resident set size, which also counts file-backed
  pages and is not a physical footprint. One MB is 1,000,000 bytes.

## Earlier measurements

[Four-slide comparison and data](current/README.md) · [Earlier slides](Epoch-benchmarks.pdf) · [Summaries](summary.csv) · [Worker medians](measurements.csv) · [Individual launches](runs.csv)

These measurements cover previous experimental schedules. For their
commands and hardware details, use the [archived instructions](https://github.com/ShieldedLabs/epoch-joinsplit/blob/399e696db6c1e9cad3033171967ba977734b798a/benchmarks/comparison/README.md)
and [runner](https://github.com/ShieldedLabs/epoch-joinsplit/blob/399e696db6c1e9cad3033171967ba977734b798a/benchmarks/comparison/reproduce.py).
The current runner uses a single Recovery schedule.
