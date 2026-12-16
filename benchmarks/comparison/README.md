# Epoch and Hinoki on Recovery JoinSplit

[Six slides in one PDF](Epoch-benchmarks.pdf) · [Profile summaries](summary.csv) · [Measurements by worker count](measurements.csv) · [Individual runs](runs.csv)

We measured one Recovery JoinSplit per fresh process on an iPhone 16 and a
MacBook Air M4 on 16 December 2026. Each proof was serialized, decoded and
verified. The charts start after preparation. They do not predict the total
time from opening an app to receiving a proof.

Epoch Default uses the [published implementation](https://github.com/ShieldedLabs/epoch-joinsplit/tree/cf2c0ba2374a7930637a25f4d27ecb7fe23432c1).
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

The wrappers build `RecoveryBenchmarkFixture` before timing. This prepares the
key and membership paths. They then call
`prove()`, `to_bytes()` and `decode_and_verify()` upstream. The Mac runner
adds [one untimed assertion](mac/check_public.inc) to the staged fixture
to compare all 200 public input bytes with [Epoch's fixture](../../fixtures/recovery/README.md).
The iPhone uses the same Orchard revision without that assertion. Neither
wrapper changes the proving or verification algorithms.

## Hinoki preparation

The charts start after preparation. At the pins above Hinoki builds its key
in about 7.2 s on a MacBook Pro M4 Pro. Five commits on
[suyash67/halo2 `hinoki-prep-time`](https://github.com/suyash67/halo2/tree/hinoki-prep-time),
at [`110f6b5c533398ec4c11e130b372286dd5a31852`](https://github.com/suyash67/halo2/commit/110f6b5c533398ec4c11e130b372286dd5a31852),
shorten this to about 1.6 s with 4 or 8 workers. The key keeps its pinned digest.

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

The default Mac sweep makes three launches per worker count at 1, 4, 6, 8
and 10 workers. For a quicker check, add `--workers 1 8 --repeats 1`.
The release build uses the native CPU, thin LTO and one code generation unit.
The original timing sweep rotated Fast, Hinoki and Compact, then measured
Default separately. The commands above group launches by implementation.
Run on an otherwise idle machine and expect differences from scheduling,
thermal conditions and proof randomness.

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

The runner prints a fresh directory under `target/` for each profile. Read
`results/*/*.json` there. Use records with `status` equal to `verified`.
The release build targets `apple-a17` with a minimum iOS version of 18.
Fast, Default and Hinoki use three launches at 6 and 8 workers and one at
1, 4 and 10. Compact uses one at each count. Set `--workers` and
`--repeats` for a custom sweep.

## Reading the numbers

- Each point shows the median elapsed milliseconds at that worker count.
  Proving includes witness generation through serialization. Verification
  uses the same worker count and starts from proof bytes. The shaded bands
  mark 6 workers on the phone and 8 on the Mac for reference.
- The proof size is the median across all timed launches for that profile
  and device. Memory is the highest physical footprint during proving across
  all worker counts. Prepared state still in memory counts. Transient
  preparation and verification allocations fall outside the measurement
  window. One kB is 1,000 bytes and one MB is 1,000,000 bytes.
- On iPhone, use `series.proof_sampled_bytes`. The sampler runs every 2 ms
  during proving and can miss shorter peaks. The lifetime peak includes
  preparation and is unsuitable for this comparison.
- On macOS the [driver](mac/driver.rs) resets the interval counter after
  preparation and reads `ri_interval_max_phys_footprint` before verification.
  In the original Epoch runs the process peak rose during proving in all
  45 launches, so those logs already identify the proving peak. Hinoki
  reached its lifetime peak during preparation. We recorded its proving
  peak in a separate set of 15 launches and retained the original timings
  and proof sizes.

The [run log](runs.csv) separates timing and memory when they came from
different launches. The third Mac Hinoki memory block overlapped compilation
and reached 617.6 MB. We repeated all five worker counts in that block and
used the replacement block for the comparison. Another benchmark ran on the
Mac during part of the repeat. The counter covers only the proving process,
although background load can change scheduling and allocation patterns.
The original five observations remain in the CSV as `excluded memory block`.
To reproduce the summaries,
exclude that block, ignore blank fields, then group by device and profile.
Group by worker count as well to reproduce the timing curves.
