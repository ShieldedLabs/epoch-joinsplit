# Recovery JoinSplit with the two crossed masking choices

[Results](../../results/README.md) · [Measured launches](../../results/runs.csv) · [Six-worker study](../../results/six-worker/README.md)

Filter the results on `sweep = crossed` for this experiment and `sweep = control` for the matched baseline.

These are end-to-end performance experiments. Each implementation keeps its inner proof, bridge, field, code, fold schedule, out-of-domain evaluations and query workload. We changed the masking at the opening boundary and adapted the prover, verifier, key binding and wire format together. Compare each entry with its corresponding [December 16 control](../../results/measurements.csv).

| December 17 experiment | December 16 control | Opening schedule |
| --- | --- | --- |
| R1CS + Mixing Fast | Epoch Fast | 8×, 32×, 1024× |
| R1CS + Mixing Compact | Epoch Compact | 32×, 128×, 1024× |
| R1CS + Mixing | Epoch | 16×, 64×, 1024× |
| Hinoki + Placement | Hinoki | BEEP, 37 and 28 queries |

The controls were measured separately. Comparing across implementations changes more than the masking. These runs test portability and cost. They do not establish zero knowledge or equivalent security for the crossed constructions.

## Run checks

All 200 measured proofs and eight initial proofs verified. The iPhone 16 ran iOS 27.2.1. The MacBook Air M4 ran macOS 27.2.1. Both builds used Rust 1.97.1. Separate Mac checks rejected changes at six byte positions per R1CS configuration and five for Hinoki.

The iPhone reported nominal thermal state at both ends of every launch and Low Power Mode off. One six-worker Hinoki launch reached 640,846,144 bytes of sampled proving memory. The median across the 25 Hinoki launches was 400,050,520 bytes. Both observations are retained.

The Mac results come from one fresh sweep after setting aside earlier attempts under contention. CPU utilization before the 104 included launches ranged from 12.94% to 19.93%, with a median of 16.66%. Other work occasionally ran between checks. The fourth one-worker Hinoki trial took 441 ms to prove and is included. No individual trial was trimmed or replaced.

## How to read the data

Each device uses the same five worker counts and five rounds as the controls. Each launch prepares a fresh key, creates one serialized proof and verifies it at the same worker count. One initial six-worker launch per profile and device is recorded separately as trial 0. No storage cache flush is performed. The Mac alternates the two standard profiles, then alternates Fast and Compact. The iPhone runs one profile at a time.

* First proof is the median of preparation plus proving **within** each launch. The through-verification statistic also includes verification. Proof size is the serialized length, including the variable Merkle paths.
* The summary reports the median size and maximum proving memory over 25 launches per profile and device. The Mac uses interval peak physical footprint. The iPhone samples every 2 ms and can miss brief peaks. Through-proof peak includes preparation.
* Phase tables use arithmetic means. The top-level phases sum to the measured totals before rounding. Additional fields beginning with `p_` and `v_` can overlap. The [control phase definitions](../../results/README.md#phase-timings) apply. For R1CS, generating and applying the mixer before encoding counts toward the outer phase, as does transforming the verification weights. The equality table now feeds the mixer and is timed with the outer phase. The inherited `v_linear_with_eq_ms` column therefore measures just the downstream linear evaluation. The initial commitment timer still spans encoding and tree construction. Hinoki's initial commitment timer includes placement. Compare combined commitment and outer times when looking at masking costs.
* Trial 0 is excluded from every measured summary. The conditions file records iPhone thermal readings and Low Power Mode, or Mac CPU utilization over a short interval before launch (normally 0.6 seconds). The Mac runner with `--quiet` waits for a reading below 20% before each launch. This measures load before the launch and cannot exclude activity during it.

## What changed

**R1CS with pad mixing.** The original witness addresses, inner one-time pads and bridge helpers stay in place. A public 32-byte seed specifies per-lane draws of distinct, off-lane pads with nonzero scales. The larger domain uses 4,096 pads instead of Hinoki's 2,048. A separate masked word is committed while the inner proof reads the original witness. The prover adjusts the anchor coefficients. The verifier applies the transpose before evaluating the bridge, which produces dense weights and requires the general circuit contraction. This implementation cost is included. The experimental wire tags are `MXF2`, `MXC2` and `MXM2`. The seed replaces a 16-byte mask value and two-byte nonce.

**Hinoki with direct placement.** The port reserves 1,425 positions for random masks around 30,231 data words in a 32,768-word message. The backward placement calculation uses Hinoki's four and three folds. A batched mask evaluation and a native work nonce replace the mixer seed. The opening change has its own transcript tag and pinned Recovery key digest. The public Recovery input is unchanged.

Both ports check capacity against disclosure counts. R1CS uses upper bounds of 2,786 for Fast, 2,290 for standard and 2,018 for Compact. Hinoki counts 1,137 disclosed field elements including the mask evaluation. Neither has a corresponding full hiding argument here. In particular, the RSM2 rank audit is specific to its own geometry. The negative checks exercise verifier rejection on altered proofs and are separate from timing.

## Replay

The [harness](harness/) stages the archived runner at `399e696`, R1CS at `0065fe2`, Orchard at `b1914ed` and the Halo 2 fork at `9a210b2`. It applies the original timers and the experimental changes only in a fresh directory under `target`. Run from the repository root with the Recovery circuit available. The build commands assume cached Cargo dependencies, Rust with the iOS target, Xcode and a paired phone. Use a development bundle ID dedicated to the benchmark. The phone driver installs a signed app for each profile.

```sh
D=benchmarks/comparison/crossed/harness
W=target/cross-replay
python3 -B "$D/stage.py"
for p in rsm2 fast hinoki compact; do
    bash "$D/build.sh" "$p" mac "$W"
    CROSS_CHECK=1 "$W/mac/$p" 6
    bash "$D/build.sh" "$p" iphone "$W"
done
for p in rsm2 fast hinoki compact; do
    python3 "$D/phone.py" "$p" "$W" "$DEVICE" "$TEAM" "$BUNDLE"
done
python3 "$D/mac.py" "$W" standard --quiet
python3 "$D/mac.py" "$W" variants --quiet
python3 "$D/collect.py" "$W"
```

When resuming a sweep, both runners validate saved launches before skipping them. If a launch fails validation, move that sample outside the samples directory and rerun the same command to repeat it.

The collector writes a fresh set of CSVs in `target/cross-replay/results/`. The archived measurements stay unchanged.
