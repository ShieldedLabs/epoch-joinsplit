# Recovery JoinSplit at six workers

[Per-launch measurements](launches.csv) · [Medians](medians.csv) · [Buffered reader patch](buffer.patch)

This follow-up uses the [crossed benchmark revisions](../README.md#replay) and keeps the original worker sweeps intact. We reran the Fast configuration and the Hinoki configuration with each masking method. Each pair keeps its circuit, bridge, field, code, fold schedule, queries and out-of-domain work fixed. Fast commits to 1,048,576 field elements and Hinoki commits to 32,768. Comparing across the two sizes changes much more than the masking algorithm. The crossed implementations are performance experiments. No equivalent hiding or security guarantee follows from these tests.

## Results

| Device | Implementation | Prove | Verify | Commit + outer proving | Outer checks + evaluation |
|---|---|---:|---:|---:|---:|
| iPhone 16 | R1CS Fast + placement | 224.63 | 9.50 | 89.16 | 9.39 |
| iPhone 16 | R1CS Fast + mixing | 246.46 | 31.65 | 108.78 | 31.48 |
| iPhone 16 | R1CS Fast + mixing (fused) | 238.84 | 30.89 | 103.48 | 30.73 |
| iPhone 16 | R1CS Fast + mixing (explicit q) | 241.71 | 49.40 | 104.47 | 49.36 |
| iPhone 16 | Hinoki + mixing | 211.68 | 57.51 | 52.82 | 45.53 |
| iPhone 16 | Hinoki + mixing (buffered) | 208.95 | 52.91 | 47.38 | 40.93 |
| iPhone 16 | Hinoki + placement | 204.50 | 52.20 | 49.21 | 40.84 |
| MacBook Air M4 | R1CS Fast + placement | 205.48 | 10.30 | 75.19 | 10.15 |
| MacBook Air M4 | R1CS Fast + mixing | 218.82 | 29.09 | 84.02 | 28.84 |
| MacBook Air M4 | R1CS Fast + mixing (fused) | 217.28 | 27.41 | 84.85 | 27.19 |
| MacBook Air M4 | R1CS Fast + mixing (explicit q) | 223.66 | 48.68 | 85.56 | 48.62 |
| MacBook Air M4 | Hinoki + mixing | 233.69 | 61.47 | 58.58 | 45.69 |
| MacBook Air M4 | Hinoki + mixing (buffered) | 269.50 | 60.73 | 72.15 | 44.02 |
| MacBook Air M4 | Hinoki + placement | 280.44 | 64.11 | 79.11 | 45.59 |

Times are milliseconds. Each cell is the median over five fresh launches after one excluded warm-up. Each launch prepares the key, constructs one complete serialized proof and verifies it. Proving includes witness generation. Verification includes the inner verifier. The two combined phase columns use sums within each launch before taking the median. Each phase has its own median, so adding displayed phase medians can give a different total.

## Recommendation

Keep the existing implicit R1CS verifier. Materializing the packed coefficients to separate out the mixer was more expensive. The fused version combines two changes and does not give a clear enough gain to justify replacing the current implementation. For Hinoki, use the buffered reader before making a claim about mixing overhead. Preserve the pinned version as a control. The timing difference between the two masking methods depends strongly on how the verifier evaluates the packed claim.

The M4 check supports the same local optimization. Hinoki verifier mask handling took 4.54 ms with the original reader, 1.22 ms with the buffered reader and 0.81 ms with placement. The overall Mac proving totals were noisy enough that the buffered version had a higher median despite a faster masking step. Use the isolated timer for that claim.

## What changed

* **R1CS Fast with mixing** normally folds the public coefficients implicitly. The verifier expands the final weights and applies the mixer to them before evaluating the circuit. This requires the general Frobenius evaluation path. Direct placement lets the verifier reuse separate factors for repeated frame invocations.
* **Explicit q** reuses the prover's coefficient construction with witness work disabled, computes the public offset, adds the bridge terms, applies the transposed mixer and evaluates against the folded word. This tests a small implementation using existing code. A specialized coefficient generator might do better. This measurement includes the cost of reusing the existing coefficient tables and scratch space.
* **Fused** reads the packed witness or computes the folded weight as it writes each mixed value. It also reduces the tile size from 64 to 16. We tested those changes together. Neither requires a change to the distribution of pads or the proof format.
* **Buffered** wraps Hinoki's BLAKE3 output reader in a standard Rust buffer and reads the same 8-byte indices and 16-byte scales in the same order, including retries. The patch adds one net line. Apply it at the root of the staged native Hinoki crate. The crossed placement code has no mixer to buffer.
* **Hinoki with placement** keeps the published experimental port unchanged apart from timers. Its public coefficient draws, extra scalar check and slot assignment are included in the measured verification cost.

For four fixed seeds the original and buffered Hinoki sampling loops produced identical pad locations and scale bytes. The two R1CS mixing loops agreed on encoded messages, extended coefficients and final weights for those seeds. On the Mac, the explicit and fused implementations each rejected six altered proofs. The three instrumented Hinoki versions each rejected five. These are regression checks.

## Reading the timings

The [original phase definitions](../../current/README.md#phase-charts) apply. Later commitments are part of outer proving. In the Fast mixing port, preparing the mixed message happens before the initial encoding timer and counts toward outer proving. In Hinoki, preparing the message is inside the initial commitment timer. Fast direct placement fills masks during witness generation and draws mask coefficients in the bridge timer. Compare combined outer proving within a fixed workload, and use full proof times for totals.

The evaluation column includes Hinoki's projections or the Fast final equation. Hinoki's projections occur before the outer opening. The Fast mixing verifier normally charges the mixer to outer checks and the subsequent general contraction to evaluation. The explicit variant charges coefficient construction and extension to evaluation. Compare outer checks plus evaluation to account for these boundaries.

The additional timer columns are nested. Hinoki's message preparation and verifier mask handling use timer indices 2 and 11. The latter times weight extension for mixing, or slot placement and the mask equation for placement. It excludes shared transcript absorption and opening checks. Fast timer 11 measures the circuit contraction or construction of explicit coefficients. Fast timer 12 times the explicit transpose when enabled. Memory is the proving interval peak including prepared state, sampled on iPhone and measured with the kernel interval counter on macOS. It excludes verification allocations.

The iPhone 16 ran one variant at a time in fresh launches. All thermal readings before and after the launches were nominal and Low Power Mode was off. The M4 MacBook Air rotated the variants within each group and alternated which group ran first. An earlier Mac warm-up stopped when another verifier benchmark started. The reported series restarted from warm-up with a CPU gate below 22%. Lean jobs remained active intermittently. CPU utilization immediately before measured launches ranged from 13.8% to 21.4% with a median of 17.0%. These readings cannot rule out work during a launch. The Mac data are useful for checking large effects. Small time differences need a quiet rerun.

Each CSV records the timing boundaries above. Trial 0 is the warm-up in the per-launch data. No measured samples were dropped. The figures are exploratory and specific to six workers. Original worker curves are still available in the [control](../../current/phases.csv) and [crossed](../phases.csv) datasets. They use the original code and arithmetic means.

## Interpreting the comparisons

The [original controls](../../current/phases.csv) and [crossed sweeps](../phases.csv) offer a sensitivity check beyond these six-worker measurements. For each R1CS configuration, device and worker count, divide the sum of the two verification phase means for mixing by the corresponding sum for placement. Across all 30 matches the ratio ranged from 2.66 to 4.14. Commitment plus outer proving varied much less, from 0.98 to 1.24. The measurements support a verifier effect in this implementation. The result does not generalize to every packed claim or opening protocol.

On the iPhone, Hinoki's verifier spent 3.81 ms extending weights with its original mixer. Buffering reduced that to 0.94 ms. Placement took 0.58 ms for the comparable slot and mask work. The full outer checks plus evaluation ranged from 39.61 to 42.83 ms for buffered mixing and from 37.84 to 50.13 ms for placement. Five measurements cannot establish a winner for that total.

The [four-pairing slides](../Recovery-JoinSplit-Four-Pairings.pdf) use the [worker sweeps](mixing-sweep/README.md) for the device comparisons. The additional variants in this study help explain differences in verifier time.
