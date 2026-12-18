# Recovery JoinSplit benchmark results

On iPhone 16 at six workers, R1CS Fast with placement and Hinoki with
buffered mixing both took about 223 ms to prove. Their verification times
were 9.63 ms and 54.57 ms respectively. Key preparation is separate.

These historical runs compare costs on one public transaction. They do
not establish equivalent security for the experimental schedules or
masking choices. See the [runner](../comparison/README.md) to measure
the current checkout.

## Four pairings at six workers

All times are milliseconds. Each cell is the median of five fresh
launches. First proof includes preparation and proving in the same launch.
The median of that sum can differ from the sum of the medians.

| Device | Inner proof | Masking | Prepare | Prove | Verify | First proof |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| iPhone 16 | R1CS Fast | Placement | 185.63 | 223.79 | 9.63 | 408.88 |
| iPhone 16 | R1CS Fast | Mixing | 186.66 | 241.49 | 31.47 | 431.24 |
| iPhone 16 | Hinoki | Placement | 1481.03 | 230.99 | 50.45 | 1707.18 |
| iPhone 16 | Hinoki | Mixing (buffered) | 1494.59 | 222.71 | 54.57 | 1708.38 |
| MacBook Air M4 | R1CS Fast | Placement | 147.19 | 169.20 | 8.44 | 312.19 |
| MacBook Air M4 | R1CS Fast | Mixing | 142.50 | 179.16 | 22.03 | 319.26 |
| MacBook Air M4 | Hinoki | Placement | 1545.55 | 178.44 | 44.51 | 1721.67 |
| MacBook Air M4 | Hinoki | Mixing (buffered) | 1583.55 | 197.88 | 44.92 | 1803.87 |

Compare masking within a workload. R1CS Fast commits to 1,048,576 words
and Hinoki to 32,768. Switching between them also changes the circuit
representation and the opening schedule.

## Data

The three sweeps contain 450 measured launches at 1, 4, 6, 8 and 10
workers. The `sweep` column identifies each source. Match per-launch
records by `sweep`, `device`, `profile`, `workers` and `trial`. A blank
timer means the implementation did not report it.

| Sweep | Date in 2026 | Launches | Profiles |
| --- | --- | ---: | --- |
| `control` | Dec 16 | 200 | Epoch Fast, Epoch Compact, Epoch, Hinoki (original mixer) |
| `crossed` | Dec 17 | 200 | R1CS + Mixing Fast, R1CS + Mixing Compact, R1CS + Mixing, Hinoki + Placement |
| `buffered` | Dec 17 | 50 | Hinoki + Mixing (buffered reader) |

| Question | Aggregate | Source data |
| --- | --- | --- |
| How does worker count affect latency? | [Worker medians](measurements.csv) | [Individual launches](runs.csv) |
| Where does time go? | [Phase means](phases.csv) | [Phase timings](phase-trials.csv) |
| How large are proofs and memory peaks? | [Median bytes and maximum proving footprint](summary.csv) | [Individual launches](runs.csv) |
| Which launches were excluded? | [18 warm-ups](initial-launches.csv) | [Conditions for crossed and buffered sweeps](conditions.csv), including trial zero |

Proof size and peak memory cover all 25 measured launches per profile
and device. The Mac records the interval peak. The phone samples every
2 ms and can miss brief peaks. `through_proof_peak_bytes` includes
preparation. See [timing boundaries](../comparison/README.md#timing-boundaries).

## Separate experiments

* [Six-worker study](six-worker/README.md) compares seven implementation
  variants, including the original and buffered mixers. These are fresh
  measurements, separate from the six-worker subset above.
* [Earlier schedules and loader trials](earlier/README.md) include two
  additional devices and experiments on parallel decoding.
* [Common outer proof](common-outer/README.md) reports 16 pairs with the
  same Reed–Solomon outer proof and a different circuit.

## Phase timings

Phase values are arithmetic means so the components add before rounding.
Proving includes witness generation. Inner verification excludes circuit
evaluation. Additional `p_` and `v_` timers can overlap. The residual is
the total less the named components.

The initial commitment timer includes message preparation at 32K words.
At 1M words, mixing runs
under outer proving, while placement fills slots during witness generation.
Later commitments count toward outer proving at both sizes.

Opening checks cover sumcheck rounds and authenticated queries. At 1M
words the mixing verifier also transforms the weights in this interval.
For placement, the verifier draws mask coefficients in the bridge and
evaluates them in the final equation. At 32K words the opening timer
covers BEEP verification. Ring switching belongs to the bridge.

## Reproduction

### December 16 controls

On 16 December 2026 we generated and verified 200 measured proofs on an iPhone 16
and a MacBook Air M4. We used [Epoch at 0065fe2](https://github.com/ShieldedLabs/epoch-joinsplit/commit/0065fe2995c9fca7b3bbb6ea4d149451915d0143)
and [Orchard at b1914ed](https://github.com/zcash/orchard/tree/b1914ed266ba738fe560aa1ad8272015daef4d0f)
with [Suyash’s Halo 2 fork at 9a210b2](https://github.com/suyash67/halo2/tree/9a210b2287e187a3700e2582fe8e87203807939c).
The fork includes faster key construction and parallel binary projection.
The [fixture check](../comparison/check_public.inc) compares all 200 public input bytes.

### Control profiles

The control sweep includes `Epoch Fast`, `Epoch Compact`, standard `Epoch` and
`Hinoki`. The two experimental schedules share the same Hinoki comparison.

The [archived runner](https://github.com/ShieldedLabs/epoch-joinsplit/blob/399e696db6c1e9cad3033171967ba977734b798a/benchmarks/comparison/reproduce.py) stages both experimental schedules on the
measured revision 0065fe2. They keep its rank checks, entry answers and fresh
points. Both keep the final stage unchanged. Each has its own wire tag and
transcript domain. The [proof for the standard schedule](https://github.com/ShieldedLabs/epoch-joinsplit/blob/0065fe2995c9fca7b3bbb6ea4d149451915d0143/docs/protocol/rs.md)
does not establish security for either experimental schedule.

| Profile | Runner option | First two expansion factors | Queries | Query work bits | Maximum bytes |
| --- | --- | --- | --- | --- | --- |
| Epoch Fast | `current-fast` | 8×, 32× | 78, 47 | 14, 14 | 99,372 |
| Epoch Compact | `current-compact` | 32×, 128× | 45, 32 | 18, 18 | 74,988 |

Fast allows 96 draws per query nonce to obtain 78 distinct positions.
Compact retains the standard limit of 64.

Each process prepared, proved and verified once at a fixed worker count.
The Mac alternated standard Epoch with Hinoki and Fast with Compact.
The iPhone ran each profile separately with nominal thermal readings and
Low Power Mode off. Storage caches could persist between launches.

### December 17 experiments

The [crossed experiment](../comparison/crossed/README.md) records the
revisions, masking changes, launch order and replay commands.
The buffered sweep used the [six-worker study](six-worker/README.md)
build with the [buffered reader](https://github.com/suyash67/halo2/pull/2).
One iPhone warm-up stopped reporting and was restarted before measurement.
All 50 measured launches are included. The phone reported nominal thermal
state and Low Power Mode off. Mac CPU utilization was below 20% immediately
before each launch.
