# Epoch and Hinoki on Recovery JoinSplit

[Open the slides](Epoch-vs-Hinoki.pdf) · [Summary](summary.csv) · [Worker medians](measurements.csv) · [Individual launches](runs.csv)

On 16 December 2026 we generated and verified 200 measured proofs on an iPhone 16
and a MacBook Air M4. We used [Epoch at 0065fe2](https://github.com/ShieldedLabs/epoch-joinsplit/commit/0065fe2995c9fca7b3bbb6ea4d149451915d0143)
and [Orchard at b1914ed](https://github.com/zcash/orchard/tree/b1914ed266ba738fe560aa1ad8272015daef4d0f)
with [Suyash’s Halo 2 fork at 9a210b2](https://github.com/suyash67/halo2/tree/9a210b2287e187a3700e2582fe8e87203807939c).
The fork includes faster key construction and parallel binary projection.
The [fixture check](../check_public.inc) compares all 200 public input bytes.

## Profiles

The slides compare Epoch Fast and Compact with the same Hinoki launches.
Each profile contributes 25 measured launches per device. The CSVs also
retain the 50 measurements of the standard configuration under `Epoch`.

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

## Worker charts

Each point uses five fresh processes. Each process prepares once, produces
one serialized proof and verifies it. The worker count stays fixed throughout.
We excluded one initial six-worker launch per profile and device from the
charts. The [eight initial launches](initial-launches.csv) are separate
observations. Every process read its own inputs and built a fresh key.
The OS could cache files between launches. We did not control storage
cache state.

We varied the order of worker counts across five rounds. The Mac alternated
standard Epoch with Hinoki in one sweep and Fast with Compact in a second.
The iPhone ran each profile separately. The phone reported nominal thermal
state at the start and end of every launch, with Low Power Mode off.

First proof is preparation plus proving within each launch. The charts
show the median of those sums. Proof size and peak proving memory cover
all 25 launches per profile and device. The Mac measures the interval peak.
The phone samples every 2 ms and can miss brief peaks. The separate
`through_proof_peak_bytes` field includes preparation.

See the [Mac](../README.md#run-on-a-mac) and [iPhone](../README.md#run-on-an-iphone)
commands for whole-call timings and [timing boundaries](../README.md#timing-boundaries).
The standard runner groups launches differently and omits internal timers.

## Phase charts

[Phase means](phases.csv) · [Individual phase timings](phase-trials.csv)

We timed phases in staged copies of both systems during the same launches
as the worker charts. Slides 6–10 use arithmetic means so components add to
the totals before rounding. The initial commitment includes encoding and
tree construction. Later commitments count toward the outer proof. Hinoki’s
inner time includes the reductions that produce the opening claim. Its
outer time covers BEEP.

Circuit evaluation includes Epoch’s final equation or Hinoki’s arithmetic
projection, bit weights and binary projection. Other time is the difference
between the whole call and the named phases. Columns beginning with `p_`
or `v_` provide additional, sometimes nested, measurements within those phases.

[Earlier slides and measurements](../README.md#earlier-measurements)
