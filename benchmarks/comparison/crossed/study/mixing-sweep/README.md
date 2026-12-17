# Hinoki mixing worker sweep

On 17 December 2026, the iPhone 16 and MacBook Air M4 each verified five
measured proofs at 1, 4, 6, 8 and 10 workers. The sweep uses the Hinoki
benchmark build from the [six-worker study](../README.md) with the
[buffered reader](https://github.com/suyash67/halo2/pull/2).
Each launch prepares a key, produces a serialized proof and verifies it.

[Worker medians](measurements.csv) · [Individual launches](runs.csv) ·
[Phase means](phases.csv) · [Phase timings](phase-trials.csv) ·
[Proof size and memory](summary.csv) · [Conditions](conditions.csv) ·
[Warm-ups](initial-launches.csv)

The driver used the [crossed sweep](../../README.md) worker order and
timing boundaries. One iPhone warm-up stopped reporting before any measured
trials and was restarted. Both devices completed a six-worker warm-up before
measurement. Trial zero is excluded. All 50 measured launches are included.
The phone reported nominal thermal state at both ends of each launch with
Low Power Mode off. Mac CPU utilization was below 20% immediately before
each launch. Other work can still affect small differences.

## Reading the four-pairing slides

| Pairing | Source | Profile |
| --- | --- | --- |
| R1CS with placement | [December 16](../../../current/phase-trials.csv) | Epoch Fast |
| R1CS with mixing | [Crossed sweep](../../phase-trials.csv) | R1CS + Mixing Fast |
| Hinoki with placement | [Crossed sweep](../../phase-trials.csv) | Hinoki + Placement |
| Hinoki with mixing | [This sweep](phase-trials.csv) | Hinoki + Mixing |

Worker curves use medians. For inner proofs, pool both masking methods per
device, worker count and inner proof. Add witness generation to inner proving
within each launch. For outer proofs, show initial commitment, outer proving,
opening checks and circuit evaluation separately. The initial commitment
timer includes message preparation at 32K words. At 1M words, mixing runs
under outer proving, while placement fills slots during witness generation.
Later commitments count toward outer proving at both sizes.

Opening checks cover sumcheck rounds and authenticated queries. At 1M
words the mixing verifier also transforms the weights in this interval.
For placement, the verifier draws mask coefficients in the bridge and
evaluates them in the final equation. At 32K words the opening timer
covers BEEP verification. Ring switching belongs to the bridge.

Use the Fast profile for the 1M-word case. The 32K-word case also changes
the circuit representation and opening schedule, so compare masking within
each case.

The six-worker summary uses medians from these sweeps. Phase breakdowns
use arithmetic means at six workers so the components add before rounding
and residual processing. Proof size is the median and memory is the
largest observed proving footprint over all 25 launches per pairing per
device. The schedule comparison also includes Standard and Compact from
both R1CS datasets. These measurements do not establish equivalent security.
