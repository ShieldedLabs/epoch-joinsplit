# Archived Recovery comparison with a shared ordinary RS outer proof

[Paired samples](eight.csv) · [Run log](eight.log) · [Summary script](report.py)

This captures an earlier Johnson schedule (RSB1) and circuit. It predates
RSM2 and uses a different mask layout. The public input matched across both
implementations. Run `python3 benchmarks/results/common-outer/report.py` to validate
the accounting and recompute the means from the archived samples.
The generator for this dataset used a separate experimental source tree.
For current benchmarks see [the comparison runner](../../comparison/README.md).

## December 16, 2026 on Apple M4

Means over 16 pairs with eight workers, one warmup per prover, and
alternating order. All 32 timed proofs verified. Each warmup also rejected
separate inner and outer mutations. The logged one-minute system load
was 23.59–26.86, so treat absolute timings as machine-load dependent.

| Mean per transaction | Ironwood | Hinoki |
|---|---:|---:|
| Witness preparation | 45.49 ms | 93.13 ms |
| Initial commitment | 64.95 ms | 2.30 ms |
| Inner proof and bridge | 166.23 ms | 200.73 ms |
| Outer opening | 50.20 ms | 9.84 ms |
| **Full proving** | **326.87 ms** | **306.00 ms** |
| Full verification | 28.51 ms | 122.88 ms |
| Inner bytes | 1,918 | 20,254 |
| Outer bytes including commitment | 85,840 | 51,634 |
| Separate tag bytes | 4 | 0 |
| **Total bytes** | **87,762** | **71,888** |

Hinoki proved faster in 13 of 16 pairs. Median proving times were
316.5 ms for Ironwood and 296.5 ms for Hinoki. Ironwood saved 82.1 ms
on preparation plus the inner proof and spent 103.0 ms more on commitment
plus opening. It verified faster in all 16 pairs. The 18,336-byte inner
saving was smaller than the 34,206-byte increase in mean outer size.
