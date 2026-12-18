# Earlier Recovery measurements

These measurements cover previous experimental schedules. For their
commands and hardware details, use the [archived instructions](https://github.com/ShieldedLabs/epoch-joinsplit/blob/399e696db6c1e9cad3033171967ba977734b798a/benchmarks/comparison/README.md)
and [runner](https://github.com/ShieldedLabs/epoch-joinsplit/blob/399e696db6c1e9cad3033171967ba977734b798a/benchmarks/comparison/reproduce.py).
The current runner uses a single Recovery schedule.

| Experiment | Summary | Samples |
| --- | --- | --- |
| Four devices, earlier schedules | [Proof sizes and memory](summary.csv), [worker medians](measurements.csv) | [Launches](runs.csv) |
| Six-worker breakdown | [Phase means](phases.csv) | [Phase timings](phase-trials.csv) |
| Circuit loading | [Scaling](loader-scaling.csv) | [Trials](loader-trials.csv) |
| Decoding cutoff | [Paired differences](cutoff.csv) | [Trials](cutoff-trials.csv) |

Profile names recur across experiments. Keep these samples separate from
the [December 16–17 sweeps](../README.md). The earlier memory summary
uses decimal MB. The later sweep files use bytes.
