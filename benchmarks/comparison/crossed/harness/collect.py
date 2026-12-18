"""Validate the complete crossed sweep before writing any of its seven tables."""

import csv
import sys
from pathlib import Path
from statistics import mean, median

from experiment import BLOCKS, read_launch

DEVICES = {"iphone": "iPhone 16", "mac": "MacBook Air M4"}
SYSTEMS = {
    "fast": "R1CS + Mixing Fast",
    "compact": "R1CS + Mixing Compact",
    "rsm2": "R1CS + Mixing",
    "hinoki": "Hinoki + Placement",
}
INITIAL = ("prep_ms", "prove_ms", "verify_ms", "first_proof_ms")
TIMES = (*INITIAL, "through_verify_ms")
PEAKS = ("proving_peak_bytes", "through_proof_peak_bytes")


def write(path, records):
    # The two systems have different detailed phase counters.
    fields = dict.fromkeys(k for record in records for k in record)
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        for record in records:
            writer.writerow(
                {
                    k: round(v, 6) if isinstance(v, float) else v
                    for k, v in record.items()
                }
            )


def collect(root):
    tokens = set()
    tables = {
        name: []
        for name in (
            "measurements",
            "summary",
            "runs",
            "phase-trials",
            "phases",
            "initial-launches",
            "conditions",
        )
    }
    for platform, device in DEVICES.items():
        for profile, label in SYSTEMS.items():
            directory = root / platform / "samples" / profile
            case = dict(device=device, profile=label)
            group = {w: [] for w in sorted(BLOCKS[1])}
            for trial, block in enumerate(BLOCKS):
                for workers in sorted(block):
                    path = directory / str(trial) / f"{profile}@1-{workers}.json"
                    run, phases, conditions = read_launch(
                        path, platform, profile, workers, tokens
                    )
                    key = dict(**case, workers=workers)
                    launch_id = dict(**key, trial=trial)
                    tables["conditions"].append({**launch_id, **conditions})
                    if trial == 0:
                        initial = {k: run[k] for k in (*INITIAL, "proof_bytes")}
                        tables["initial-launches"].append({**key, **initial})
                    else:
                        group[workers].append((launch_id, run, phases))
            summarize(tables, case, group)
    return tables


def summarize(tables, case, group):
    runs = []
    for workers, records in group.items():
        key = dict(**case, workers=workers)
        samples, phases = [], []
        for launch_id, run, metrics in records:
            samples.append(run)
            phases.append(metrics)
            runs.append({**launch_id, **run})
            tables["phase-trials"].append({**launch_id, **metrics})
        tables["phases"].append(
            dict(
                **key,
                trials=len(phases),
                **{k: mean(p[k] for p in phases) for k in phases[0]},
            )
        )
        tables["measurements"].append(
            dict(
                **key,
                launches=len(samples),
                **{
                    "median_" + k: median(r[k] for r in samples)
                    for k in (*TIMES, "proof_bytes", *PEAKS)
                },
                **{"max_" + k: max(r[k] for r in samples) for k in PEAKS},
            )
        )
    tables["runs"].extend(runs)
    peak = max(runs, key=lambda r: r["proving_peak_bytes"])
    tables["summary"].append(
        dict(
            **case,
            launches=len(runs),
            median_proof_bytes=median(r["proof_bytes"] for r in runs),
            max_proving_peak_bytes=peak["proving_peak_bytes"],
            workers_at_peak=peak["workers"],
            max_through_proof_peak_bytes=max(
                r["through_proof_peak_bytes"] for r in runs
            ),
        )
    )


if __name__ == "__main__":
    root = Path(sys.argv[1])
    tables = collect(root)
    out = root / "results"
    out.mkdir(exist_ok=True)
    for name, records in tables.items():
        write(out / f"{name}.csv", records)
    for record in tables["measurements"]:
        if record["workers"] == (6 if record["device"] == DEVICES["iphone"] else 8):
            print(
                *(record[k] for k in ("device", "profile", "workers", "launches")),
                *(
                    round(float(record["median_" + k]), 2)
                    for k in (*TIMES, "proof_bytes")
                ),
            )
    print(*tables["summary"], sep="\n")
