"""Validate the complete crossed sweep before writing any of its seven tables."""

import csv
import json
import sys
from pathlib import Path
from statistics import mean, median

from experiment import BLOCKS, MIXING, check_size

DEVICES = {"iphone": "iPhone 16", "mac": "MacBook Air M4"}
SYSTEMS = {
    "fast": "R1CS + Mixing Fast",
    "compact": "R1CS + Mixing Compact",
    "rsm2": "R1CS + Mixing",
    "hinoki": "Hinoki + Placement",
}
KERNEL = (
    (Path(__file__).resolve().parents[4] / "fixtures/recovery/kernel.blake3")
    .read_text()
    .strip()
)
INITIAL = ("prep_ms", "prove_ms", "verify_ms", "first_proof_ms")
TIMES = (*INITIAL, "through_verify_ms")
CONDITIONS = (
    "prior_cpu_pct",
    "thermal_before",
    "thermal_after",
    "low_power",
    "cooldown_seconds",
)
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


def phone_sample(raw, profile, workers, tokens):
    series = raw["series"]
    (sample,) = series["samples"]
    if not (
        raw["status"] == "verified"
        and raw["model"] == "iPhone17,3"
        and raw["run_id"] not in tokens
        and not raw["low_power"]
        and raw["thermal_before"] == raw["thermal_after"] == 0
        and sample["thermal_before"] == sample["thermal_after"] == 0
        and raw["case"] == f"{profile}@1"
        and series["case"] == profile
        and series["verify_workers"] == series["workers"] == workers
        and sample["bytes"] == raw["bytes"]
    ):
        raise ValueError("invalid or duplicate phone launch")
    tokens.add(raw["run_id"])
    if profile == "hinoki":
        if not (
            series["halo2"] == "9a210b2287e187a3700e2582fe8e87203807939c"
            and series["orchard"] == "b1914ed266ba738fe560aa1ad8272015daef4d0f"
            and series["packed_words"] == 32768
        ):
            raise ValueError("unexpected Hinoki revision or layout")
    else:
        tag, blowups, cap = MIXING[profile]
        if not (
            series["wire"] == tag
            and series["blowups"] == blowups
            and sample["max_bytes"] == cap
            and series["digest"] == KERNEL
        ):
            raise ValueError("unexpected wire, schedule or circuit")
    return (
        series,
        sample,
        series["proof_sampled_bytes"],
        raw["peak_footprint_through_proof_bytes"],
    )


def launch(raw, platform, profile, workers, tokens):
    if raw["workers"] != workers:
        raise ValueError("unexpected worker count")
    check_size(profile, raw["bytes"])
    if platform == "iphone":
        series, sample, peak, life = phone_sample(raw, profile, workers, tokens)
    else:
        if raw["profile"] != profile or not 0 <= raw["prior_cpu_pct"] <= 100:
            raise ValueError("unexpected Mac profile or CPU reading")
        series = sample = raw
        peak, life = raw["peak_prove_bytes"], raw["through_proof_peak_bytes"]

    prep, prove, verify = series["prep_ms"], sample["prove_ms"], sample["verify_ms"]
    if not all(x > 0 for x in (prep, prove, verify, peak, life)):
        raise ValueError("missing timing or footprint")
    run = dict(
        prep_ms=prep,
        prove_ms=prove,
        verify_ms=verify,
        first_proof_ms=prep + prove,
        through_verify_ms=prep + prove + verify,
        proof_bytes=raw["bytes"],
        proving_peak_bytes=peak,
        through_proof_peak_bytes=life,
        thermal_before=raw.get("thermal_before"),
        thermal_after=raw.get("thermal_after"),
        load_ms=series.get("load_ms"),
        setup_ms=series.get("setup_ms"),
    )
    return run, series["phase_ns"]


def phase_times(profile, counters, run):
    # Timer slots are assigned by instrument.py. Nested calls overlap.
    a = [n / 1e6 for n in counters]
    if len(a) != 20:
        raise ValueError("expected 20 phase counters")
    if profile == "hinoki":
        if not (0 < a[18] <= a[16] <= a[13] and 0 < a[19] < a[5]):
            raise ValueError("inconsistent Hinoki projection timers")
        inner = a[3] + a[4] + (a[5] - a[15])
        outer = a[15]
        verify_inner = a[6] + a[7] + (a[8] - a[14] - a[18] - a[9] - a[10])
        verify_outer = a[14]
        evaluation = a[9] + a[10] + a[18]
        details = dict(
            p_full_opening_call=a[5],
            p_opening_except_beep=a[5] - a[15],
            p_arithmetic=a[3],
            p_bits_claim=a[4],
            p_beep=a[15],
            v_arithmetic_incl_projection=a[6],
            v_bits_claim_incl_weights=a[7],
            v_project_factors=a[9],
            v_evaluate_weights=a[10],
            v_bitz=a[12],
            v_opening_incl_binary=a[8],
            v_binary_batch_switch=a[13],
            v_beep=a[14],
            v_masked_binary=a[16],
            v_ring_switch=a[17],
            v_binary_project=a[18],
            p_binary_project=a[19],
        )
    else:
        if not (a[2] > 0 and 0 < a[11] <= a[9]):
            raise ValueError("inconsistent commitment or circuit timers")
        inner, outer = a[3] + a[4], a[5] - a[1]
        verify_inner, verify_outer = a[6] + a[7], a[8]
        evaluation = a[9] + a[10]
        details = dict(
            p_all_commitments=a[1] + a[2],
            p_outer_except_commits=a[5] - a[1] - a[2],
            p_initial_commit=a[1],
            p_later_commits=a[2],
            p_inner_core=a[3],
            p_bridge_wire=a[4],
            v_inner_transcript=a[6],
            v_crossing=a[7],
            v_linear_with_eq=a[9],
            v_outer_terms=a[10],
            v_circuit_terminal=a[11],
        )
    prove = dict(witness=a[0], commit=a[1], inner=inner, outer=outer)
    verify = dict(inner=verify_inner, outer=verify_outer, evaluation=evaluation)
    metrics = dict(prep_ms=run["prep_ms"], first_proof_ms=run["first_proof_ms"])
    for prefix, fields in [("prove", prove), ("verify", verify)]:
        total = run[prefix + "_ms"]
        fields["other"] = total - sum(fields.values())
        if not all(x > 0 for x in fields.values()):
            raise ValueError(f"inconsistent {prefix} phases")
        metrics[prefix + "_ms"] = total
        metrics.update({f"{prefix}_{k}_ms": v for k, v in fields.items()})
    details["commit_and_outer"] = prove["commit"] + outer
    metrics.update({k + "_ms": v for k, v in details.items()})
    return metrics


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
                    try:
                        raw = json.loads(path.read_text())
                        run, counters = launch(raw, platform, profile, workers, tokens)
                        phases = phase_times(profile, counters, run)
                    except (ValueError, KeyError, TypeError) as error:
                        raise ValueError(
                            f"{path} failed validation ({error})"
                        ) from error
                    key = dict(**case, workers=workers)
                    launch_id = dict(**key, trial=trial)
                    conditions = {k: raw.get(k) for k in CONDITIONS}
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
