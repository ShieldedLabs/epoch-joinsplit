"""Launch order, validation and phase accounting for the crossed experiment."""

import json
from math import isfinite
from pathlib import Path

KERNEL = (
    (Path(__file__).resolve().parents[4] / "fixtures/recovery/kernel.blake3")
    .read_text()
    .strip()
)
CONDITIONS = (
    "prior_cpu_pct",
    "thermal_before",
    "thermal_after",
    "low_power",
    "cooldown_seconds",
)

# The first block is a separate launch excluded from measured summaries.
BLOCKS = (
    (6,),
    (6, 1, 8, 4, 10),
    (10, 4, 6, 8, 1),
    (8, 10, 1, 6, 4),
    (4, 8, 10, 1, 6),
    (1, 6, 4, 10, 8),
)

# Wire tag, stage blowups and maximum serialized bytes.
MIXING = {
    "fast": ("MXF2", [8, 32, 1024], 99386),
    "compact": ("MXC2", [32, 128, 1024], 75002),
    "rsm2": ("MXM2", [16, 64, 1024], 83578),
}


def check_size(profile, size):
    if profile == "hinoki":
        valid = size > 0 and size % 32 == 6
    else:
        cap = MIXING[profile][2]
        valid = 0 < size <= cap and (cap - size) % 32 == 0
    if not valid:
        raise ValueError(f"unexpected {profile} proof length {size}")


def phone_sample(raw, profile, workers):
    series = raw["series"]
    (sample,) = series["samples"]
    if not (
        raw["status"] == "verified"
        and raw["model"] == "iPhone17,3"
        and raw["run_id"]
        and not raw["low_power"]
        and raw["thermal_before"] == raw["thermal_after"] == 0
        and sample["thermal_before"] == sample["thermal_after"] == 0
        and raw["case"] == f"{profile}@1"
        and series["case"] == profile
        and series["verify_workers"] == series["workers"] == workers
        and sample["bytes"] == raw["bytes"]
    ):
        raise ValueError("invalid phone launch")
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


def validate_launch(raw, platform, profile, workers):
    if raw["workers"] != workers:
        raise ValueError("unexpected worker count")
    check_size(profile, raw["bytes"])
    if platform == "iphone":
        series, sample, peak, life = phone_sample(raw, profile, workers)
    else:
        if raw["profile"] != profile or not 0 <= raw["prior_cpu_pct"] <= 100:
            raise ValueError("unexpected Mac profile or CPU reading")
        series = sample = raw
        peak, life = raw["peak_prove_bytes"], raw["through_proof_peak_bytes"]

    prep, prove, verify = series["prep_ms"], sample["prove_ms"], sample["verify_ms"]
    if not all(isfinite(x) and x > 0 for x in (prep, prove, verify, peak, life)):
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
    phases = phase_times(profile, series["phase_ns"], run)
    return run, phases, {k: raw.get(k) for k in CONDITIONS}


def read_launch(path, platform, profile, workers, tokens=None):
    try:
        raw = json.loads(path.read_text())
        launch = validate_launch(raw, platform, profile, workers)
        if platform == "iphone" and tokens is not None:
            if raw["run_id"] in tokens:
                raise ValueError("duplicate phone launch")
            tokens.add(raw["run_id"])
        return launch
    except (ValueError, KeyError, TypeError) as error:
        raise ValueError(f"{path} failed validation ({error})") from error


def phase_times(profile, counters, run):
    # Timer slots are assigned by instrument.py. Nested calls overlap.
    if len(counters) != 20 or not all(type(n) is int and n >= 0 for n in counters):
        raise ValueError("expected 20 nonnegative integer phase counters")
    a = [n / 1e6 for n in counters]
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
