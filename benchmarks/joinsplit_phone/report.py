"""Validate fresh-process measurements and summarize Recovery timings."""

import argparse
import csv
import json
import statistics
import sys
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
WORKERS = (1, 4, 8)
BLOCKS = ("first", "repeat1", "repeat2")
ROOT = HERE.parent.parent
DIGEST = (ROOT / "fixtures/recovery/kernel.blake3").read_text().strip()


class Profile(NamedTuple):
    wire: str
    protocol: str
    setup: str
    maximum: int


RS = Profile("RSM2", "epoch-joinsplit/rs-bijective/v1", "none", 83564)


def read(path, profile=RS):
    data = json.loads(path.read_text())
    if (
        data["status"] != "verified"
        or data["low_power"]
        or data["series"]["verify_workers"] != data["workers"]
    ):
        raise ValueError(f"invalid proof, low power mode or verifier count in {path}")
    series = data["series"]
    if (
        series.get("wire") != profile.wire
        or series.get("protocol") != profile.protocol
        or series.get("setup") != profile.setup
        or series.get("digest") != DIGEST
    ):
        raise ValueError(f"missing or incompatible protocol, setup or kernel in {path}")
    return data


def summaries(directory, profile=RS):
    case = profile.wire.lower()
    ids = set()
    reference = None
    for workers in WORKERS:
        samples = []
        for block in BLOCKS:
            path = directory / block / f"{case}@1-{workers}.json"
            if block != "first" and not path.parent.exists():
                continue
            data = read(path, profile)
            series = data["series"]
            (sample,) = series["samples"]
            device = tuple(data[k] for k in ("os", "model", "logical_cpus"))
            if reference is None:
                reference = device
            if not (
                device == reference
                and series["workers"] == data["workers"] == workers
                and data["run_id"] not in ids
                and data["case"] == f"{case}@1"
                and series["case"] == case
                and series["kernel"] == "recovery.iwk"
                and series["blowups"] == [16, 64, 1024]
                and sample["sample"] == 1
                and 0
                < sample["bytes"]
                == data["bytes"]
                <= sample["max_bytes"]
                == profile.maximum
                and 0 < series["proof_sampled_bytes"] <= sample["peak_prove_bytes"]
                and sample["peak_verified_bytes"] >= sample["peak_prove_bytes"]
                and sample["prove_ms"] > 0
                and sample["verify_ms"] > 0
            ):
                raise ValueError(f"unexpected input or duplicate launch in {path}")
            ids.add(data["run_id"])
            samples.append(sample)
        yield [
            workers,
            len(samples),
            *(
                statistics.median(s[k] for s in samples)
                for k in ("prove_ms", "verify_ms", "bytes")
            ),
            max(s["peak_prove_bytes"] for s in samples),
            sum(bool(s["thermal_before"] or s["thermal_after"]) for s in samples),
            profile.wire,
            profile.protocol,
            DIGEST,
            profile.setup,
            *reference,
        ]


def report(directory, profile=RS):
    # Validate the entire sweep before publishing any measurements.
    records = list(summaries(directory, profile))
    writer = csv.writer(sys.stdout)
    writer.writerow(
        [
            "workers",
            "launches",
            "prove_median_ms",
            "verify_median_ms",
            "median_bytes",
            "peak_through_proof_bytes",
            "non_nominal_launches",
            "wire",
            "protocol",
            "kernel_blake3",
            "setup",
            "os",
            "model",
            "logical_cpus",
        ]
    )
    writer.writerows(records)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "target/new-runs")
    args = parser.parse_args()
    report(args.output, RS)
