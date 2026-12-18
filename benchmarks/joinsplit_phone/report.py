"""Validate fresh-process measurements and summarize Recovery timings."""

import argparse
import csv
import json
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKERS = (1, 4, 8)
BLOCKS = ("first", "repeat1", "repeat2")
ROOT = HERE.parent.parent
DIGEST = (ROOT / "fixtures/recovery/kernel.blake3").read_text().strip()
WIRE = "RSM3"
PROTOCOL = "epoch-joinsplit/rs-query/v1"
MAX_PROOF_BYTES = 83_564


def read(path):
    data = json.loads(path.read_text())
    if (
        data["status"] != "verified"
        or data["low_power"]
        or data["series"]["verify_workers"] != data["workers"]
    ):
        raise ValueError(f"invalid proof, low power mode or verifier count in {path}")
    series = data["series"]
    if (
        series.get("wire") != WIRE
        or series.get("protocol") != PROTOCOL
        or series.get("setup") != "none"
        or series.get("digest") != DIGEST
    ):
        raise ValueError(f"missing or incompatible protocol, setup or kernel in {path}")
    return data


def summaries(directory):
    ids = set()
    reference = None
    kernel = None
    for workers in WORKERS:
        samples = []
        for block in BLOCKS:
            path = directory / block / f"epoch@1-{workers}.json"
            if block != "first" and not path.parent.exists():
                continue
            data = read(path)
            series = data["series"]
            (sample,) = series["samples"]
            device = tuple(data[k] for k in ("os", "model", "logical_cpus"))
            if reference is None:
                reference = device
                kernel = series["kernel"]
            if not (
                device == reference
                and series["workers"] == data["workers"] == workers
                and data["run_id"] not in ids
                and data["case"] == "epoch@1"
                and series["case"] == "epoch"
                and series["kernel"] == kernel
                and kernel in ("recovery.iwk", "recovery.bin")
                and series["blowups"] == [16, 64, 1024]
                and sample["sample"] == 1
                and 0
                < sample["bytes"]
                == data["bytes"]
                <= sample["max_bytes"]
                == MAX_PROOF_BYTES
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
            WIRE,
            PROTOCOL,
            DIGEST,
            "none",
            *reference,
        ]


def report(directory):
    # Validate the entire sweep before publishing any measurements.
    records = list(summaries(directory))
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
    report(args.output)
