"""Run Recovery at 1, 4 and 8 workers in independent processes."""

import argparse
import random
import subprocess
import sys
from pathlib import Path

from report import RS, read

here = Path(__file__).resolve().parent
repo = here.parent.parent
parser = argparse.ArgumentParser(description=__doc__)
for option in ["device", "bundle", "team"]:
    parser.add_argument("--" + option, required=True)
parser.add_argument("--skip-install", action="store_true")
parser.add_argument(
    "--repeats",
    type=int,
    choices=(0, 1, 2),
    default=0,
    help="Extra full passes. By default launch each setting once.",
)
parser.add_argument("--output", type=Path, default=repo / "target/new-runs")
args = parser.parse_args()
profile = RS
install = not args.skip_install
for block, seed in [("first", 44), ("repeat1", 54), ("repeat2", 54)][
    : 1 + args.repeats
]:
    out = args.output / block
    cases = [f"{profile.wire.lower()}@1/{w}" for w in (1, 4, 8)]
    random.Random(seed).shuffle(cases)
    if block == "repeat2":
        cases.reverse()
    pending = []
    for case in cases:
        record = out / (case.replace("/", "-") + ".json")
        if record.exists():
            read(record, profile)
        else:
            pending.append(case)
    if not pending:
        continue
    subprocess.run(
        [
            sys.executable,
            here / "device.py",
            *pending,
            "--work",
            repo / "target/phone",
            "--output",
            out,
            "--device",
            args.device,
            "--bundle",
            args.bundle,
            "--team",
            args.team,
            *([] if install else ["--skip-install"]),
        ],
        check=True,
    )
    install = False
