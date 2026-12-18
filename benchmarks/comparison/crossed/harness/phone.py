import argparse
import fcntl
import subprocess
import sys
from pathlib import Path

from experiment import BLOCKS, MIXING, read_launch

parser = argparse.ArgumentParser(
    description="Run iPhone launches for the crossed experiment."
)
parser.add_argument("profile", choices=(*MIXING, "hinoki"))
parser.add_argument("work", type=Path)
parser.add_argument("device")
parser.add_argument("team")
parser.add_argument("bundle")
parser.add_argument(
    "--installed", action="store_true", help="Skip the initial app installation."
)
args = parser.parse_args()

w = args.work.resolve() / "iphone"
lock = (w / "sweep.lock").open("a")
fcntl.flock(lock, fcntl.LOCK_EX)
profile = args.profile
installed = args.installed
tokens = set()
for i, workers in enumerate(BLOCKS):
    out = w / "samples" / profile / str(i)
    todo = {}
    for n in workers:
        dest = out / f"{profile}@1-{n}.json"
        if dest.exists():
            read_launch(dest, "iphone", profile, n, tokens)
        else:
            todo[n] = dest
    if not todo:
        continue
    subprocess.run(
        [
            sys.executable,
            str(w.parent / "control/benchmarks/joinsplit_phone/device.py"),
            *(f"{profile}@1/{n}" for n in todo),
            "--work",
            str(w),
            "--output",
            str(out),
            "--device",
            args.device,
            "--team",
            args.team,
            "--bundle",
            args.bundle,
            "--cool",
            *(["--skip-install"] if installed else []),
        ],
        check=True,
    )
    for n, dest in todo.items():
        read_launch(dest, "iphone", profile, n, tokens)
    installed = True
