import fcntl
import json
import subprocess
import sys
from pathlib import Path

from experiment import BLOCKS

w = Path(sys.argv[2]).resolve() / "iphone"
lock = (w / "sweep.lock").open("a")
fcntl.flock(lock, fcntl.LOCK_EX)
profile = sys.argv[1]
installed = "--installed" in sys.argv
for i, workers in enumerate(BLOCKS):
    out = w / "samples" / profile / str(i)
    todo = []
    for n in workers:
        dest = out / f"{profile}@1-{n}.json"
        if dest.exists():
            if json.loads(dest.read_text())["status"] != "verified":
                raise ValueError(f"unverified launch in {dest}")
        else:
            todo.append(f"{profile}@1/{n}")
    if not todo:
        continue
    subprocess.run(
        [
            sys.executable,
            str(w.parent / "control/benchmarks/joinsplit_phone/device.py"),
            *todo,
            "--work",
            str(w),
            "--output",
            str(out),
            "--device",
            sys.argv[3],
            "--team",
            sys.argv[4],
            "--bundle",
            sys.argv[5],
            "--cool",
            *(["--skip-install"] if installed else []),
        ],
        check=True,
    )
    installed = True
