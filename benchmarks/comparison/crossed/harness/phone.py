import sys, subprocess, json
from pathlib import Path

w = Path(sys.argv[2]).resolve() / "iphone"
import fcntl

lock = (w / "sweep.lock").open("a")
fcntl.flock(lock, fcntl.LOCK_EX)
profile = sys.argv[1]
blocks = [
    [6],
    [6, 1, 8, 4, 10],
    [10, 4, 6, 8, 1],
    [8, 10, 1, 6, 4],
    [4, 8, 10, 1, 6],
    [1, 6, 4, 10, 8],
]
installed = "--installed" in sys.argv
for i, workers in enumerate(blocks):
    out = w / "samples" / profile / str(i)
    todo = []
    for n in workers:
        dest = out / f"{profile}@1-{n}.json"
        if dest.exists():
            assert json.loads(dest.read_text())["status"] == "verified"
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
