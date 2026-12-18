import argparse
import ctypes
import json
import os
import subprocess
import time
from pathlib import Path

from experiment import BLOCKS, MIXING, read_launch, validate_launch

lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")


def ticks():
    counts = (ctypes.c_uint32 * 4)()
    length = ctypes.c_uint32(4)
    if lib.host_statistics(lib.mach_host_self(), 3, counts, ctypes.byref(length)):
        raise RuntimeError("cannot read host CPU counters")
    return tuple(counts)


def sample_gap(quiet):
    start = ticks()
    while True:
        time.sleep(0.6)
        end = ticks()
        dt = [(b - a) % 2**32 for a, b in zip(start, end)]
        # macOS occasionally returns a cached host statistics snapshot.
        if not sum(dt):
            continue
        busy = 100 * (1 - dt[2] / sum(dt))
        if not quiet or busy < 20:
            return round(busy, 2)
        start = end


pairs = {"standard": ("rsm2", "hinoki"), "variants": ("fast", "compact")}
parser = argparse.ArgumentParser(
    description="Run paired Mac launches for the crossed experiment."
)
parser.add_argument("work", type=Path)
parser.add_argument("pair", choices=pairs)
parser.add_argument(
    "--quiet", action="store_true", help="Wait for CPU usage below 20%%."
)
args = parser.parse_args()
root = args.work.resolve() / "mac"
pair = pairs[args.pair]

# All three staged R1CS crates have the same package name and version.
# Check the actual executable, including when resuming after an interruption.
for p in pair:
    if p in MIXING:
        binary = (root / p).read_bytes()
        matches = [k for k, (tag, _, _) in MIXING.items() if tag.encode() in binary]
        if matches != [p]:
            raise ValueError(f"wrong executable for {p}, found tags for {matches}")
for i, workers in enumerate(BLOCKS):
    for j, n in enumerate(workers):
        order = reversed(pair) if (i + j) % 2 else pair
        for p in order:
            dst = root / "samples" / p / str(i) / f"{p}@1-{n}.json"
            if dst.exists():
                read_launch(dst, "mac", p, n)
                continue
            dst.parent.mkdir(exist_ok=True, parents=True)
            exe = root / p
            busy = sample_gap(args.quiet)
            log = subprocess.check_output(
                [exe, str(n)],
                cwd=Path.cwd(),
                text=True,
                env=dict(os.environ, RAYON_NUM_THREADS=str(n)),
            )
            counters, measurements = log.strip().splitlines()
            prep, prove, verify, size, peak, life = measurements.split(",")
            data = dict(
                profile=p,
                prior_cpu_pct=busy,
                workers=n,
                phase_ns=json.loads(counters),
                prep_ms=float(prep),
                prove_ms=float(prove),
                verify_ms=float(verify),
                bytes=int(size),
                peak_prove_bytes=int(peak),
                through_proof_peak_bytes=int(life),
            )
            validate_launch(data, "mac", p, n)
            dst.write_text(json.dumps(data, indent=2) + "\n")
            print(i, n, p, measurements, flush=True)
