import os, sys, subprocess, json, time
from pathlib import Path
import ctypes

lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")


def ticks():
    counts = (ctypes.c_uint32 * 4)()
    length = ctypes.c_uint32(4)
    assert (
        lib.host_statistics(lib.mach_host_self(), 3, counts, ctypes.byref(length)) == 0
    )
    return tuple(counts)


def sample_gap():
    start = ticks()
    while True:
        time.sleep(0.6)
        end = ticks()
        dt = [(b - a) % 2**32 for a, b in zip(start, end)]
        # macOS occasionally returns a cached host statistics snapshot.
        if not sum(dt):
            continue
        busy = 100 * (1 - dt[2] / sum(dt))
        if "--quiet" not in sys.argv or busy < 20:
            return round(busy, 2)
        start = end


root = Path(sys.argv[1]).resolve() / "mac"
pair = ["rsm2", "hinoki"] if sys.argv[2] == "standard" else ["fast", "compact"]
blocks = [
    [6],
    [6, 1, 8, 4, 10],
    [10, 4, 6, 8, 1],
    [8, 10, 1, 6, 4],
    [4, 8, 10, 1, 6],
    [1, 6, 4, 10, 8],
]
# All three staged R1CS crates have the same package name and version.
# Check the actual executable, including when resuming after an interruption.
wire = {"fast": b"MXF2", "compact": b"MXC2", "rsm2": b"MXM2"}
for p in pair:
    if p in wire:
        binary = (root / p).read_bytes()
        assert [k for k, tag in wire.items() if tag in binary] == [p]
for i, workers in enumerate(blocks):
    for j, n in enumerate(workers):
        for p in pair[:: (-1) ** (i + j)]:
            dst = root / "samples" / p / str(i) / f"{p}@1-{n}.json"
            if dst.exists():
                continue
            dst.parent.mkdir(exist_ok=True, parents=True)
            exe = root / p
            busy = sample_gap()
            log = subprocess.check_output(
                [exe, str(n)],
                cwd=Path.cwd(),
                text=True,
                env=dict(os.environ, RAYON_NUM_THREADS=str(n)),
            )
            a, b = log.strip().splitlines()
            v = b.split(",")
            sample = dict(
                zip(
                    [
                        "prep_ms",
                        "prove_ms",
                        "verify_ms",
                        "bytes",
                        "peak_prove_bytes",
                        "through_proof_peak_bytes",
                    ],
                    [float(x) for x in v[:3]] + [int(x) for x in v[3:]],
                    strict=True,
                )
            )
            data = dict(
                profile=p,
                prior_cpu_pct=busy,
                workers=n,
                phase_ns=json.loads(a),
                **sample,
            )
            assert (
                len(data["phase_ns"]) == 20
                and data["bytes"] > 0
                and all(x > 0 for x in sample.values())
            )
            assert data["bytes"] % 32 == (6 if p == "hinoki" else 26)
            if p in wire:
                assert (
                    data["bytes"] <= {"fast": 99386, "compact": 75002, "rsm2": 83578}[p]
                )
            dst.write_text(json.dumps(data, indent=2) + "\n")
            print(i, n, p, b, flush=True)
