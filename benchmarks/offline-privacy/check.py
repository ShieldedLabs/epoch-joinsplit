"""Check the dimensions and pivot witnesses for Privacy/Query.lean.

The count and the set of leading indices are deterministic. The lower
coefficients may depend on any distinct positions. No trial tape,
secret, challenge specialization or rank heuristic enters the check.
"""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COUNTS = [520, 260, 130, 69, 520, 260, 130, 65, 272, 144, 88, 60, 50]


def check():
    for name in ("src/outer/layout.rs", "verification/Ironwood/Privacy/Inversion/Mask.lean"):
        assert str(COUNTS).replace(" ", "") in "".join((ROOT / name).read_text().split())
    with (ROOT / "benchmarks/codes/schedule.csv").open() as f:
        schedule = list(csv.DictReader(f))
    # LinkShear.taps uses the odd member of each pair. The second
    # shear must leave all 65 coefficients of the first grid unchanged.
    for prev, nxt, height, spare in [(0, 1, 65, 12), (1, 2, 65, 3)]:
        t = int(schedule[prev]["queries"])
        width = 1 << (len(schedule[nxt]["fresh"].split("/")) - 1)
        start = int(schedule[nxt]["queries"])
        taps = [2 * (width * d + lane) + 1
                for d in range(start, start + spare) for lane in range(width - 3)][:t]
        assert len(set(taps)) == t and min(taps) >= max(height, t)
        assert max(taps) < (65536, 4096)[prev]
    active = {(2*j + 1) << i for i, m in enumerate(COUNTS) for j in range(m)}
    active.update(j << 13 for j in range(128))
    assert len(active) == 2696 and max(active) < 2**20

    step, pending, inherited = 0, 0, 0
    direct, forms = 128, 0  # Start with the reconstructed terminal word.
    for stage, depth, reserve in zip(schedule, [0, 12, 3], [9, 27, 6], strict=True):
        t, anchors = int(stage["queries"]), int(stage["anchors"])
        fresh = list(map(int, stage["fresh"].split("/")))
        direct += ((1 << len(fresh)) - 1) * t + inherited + 3 * reserve
        for i, count in enumerate(fresh):
            m = COUNTS[step]
            # Arbitrary odd changes can be compensated at even addresses.
            assert {j//2 for j in active if j % 2} == set(range(m))
            assert all(2*j in active for j in range(m))
            active = {j//2 for j in active}
            width = 1 << (len(fresh)-i-1)
            lanes = width - (3 if i == 0 else 0)
            if i == 0:
                assert m == width * (t + reserve)
                assert inherited <= lanes * depth
            h = depth if i == 0 else 0
            pivots = [j for j in range(width*(t+h), m) if j % width < lanes]
            bits = (m-1).bit_length()
            for bit in range(bits):
                assert {j >> bit & 1 for j in pivots} == {0, 1}
            # One extra dimension permits replacing any one functional by two.
            ood = pending + anchors + count
            forms += ood + 2
            assert len(pivots) >= ood + 2 + 1
            inputs = ood * bits + 2 * len(pivots)
            degree = (ood + 1) * bits + 3
            assert bits <= 10 and ood + 2 <= 38
            assert inputs <= 512 and degree <= 512
            print(f"Fold {step+1:2}: {ood+2:2} forms on {len(pivots):3} pivots,"
                  f" {inputs:3} inputs, degree at most {degree}")
            pending = count
            step += 1
        pending += anchors
        inherited = t
    assert (direct, forms) == (2099, 274) and direct + forms == 2247 + 126
    assert step == len(COUNTS) and active == set(range(128)) and pending == 32


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check()
