"""Offline nonzero specializations for the two-stage shear. See shear.md."""
from pathlib import Path
import re

import numpy as np

from check import I, M, TAPS, dot, elim, rank, spare, tails
from guard import side_blocks


def budget():
    # Degrees of pulled-back coordinates of the actual Lean wire.
    # q starts at the claim plus alpha times the independent mask weights.
    q = 2
    cost = 0
    i = 0
    for t, w, anchors, fresh in ((56, 16, 2, [4]*4), (38, 16, 2, [4]*4),
                                  (11, 32, 27, [3]*4 + [5])):
        cost += t * (w-1) * i + anchors * 20
        for f in fresh:
            cost += 2 * (q+i) + 19 * (anchors + 2*f)
            i += 1
            q = max(q+1, 1+20-i, 2)
        if i != 13:
            cost += t * (i+1)
    assert i == 13
    cost += 96 * i
    degree = 5*cost + 4 + 8 + 2*8 + 32*7 + 2*13 + 1
    assert (cost, degree) == (13001, 65284)
    print(f"Wire determinant degree ≤ {cost}, total ≤ {degree}")


def test():
    # Check the same nine lengths in Lean, the Rust probe and the full patch.
    here = Path(__file__).resolve().parent
    lean = (here.parents[1] / "verification/Privacy/MaskSupport.lean").read_text()
    runs = re.findall(r"fromList S. \(tails (\d+) \[([0-9, ]+)\]", lean)
    assert len(runs) == 2
    for (start, lengths), taps in zip(runs, TAPS):
        assert np.array_equal(taps, tails(int(start), list(map(int, lengths.split(",")))))
    for name in ("shear.rs", "ts02.patch"):
        rust = (here / name).read_text()
        actual = re.findall(r"tails::<(\d+)>\((\d+), &\[([0-9, ]+)\]\)", rust)
        assert [(int(n), i, a.replace(" ", "")) for n, i, a in actual] == [
            (len(taps), i, a.replace(" ", "")) for taps, (i, a) in zip(TAPS, runs)
        ]
    budget()
    folds = np.random.default_rng(1).integers(2, 256, 13, dtype=np.uint8)
    assert np.array_equal(I[I >> 8 == 1584], [I[spare]])
    for s, (side, layers) in enumerate(side_blocks(1, folds)):
        t, w = [(56, 16), (38, 16), (11, 32)][s]
        addresses = np.unique(I >> (4 * s))
        lengths = np.bincount(addresses % w)[1:]
        for a, length in enumerate(lengths, 1):
            assert np.array_equal(addresses[addresses % w == a] // w, np.arange(length))
        assert np.isin(w * np.arange(lengths.max()), addresses).all()
        cols = addresses[(addresses % w != 0) & (addresses // w >= t)]
        assert np.array_equal(layers, cols // w - t)
        eq = side
        if s:
            # Leading terms of inherited openings.
            taps = TAPS[s - 1]
            assert len(taps) == [56, 38][s - 1] and np.isin(taps, cols).all()
            assert len(set(taps)) == len(taps) and taps.min() >= prev_max
            eq = np.vstack([eq, cols == taps[:, None]])
        prev_max = lengths.max()
        if s == 2:
            eq = np.vstack([eq, cols == 1584])
        n = len(cols)
        assert eq.shape == (n, n) and rank(eq) == n
        print(f"Stage {s+1} rank {n}, including {eq.shape[0]-len(side)} coordinate constraints")
        if s < 2:
            leader, downstream, bit = [(897, 623, 9), (623, 1584, 10)][s]
            assert leader // w == t and lengths[leader % w - 1] == t + 1
            assert downstream & (1 << bit) and lengths.max() <= 1 << bit
            # The projected fresh reading plus (1+r) times the slope is V.
            slope = [4, 10][s]
            eq[slope + 6] ^= M[folds[4*s] ^ 1, eq[slope]]
            eq[slope] = cols == leader
            assert rank(eq) == n
            print(f"  nonzero response at {leader}")
        else:
            rhs = np.eye(1, n, n - 1, dtype=np.uint8)[0]
            b, _ = elim(np.column_stack([eq, rhs]), range(n))
            x = np.zeros(n, dtype=np.uint8)
            for i in reversed(range(n)):
                x[i] = b[i, -1] ^ dot(b[i, :-1], x)
            assert np.array_equal(dot(eq, x), rhs)
            shortest = np.array([17, 19])
            assert (lengths[shortest-1] == t + 2).all()
            high = w * np.arange(t, t + 2)[:, None] + shortest
            assert lengths.min() == t + 2 and np.isin(high, cols).all()
            minor = x[np.searchsorted(cols, high)]
            assert rank(minor) == 2
            print(f"  terminal movement minor {minor.tolist()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    test()
