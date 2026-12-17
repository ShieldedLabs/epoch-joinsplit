"""Diagnostics for the unchanged basis and the proposed link alternative."""
from fractions import Fraction
from math import comb

import numpy as np

from check import I, M, TAPS, dot, exchange, make, n, rank, run


# Bit costs for coefficient indices. Each threshold separates exactly
# the interpolation prefix. The largest cost over all three stages is 60.
G = ([0, 0, 0, 1, 1, 1] + [3] * 10, [0, 1, 1, 2, 2, 6] + [8] * 6, [1, 1, 2, 3, 5, 5, 5])
WIDTH = (16, 16, 32)
QUERIES = (56, 38, 11)


def degree(j, g):
    return sum(d * ((j >> i) & 1) for i, d in enumerate(g))


def collisions():
    # Two disjoint low fibers. Inclusion/exclusion handles both hits.
    for w, N, t, N2, t2 in [
        (16, 2**20, 56, 2**18, 38),
        (32, 2**18, 38, 2**17, 11),
    ]:

        def avoid(size):
            return Fraction(comb(N - size, t), comb(N, t))

        one = (1 - avoid(w)) * Fraction(t2, N2)
        both = (1 - 2 * avoid(w) + avoid(2 * w)) * Fraction(
            t2 * (t2 - 1), N2 * (N2 - 1)
        )
        print(
            f"Width {w}: two known overlap events have union probability {float(2*one-both):.8g}"
        )


def scales():
    for i, (g, t) in enumerate(zip(G, QUERIES)):
        a = degree(np.arange(1 << len(g)), g)
        assert a[:t].max() < a[t:].min()
        if i == 2:
            break
        J = np.unique(I >> (4 * (i + 1)))
        P = exchange(J, TAPS[i])
        assert np.array_equal(np.sort(P), J)
        e = degree(P // WIDTH[i + 1], G[i + 1]) - degree(J, g)
        print(
            f"Link {i+1}: {np.count_nonzero(e)} scalings, exponents {e.min()} through {e.max()}"
        )
        yield J, P, e


def direct(x):
    """Independently replay the spare on dense stage words at the test point."""
    rng = np.random.default_rng(1)

    def draw(n):
        return rng.integers(2, 256, n, dtype=np.uint8)

    def ev(word, p):
        for r in p:
            word = M[1 ^ r, word[::2]] ^ M[r, word[1::2]]
        assert len(word) == 1
        return word[0]

    folds = draw(13)
    word = np.zeros(1 << 20, np.uint8)
    q = word.copy()
    word[I] = x
    q[I] = draw(n)
    assert dot(word, q) == 0
    i = 0
    for s, (t, w, a, ff) in enumerate(
        zip(QUERIES, WIDTH, (2, 2, 27), ([4] * 4, [4] * 4, [3] * 4 + [5]))
    ):
        if s:
            h = TAPS[s - 1]
            for v in (word, q):
                v[: len(h)], v[h] = v[h].copy(), v[: len(h)].copy()
        assert not word.reshape(-1, w)[:t, 1:].any()
        anchors = [draw(20 - i) for _ in range(a)]
        for p in anchors:
            assert ev(word, p) == 0
        for f in ff:
            r = folds[i]
            left, right = word[::2], word[1::2]
            assert dot(left, q[::2]) == 0
            assert dot(left ^ right, q[::2] ^ q[1::2]) == 0
            anchors = [p[1:] for p in anchors]
            for p in anchors + [draw(19 - i) for _ in range(f)]:
                assert ev(left, p) == ev(right, p) == 0
            word = M[1 ^ r, left] ^ M[r, right]
            q = M[1 ^ r, q[::2]] ^ M[r, q[1::2]]
            i += 1
        assert not word[:t].any()
    assert not word.any()
    print("Dense replay passed for all 13 folds")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    collisions()
    # Collapse to unshifted low coefficients without taps or swaps.
    A, S = make(1)
    extra = [
        np.where(mask == j, lam, 0)
        for t, (_, _, _, mask, lam) in zip(QUERIES, S[1:])
        for j in range(t)
    ]
    print("Plain prefix specialization rank", rank(np.vstack([A, extra])))
    reach = np.zeros(128, bool)
    maps = list(scales())
    for s in (2, 1, 0):
        reach = reach.repeat(WIDTH[s])
        if s:
            J, P, e = maps[s - 1]
            reach[J] = reach[P] | (e != 0) | (J != P)
    print("Original coordinates with a changed operation along their path", reach.sum())
    direct(run(1, links=True))
