"""Local budgets for Recovery stages and shared Merkle paths."""

from functools import cache
from math import comb, isqrt
from typing import NamedTuple
from bounds import Code, ceildiv, path_cap

Q = 1 << 128


@cache
def probes(m, b, L, B_num, B_den, tag, terminal_discount=False):
    """Integer form of Carbon pair and weighted triple budgets with DriftLab's
    full-stage anchors and no interior promotion (FoldingPlan pp. 4-6).
    """
    assert (
        1 <= b <= 16 and m > b and B_den > 0 and 6 * B_den <= B_num <= (tag - 2) * B_den
    )
    pairs = L * (L - 1) // 2
    u = 1
    while 32 * Q * pairs * m**u > Q**u:
        u += 1
    best = None
    # Recovery solves one terminal coordinate per surviving equation.
    entry_cost = b + 1 - int(terminal_discount)
    while best is None or entry_cost * u + 2 * b - int(terminal_discount) <= best[0]:
        fresh = []
        for i in range(1, b + 1):
            c = (pairs * Q**i * min(Q**u, 32 * Q * (m - i) ** u)) // Q**u
            cap = min(Q * L, Q + c, (Q + isqrt(Q * Q + 8 * Q * c)) // 2)
            if Q * B_num + (cap if i < b else 0) * B_den > Q * tag * B_den:
                break
            z = 1
            while (
                128 * cap**3 * (m - i) ** z * B_den**2
                > 3 * B_num * (B_num - B_den) * Q**z
            ):
                z += 1
            fresh.append(z)
        else:
            cost = entry_cost * u + 2 * sum(fresh)
            point = (cost - (fresh[-1] if terminal_discount else 0), u, tuple(fresh))
            best = min(best or point, point)
        u += 1
    return best


def sampled(n, f, w, j, grind):
    # Twice the width for straight-line recovery. Maximum of the
    # unsaturated ramp times the without-replacement hit probability.
    a = f + 2 * w
    x = min(n, a - 1, max(f, j * (a + 1) // (j + 1)))
    return Q * (a - x) * comb(x, j) <= (2 * w << grind) * comb(n, j)


@cache
def queries(n, f, w, grind):
    assert f + 2 * w <= n
    lo, hi = 0, 1
    while not sampled(n, f, w, hi, grind):
        lo, hi = hi, min(hi * 2, n)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sampled(n, f, w, mid, grind):
            hi = mid
        else:
            lo = mid
    return hi


@cache
def siblings(logn, t, worst=False):
    occupied = 0
    n = 1 << logn
    for level in range(logn):
        bins = 1 << level
        if worst:
            occupied += min(t, bins)
        else:
            miss = 1.0
            for j in range(t):
                miss *= max(0, 1 - (n // bins) / (n - j))
            occupied += bins * (1 - miss)
    return 1 + occupied - t


class Stage(NamedTuple):
    m: int
    b: int
    code: Code
    ramp: int
    fold_pow: int
    query_pow: int
    u: int
    fresh: tuple
    t: int
    last: bool


def schedule(c, b, last, grind, fold):
    m = (c.k - 1).bit_length() + b
    f = c.a - 1
    # Start with two units for mixing. Use all slack after rounding the width.
    w = ceildiv(c.n - f, (1 << fold) - 2)
    ramp = max(6, ceildiv(c.n - f, w))  # Schedule.ramp in Lean
    _, u, z = probes(m, b, path_cap(c), ramp, 1, 1 << fold, last)
    t = queries(c.n, f, w, grind)
    return Stage(m, b, c, w, fold, grind, u, z, t, last)
