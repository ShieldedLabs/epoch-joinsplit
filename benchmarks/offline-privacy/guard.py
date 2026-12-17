"""Exact acceptance and bounds for local dependencies only. See guard.rs."""
from fractions import Fraction
from math import comb, log2


def acceptance(n, t, d):
    # One position per small group and at most two repeats across large
    # blocks. The occupancies are all ones, one double, one triple, or two doubles.
    blocks = n // (8*d)
    ways = comb(blocks, t) * 8**t
    ways += comb(blocks, t-1) * (t-1) * comb(8, 2) * 8**(t-2)
    ways += comb(blocks, t-2) * ((t-2) * comb(8, 3) * 8**(t-3)
                                + comb(t-2, 2) * comb(8, 2)**2 * 8**(t-4))
    return Fraction(ways * d**t, comb(n, t))


def probabilities():
    from itertools import combinations
    for d in (1, 2):
        n, t = 24*d, 4
        count = sum(len({x//d for x in sample}) == t and
                    len({x//(8*d) for x in sample}) >= t-2
                    for sample in combinations(range(n), t))
        assert acceptance(n, t, d) == Fraction(count, comb(n, t))

    a = [acceptance(2**20, 56, 2), acceptance(2**18, 38, 4), Fraction(1)]
    for i, p in enumerate(a):
        print(f"Stage {i+1} extra attempts {float(100*(1/p-1)):.8f}%")
    print(f"Equal-work mean {float(100*sum(1/p-1 for p in a)/3):.8f}%")
    q = 2**128
    # Exclude folds equal to 1 in stages 2 and 3.
    error = Fraction(9, q)
    for s, (old, n, t, h) in enumerate(((56, 2**18, 38, 10), (38, 2**17, 11, 11))):
        completion = old * Fraction(comb(n, t-h), comb(n, t)) / a[s+1]
        projection = comb(old, 6) * Fraction(6*q, (q-1)**3)
        error += completion + projection
        print(f"Link {s+1} completion bound 2^{log2(completion):.4f}, "
              f"six-point projection bound 2^{log2(projection):.4f}")
    print(f"Local bound 2^{log2(error):.4f}")


def side_blocks(seed, folds):
    """At fixed exit, isolate the side equations before the inherited RS queries."""
    import numpy as np
    from check import I, M, inv, make, rank, basis

    a, stages = make(seed, fixed_folds=folds)
    offset = 0
    for s, ((t, w, indices, mask, lam), side) in enumerate(zip(stages, [44, 50, 180])):
        offset += t * (w - 1)
        block = a[offset:offset + side]
        offset += side
        # Pull back a unit in the active stage word along its lane-zero path.
        _, j = np.unique(mask, return_index=True)
        assert np.array_equal(mask[j], indices) and lam[j].all()
        direct = M[block[:, j], inv[lam[j]]]
        cols = (indices % w != 0) & (indices // w >= t)
        zero = np.searchsorted(indices, indices[cols] // w * w)
        assert np.array_equal(indices[zero], indices[cols] // w * w)
        exit_lam = stages[s+1][4] if s < 2 else basis(folds, I)
        ratio = M[exit_lam[j[cols]], inv[exit_lam[j[zero]]]]
        reduced = direct[:, cols] ^ M[direct[:, zero], ratio]
        assert rank(reduced) == side
        yield reduced, indices[cols] // w - t
    assert offset == len(a) - 129


def check_local():
    import numpy as np
    from check import rank

    folds = np.random.default_rng(1).integers(2, 256, 13, dtype=np.uint8)
    probes = [list(side_blocks(seed, folds)) for seed in (1, 2)]
    for s, ((a, layers), (b, _)) in enumerate(zip(*probes)):
        dim, cols = a.shape
        print(f"Stage {s+1} local side rank {dim} of {cols} variables")
        for j in range((0, 10, 11)[s]):
            keep = layers != j
            # Is any form supported on just this degree in both row spaces?
            # Solve u*a=v*b, (u*a)[keep]=0. Both blocks have full row rank.
            if rank(a[:, keep]) == dim:
                continue
            joint = np.block([[a, a[:, keep]], [b, np.zeros_like(b[:, keep])]])
            assert rank(joint) == 2 * dim
        if s:
            print("  all single-layer intersections trivial")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    probabilities()
    check_local()
