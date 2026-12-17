"""Price Recovery. RS uses Johnson for the first two stages and interpolation at the exit."""

import argparse

import size
from bounds import Code, ceildiv, exit_code
from plan import Stage, queries, schedule


def johnson(n, k, agreement, width, anchors, fresh):
    # Check the fixed agreement thresholds from the ordinary RS search.
    d = k - 1
    assert n * d < agreement**2
    cap = n * (agreement - d) // (agreement**2 - n * d)
    # Verify that the fixed widths in Outer.ReedSolomon cover the Johnson bound.
    assert width >= ceildiv(n - agreement + 1, (1 << 12) - cap)
    code = Code("rs", n, k, agreement, (cap - 1).bit_length())
    return Stage(
        k.bit_length() - 1 + 4,
        4,
        code,
        width,
        12,
        18,
        anchors,
        (fresh,) * 4,
        queries(n, agreement - 1, width, 18),
        False,
    )


def production(*, rsm1=False):
    fresh = 1 if rsm1 else 4
    return (
        johnson(1 << 20, 65536, 268407, 194 if rsm1 else 197, 0 if rsm1 else 2, fresh),
        johnson(1 << 18, 4096, 33643, 58 if rsm1 else 64, 2, fresh),
        schedule(exit_code(1 << 17, 128, 134), 5, True, 18, 15),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rsm1", action="store_true", help="price the retired RSM1 schedule")
    stages = production(rsm1=parser.parse_args().rsm1)
    for i, s in enumerate(stages, 1):
        print(f"Stage {i}  {s.u} anchors, {s.fresh} fresh, {s.t} queries")
    print(f"Expected proof bytes  {round(size.size(stages)):,}")
    print(f"Maximum proof bytes   {size.size(stages, True):,}")
