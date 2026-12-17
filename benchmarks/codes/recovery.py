"""Price Recovery using Johnson for the first two stages and interpolation at the exit."""

import argparse

import size
from bounds import Code, ceildiv, exit_code
from plan import Stage, queries, schedule


def johnson(n, k, agreement, width):
    # Check the fixed agreement thresholds from the ordinary RS search.
    d = k - 1
    assert n * d < agreement**2
    cap = n * (agreement - d) // (agreement**2 - n * d)
    # Verify that the fixed widths in Outer.Stages cover the Johnson bound.
    assert width >= ceildiv(n - agreement + 1, (1 << 12) - cap)
    code = Code("rs", n, k, agreement, (cap - 1).bit_length())
    return Stage(
        k.bit_length() - 1 + 4,
        4,
        code,
        width,
        12,
        18,
        2,
        (4,) * 4,
        queries(n, agreement - 1, width, 18),
        False,
    )


def production():
    return (
        johnson(1 << 20, 65536, 268407, 197),
        johnson(1 << 18, 4096, 33643, 64),
        schedule(exit_code(1 << 17, 128, 134), 5, True, 18, 15),
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    stages = production()
    for i, s in enumerate(stages, 1):
        print(f"Stage {i}  {s.u} anchors, {s.fresh} fresh, {s.t} queries")
    print(f"Expected proof bytes  {round(size.size(stages)):,}")
    print(f"Maximum proof bytes   {size.size(stages, True):,}")
