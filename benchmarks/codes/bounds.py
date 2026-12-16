"""Integer bounds for the Reed–Solomon schedule."""

from functools import cache
from math import comb
from typing import NamedTuple


class Code(NamedTuple):
    name: str
    n: int
    k: int
    a: int  # minimum agreement count, inclusive
    bits: int  # log2 scalar list cap, rounded up
@cache
def path_cap(c):
    """List size after interleaving."""
    if c.name == "exit":
        # Whole tables sharing k hits agree in every lane.
        return comb(c.n, c.k) // comb(c.a, c.k)
    return 2 << c.bits  # Generic projection loss is less than a factor of two.


def ceildiv(x, y):
    return -(-x // y)


def bits(x, y=1):
    """Least b with x/y <= 2^b, for x >= y > 0."""
    assert x >= y > 0
    b = x.bit_length() - y.bit_length()
    return b + int(x > (y << b))


@cache
def log_upper(x, y=1):
    """Upper bound log2(x/y) in units of 2^-32, by repeated squaring."""
    b = bits(x, y)
    if x == y << b:
        return b << 32
    b -= 1
    t = ceildiv(x << 96, y << b)
    for _ in range(32):
        t = ceildiv(t * t, 1 << 96)
        b *= 2
        if t >= 2 << 96:
            t = ceildiv(t, 2)
            b += 1
    return b + 1


@cache
def choose_bits(n, a):
    # Binomial theorem at p=a/n.
    if a == 0 or a == n:
        return 0
    return ceildiv(a * log_upper(n, a) + (n - a) * log_upper(n, n - a), 1 << 32)


def exit_code(n, k, a):
    """A set of k hits determines a unique message at the exit."""
    assert 1 < k <= a < n
    return Code("exit", n, k, a, bits(comb(n, k), comb(a, k)))
