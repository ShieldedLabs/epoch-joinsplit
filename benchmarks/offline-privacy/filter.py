"""Cost and scope of a proposed honest-prover nonce filter. No protocol changes."""
from fractions import Fraction
from math import comb

STAGES = [(2**20, 56), (2**18, 38), (2**17, 11)]
WIDTH = [16, 32]  # Width in the *next* stage.


def eligible(stage, positions):
    """Input is sorted and distinct. Reject a whole candidate, never individual draws."""
    if stage and (positions[0] < 2 or any(
        x < 64 and x // 2 == y // 2 for x, y in zip(positions, positions[1:])
    )):
        return False
    if stage == 2:
        return True
    w = WIDTH[stage]
    return sum(x // w == y // w for x, y in zip(positions, positions[1:])) <= 3


def cost(s, n, t):
    # After i draws the chance of hitting any occupied bucket is at most
    # i*(w-1)/(n-t+1). Sum products over four draw times, bounded by
    # (sum of the individual bounds)^4 / 4! even under conditioning.
    reject = Fraction()
    if s < 2:
        w = WIDTH[s]
        reject += Fraction(comb(t, 2) * (w - 1), n - t + 1)**4 / 24
    if s:
        reject += Fraction(2 * t, n) + 31 * Fraction(comb(t, 2), comb(n, 2))
    # Failure in 64 attempts requires at least 65-t duplicates before finishing.
    k = 65 - t
    cap = comb(64, k) * Fraction(t - 1, n) ** k
    print(f"Stage {s+1}: filter rejection <= {float(reject):.8g}, "
          f"extra grinding <= {float(100 * reject / (1 - reject)):.8g}%, "
          f"draw cap failure <= {float(cap):.4g}")


def check_link(s, counts):
    n, t = STAGES[s]
    m, u = STAGES[s + 1]
    w = WIDTH[s]
    # Nonzero lanes after interpolation on u current queries.
    lengths = [0] * w
    for i, count in enumerate(counts):
        for j in range(count):
            lengths[((2*j + 1) << i) % w] += 1
    if s == 1:
        lengths[16] -= 1  # reserved coordinate at stage 3
    free = [length - u for length in lengths[1:]]
    assert min(free) > 0 and sum(free) == [106, 218][s]

    # Each B blocks of w old positions have at most B+3 hits. In the low
    # prefix or band of size B, at most B/2 new hits for B <= 32.
    for b in (1, 2, 4, 8, 16, 32, 64):
        hits = min(b + 3, t)
        used = min(u, b // 2) if b <= 32 else u
        capacity = sum(min(b - used, d) for d in free)
        assert hits < capacity  # strict slack. The capacity only grows past 64.
    p = (1 - Fraction(comb(n - 2*w, t), comb(n, t))) * Fraction(comb(u, 2), comb(m, 2))
    print(f"Link {s+1}: band [2,4) collision probability {float(p):.8g}")
    # A complete adjacent pair recovers the odd endpoint. The first fold
    # also gives its sumcheck dot product and anchor and fresh readings.
    slots = counts[0] - (w // 2) * u - 1 - [2 + 4, 27 + 3][s]
    assert slots == 8 + s
    pairs = [w * (1000 + 73*i) + j for i in range(slots+1) for j in (0, 1)]
    assert not eligible(s, pairs)
    print(f"Link {s+1}: {slots+1} aligned pairs exceed the odd-mask budget")
    for old, new in [
        ([w + 3], [1]),
        ([2*w + 3], [2, 3]),
        (list(range(2*w, 4*w, 2)), [2]),
        (list(range(137*w, 138*w)), [1000]),
    ]:
        assert not (eligible(s, old) and eligible(s + 1, new))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for i, (n, t) in enumerate(STAGES):
        cost(i, n, t)
    check_link(0, [319, 194, 105, 58])
    check_link(1, [216, 143, 89, 62, 50])
