"""Cross-check the production schedule and its integer inequalities."""

import unittest
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import size
import recovery
from bounds import choose_bits, log_upper
from plan import Q, probes, queries, sampled, siblings


class Certificates(unittest.TestCase):
    def test_default_rs(self):
        stages = recovery.production()
        first, second, last = stages
        self.assertEqual([s.ramp for s in stages], [197, 64, 4])
        self.assertEqual(size.PREFIX + 32 + 16 * first.u, 2004)
        self.assertEqual(first.code.k, second.code.k << second.b)
        self.assertEqual(second.code.k, last.code.k << last.b)
        self.assertLess(last.code.a**2, last.code.n * (last.code.k - 1))
        self.assertEqual((last.u, last.t, last.fresh), (27, 11, (3, 3, 3, 3, 5)))
        self.assertEqual(
            (round(size.size(stages)), size.size(stages, True)), (80847, 83564)
        )
        previous = recovery.production(rsm1=True)
        self.assertEqual([s.ramp for s in previous], [194, 58, 4])
        self.assertEqual(size.size(stages, True) - size.size(previous, True), 928)
        self.check_csv(stages, "rs-schedule.csv")

    def check_csv(self, stages, name):
        lines = ["k,log_n,anchors,fresh,queries,fold_bits,query_bits"]
        for s in stages:
            c = s.code
            fresh = "/".join(map(str, s.fresh))
            lines.append(
                f"{c.k},{c.n.bit_length() - 1},{s.u},{fresh},{s.t},{s.fold_pow},{s.query_pow}"
            )
        self.assertEqual(
            Path(__file__).with_name(name).read_text(),
            "\n".join(lines) + "\n",
        )

    def test_integer_logs(self):
        for n in range(1, 70):
            for a in range(1, n + 1):
                self.assertGreaterEqual(1 << choose_bits(n, a), comb(n, a))
                x = log_upper(n, a)
                # Round the upper bound up to units of 1/256, and down minus
                # one last-place unit. Compare with exact powers.
                self.assertGreaterEqual(a**256 << ((x + (1 << 24) - 1) >> 24), n**256)
                self.assertLessEqual(a**256 << (max(0, x - 1) >> 24), n**256)

    def test_endpoint_bound(self):
        for n in range(3, 24):
            for a in range(2, n):
                for lam in (1, 3, 7, 15, 64):
                    f = [
                        comb(n - i, a - i) * Fraction(n - i, a - i) ** lam
                        for i in range(a)
                    ]
                    for z in range(1, a):
                        self.assertEqual(max(f[0], f[z]), max(f[: z + 1]))

    def test_ramp_max(self):
        n = 32
        for f in range(1, 16):
            for width in range(1, 8):
                for t in range(1, 12):
                    for grind in (120, 123, 127):
                        brute = max(
                            Q * min(2 * width, max(0, f + 2 * width - x)) * comb(x, t)
                            for x in range(n + 1)
                        )
                        self.assertEqual(
                            sampled(n, f, width, t, grind),
                            brute <= (2 * width << grind) * comb(n, t),
                        )

    def test_paths(self):
        for t in range(1, 9):
            counts = [
                sum(len({i >> logn for i in q}) for logn in range(1, 4)) + 1 - t
                for q in combinations(range(8), t)
            ]
            self.assertAlmostEqual(siblings(3, t), sum(counts) / len(counts))
            self.assertEqual(siblings(3, t, True), max(counts))


if __name__ == "__main__":
    unittest.main()
