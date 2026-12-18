import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from experiment import MIXING, read_launch, validate_launch


class LaunchTests(TestCase):
    def setUp(self):
        phases = [1_000_000] * 12 + [0] * 8
        phases[5] = 3_000_000  # Includes the first and later commitments.
        self.sample = dict(
            profile="fast",
            workers=6,
            bytes=MIXING["fast"][2],
            prior_cpu_pct=5,
            prep_ms=1,
            prove_ms=10,
            verify_ms=8,
            phase_ns=phases,
            peak_prove_bytes=1000,
            through_proof_peak_bytes=1200,
        )

    def test_resumed_launch_matches_fresh_measurement(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "fast@1-6.json"
            path.write_text(json.dumps(self.sample))
            self.assertEqual(
                read_launch(path, "mac", "fast", 6),
                validate_launch(self.sample, "mac", "fast", 6),
            )
            with self.assertRaisesRegex(ValueError, "fast@1-6.json.*worker count"):
                read_launch(path, "mac", "fast", 8)

    def test_reject_bad_timings_before_reporting(self):
        for change in (
            dict(prep_ms=float("inf")),
            dict(prove_ms=0),
            dict(phase_ns=[1] * 19),
            dict(phase_ns=[1] * 19 + [-1]),
            dict(phase_ns=[1] * 11 + [2] + [0] * 8),
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate_launch({**self.sample, **change}, "mac", "fast", 6)
