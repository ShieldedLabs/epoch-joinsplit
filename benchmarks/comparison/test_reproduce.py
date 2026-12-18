import csv
import hashlib
import io
from argparse import Namespace
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, mock

import reproduce


class ComparisonTests(TestCase):
    def test_refreshes_missing_or_changed_circuit_even_at_same_size(self):
        with TemporaryDirectory() as tmp:
            circuit = Path(tmp) / "recovery.bin"
            circuit.write_bytes(b"new")
            for remote in (None, b"old", b"new"):
                with (
                    self.subTest(remote=remote),
                    mock.patch.object(reproduce, "adb") as adb,
                ):
                    adb.return_value = (
                        hashlib.sha256(remote).hexdigest() + "  recovery.bin"
                        if remote
                        else ""
                    )
                    reproduce.push_circuit(circuit)
                    if remote == b"new":
                        self.assertEqual(adb.call_count, 1)
                    else:
                        adb.assert_called_with(
                            "push",
                            str(circuit),
                            f"{reproduce.PHONE_DIR}/circuits/recovery.bin",
                        )

    def test_android_reads_status_after_the_last_cooldown(self):
        readings = [(3, True)] * 9 + [(0, False), (1, False)]
        with (
            mock.patch.object(reproduce, "thermal", side_effect=readings),
            mock.patch.object(reproduce.time, "sleep") as sleep,
            mock.patch.object(reproduce, "adb", return_value="result"),
        ):
            self.assertEqual(reproduce.android_launch("epoch", 8, 1), "result,0,1")
            self.assertEqual(sleep.call_args_list, [mock.call(10)] * 9)

    def test_incomplete_readings_cannot_pass_for_a_cool_phone(self):
        for limits in ["", "100 200 100"]:
            with mock.patch.object(
                reproduce, "adb", side_effect=["Thermal Status: 0", limits]
            ):
                with self.assertRaises(ValueError):
                    reproduce.thermal()

    def test_both_platforms_keep_launch_order_and_csv_columns(self):
        for platform in ("mac", "android"):
            args = Namespace(
                platform=platform,
                profile="hinoki",
                halo2="fork",
                repeats=2,
                workers=[6, 1],
            )
            output = io.StringIO()
            result = "1,2,3,4,5,6"
            with (
                self.subTest(platform=platform),
                mock.patch.object(reproduce, "build_cli", return_value=Path("binary")),
                mock.patch.object(
                    reproduce.subprocess, "check_output", return_value=result + "\n"
                ),
                mock.patch.object(reproduce, "adb", return_value=result),
                mock.patch.object(reproduce, "thermal", return_value=(0, False)),
                redirect_stdout(output),
            ):
                reproduce.cli(Path("."), args)
            records = list(csv.DictReader(output.getvalue().splitlines()))
            self.assertEqual(
                [(r["run"], r["workers"]) for r in records],
                [("1", "6"), ("1", "1"), ("2", "6"), ("2", "1")],
            )
            for record in records:
                self.assertEqual(record["through_proof_peak_bytes"], "6")
                self.assertNotIn(None, record)
                self.assertEqual(
                    record.get("thermal_after"), "0" if platform == "android" else None
                )
