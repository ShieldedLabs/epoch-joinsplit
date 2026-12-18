from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from edits import Source, patch


class SourceTests(TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "case.rs"
        self.path.write_text("begin RSC2 RSF2 end")

    def test_failed_patch_leaves_file_unchanged(self):
        original = self.path.read_text()
        for anchor in ("missing", "RS"):
            with self.assertRaisesRegex(ValueError, "case.rs"):
                patch(self.path, ("begin", "changed"), (anchor, "new"))
            self.assertEqual(self.path.read_text(), original)

    def test_regex_checks_count_before_accepting_changes(self):
        source = Source(self.path)
        pattern = r"RS([FCM])2"
        with self.assertRaisesRegex(ValueError, "found 2"):
            source.regex(pattern, "")
        source.regex(pattern, r"MX\g<1>2", expected=2)
        self.assertEqual(source.text, "begin MXC2 MXF2 end")

    def test_block_requires_unique_ordered_anchors_and_preserves_stop(self):
        source = Source(self.path)
        for start, stop in [("begin", "RS"), ("RS", "end"), ("end", "begin")]:
            with self.assertRaises(ValueError):
                source.replace_until(start, stop, "new ")
        source.replace_until("begin", "end", "new ")
        self.assertEqual(source.text, "new end")
