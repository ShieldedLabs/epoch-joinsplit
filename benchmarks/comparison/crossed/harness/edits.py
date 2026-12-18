"""Apply a benchmark port only when its anchors match the pinned source."""

import re


class Source:
    def __init__(self, path):
        self.path = path
        self.text = path.read_text()

    def _check(self, anchor, found, expected):
        if found != expected:
            raise ValueError(
                f"{self.path} expected {expected} matches for {anchor!r}, found {found}"
            )

    def replace(self, old, new, *, expected=1):
        self._check(old, self.text.count(old), expected)
        self.text = self.text.replace(old, new)

    def regex(self, pattern, new, *, expected=1):
        text, found = re.subn(pattern, new, self.text)
        self._check(pattern, found, expected)
        self.text = text

    def replace_until(self, start, stop, new):
        """Replace from the unique start through the text preceding stop."""
        self._check(start, self.text.count(start), 1)
        i = self.text.index(start)
        j = i + len(start)
        self._check(stop, self.text.count(stop, j), 1)
        self.text = self.text[:i] + new + self.text[self.text.index(stop, j) :]

    def write(self):
        self.path.write_text(self.text)


def patch(path, *pairs):
    source = Source(path)
    for old, new in pairs:
        source.replace(old, new)
    source.write()
