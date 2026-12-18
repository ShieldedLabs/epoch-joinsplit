"""Check relative links and the public proof vector in the documentation."""

from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


def documents():
    files = subprocess.check_output(
        [
            "git",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "*.md",
        ]
    )
    return {Path(f) for f in files.decode().split("\0") if f and Path(f).is_file()}


def headings(path):
    for title in re.findall(r"^#+ (.+)$", path.read_text(), re.M):
        yield re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-")


def links(path):
    for line, s in enumerate(path.read_text().splitlines(), 1):
        for dest in re.findall(r"\]\(([^)]+)\)", s):
            url = urlsplit(dest)
            if url.scheme or url.netloc:
                continue
            target = path.parent / unquote(url.path) if url.path else path
            anchor = unquote(url.fragment)
            ok = not url.path.startswith("/") and target.exists()
            if ok and anchor:
                if target.suffix == ".md":
                    ok = anchor in headings(target)
                else:
                    span = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
                    ok = span and 1 <= int(span[1]) <= int(span[2] or span[1]) <= len(
                        target.read_text().splitlines()
                    )
            if not ok:
                yield f"{path}:{line} broken link to {dest}"


def vector():
    size = int(Path("fixtures/recovery/proof.txt").read_text().split()[1])
    for file in ("docs/protocol/recovery.md", "benchmarks/README.md"):
        if f"{size:,} bytes" not in Path(file).read_text():
            yield f"{file} does not report the pinned Recovery vector size"


if __name__ == "__main__":
    errors = [error for path in sorted(documents()) for error in links(path)]
    errors.extend(vector())
    if errors:
        sys.exit("\n".join(errors))
