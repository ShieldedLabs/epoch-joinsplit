"""Build the reader from Lean's declaration ranges, with no source allow-by-default."""

from collections import defaultdict
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "target"
DRIFT = ROOT / "verification/.lake/packages/drift"

# Every source module belongs to one chapter. Within a chapter, follow
# the verifier's call order where possible. Arrays are data from Orchard.
CHAPTERS = {
    "Knowledge": "Review.Knowledge Boundary.Ideal Ironwood.Online.Backward",
    "Verifier": """Review.Verifier Boundary.Reference Review.Inner Boundary.VerifyInner
        Boundary.VerifyOuter Ironwood.Online.Replay""",
    "Requests": """Ironwood.Online.Log Ironwood.Composition.Requests Ironwood.Outer.Oracle
        Ironwood.Outer.Link Ironwood.Outer.Terminal Ironwood.Outer.Routes""",
    "Trials": """Boundary.InnerTrial Ironwood.Inner.Attempts Boundary.MaskedPath
        Ironwood.Composition.Tape Ironwood.Inner.Packet""",
    "Bridge": """Ironwood.Composition.Layout Ironwood.Composition.Bridge
        Ironwood.Inner.Replay Ironwood.Inner.Sumcheck Ironwood.Inner.Switch""",
    "Weights": """Ironwood.Privacy.Inversion.Mask Ironwood.Privacy.Algebra.Coordinates
        Ironwood.Privacy.Algebra.Order Ironwood.Commitment.Address""",
    "Folds": """Ironwood.Outer.Wire Ironwood.Outer.Disclosure Ironwood.Outer.Opening
        Ironwood.Outer.Pin Ironwood.Outer.Reconstruct""",
    "Encoding": "Boundary.Equations Ironwood.Outer.Certified Ironwood.Outer.Batch",
    "Profiles": """Ironwood.Outer.Schedule Ironwood.Outer.Stages
        Ironwood.Outer.Profile Ironwood.Inner.Friendly Ironwood.Inner.Concrete Ironwood.Inner.Skip""",
    "Merkle": """Boundary.Authentication Ironwood.Commitment.Opening Ironwood.Commitment.Projection Ironwood.Commitment.Layout
        Ironwood.Commitment.Leaf Ironwood.Commitment.Tree Ironwood.Commitment.TreeLog Ironwood.Commitment.History""",
    "Computation": "Review.Cost",
    "Probability": "library.Core Boundary.Program Ironwood.Outer.Family Ironwood.Outer.Join library.FiatShamir.Blake3",
    "Tables": "library.Binary library.Agreement Ironwood.Coding.Index",
    "Drift": "examples.LaneSkip examples.Sumcheck examples.R1CS examples.Frobenius examples.Folding",
    "Field": "Ironwood.Inner.Tower",
    "Interface": "Security.Opening Review.Payload Spec.Bytes",
    "Transfer": "Spec.RecoveryJoinSplit Spec.Recovery.Primitives Spec.Recovery.Orchard",
    "Hashes": "Spec.Blake3 Spec.Recovery.Blake2b",
    "Parameters": "",
}


def chapter(module, name):
    if module == "Spec.Recovery.Orchard" and re.fullmatch(r"s\d+|rounds|matrix", name.split(".")[-1]):
        return "Parameters"
    matches = [key for key, modules in CHAPTERS.items() if module in modules.split()]
    if len(matches) != 1:
        raise ValueError(f"Place {module} in exactly one chapter")
    return matches[0]


def source(module):
    base = module.split(".")[0]
    project = {"Review", "Boundary", "Ironwood"}
    if base in {"examples", "library"}:
        folder = DRIFT
    else:
        folder = ROOT / ("verification" if base in project else "lean")
    return folder / (module.replace(".", "/") + ".lean")


def declarations(path):
    for entry in path.read_text().splitlines():
        mod, start, end, name = entry.split(" ", 3)
        lo, hi = int(start), int(end)
        if lo == hi == 0:
            # The compiler can share a pattern matcher across definitions.
            # Lean follows the generated declaration's dependencies as usual.
            suffix = r"\.(match_\d+|_f|_autoParam|_sparseCasesOn_\d+|ctorIdx|brecOn\.go|instInhabited\w+\.default)$"
            if not re.search(suffix, name):
                raise ValueError(f"No Lean source position for {name}")
            continue
        if not 1 <= lo <= hi:
            raise ValueError(entry)
        yield mod, name, range(lo, hi + 1)


def spans():
    groups = {key: defaultdict(set) for key in CHAPTERS}
    for mod, name, numbers in declarations(TARGET / "review-deps.txt"):
        groups[chapter(mod, name)][mod].update(numbers)
    return groups


def context():
    types = defaultdict(dict)
    for decl in json.loads((TARGET / "review-types.json").read_text()):
        types[decl["module"]][decl["line"]] = (decl["name"].rpartition(".")[0], decl["signature"])
    result = ["# Lean signatures", "Use these to resolve section variables and implicit arguments."]
    for mod, entries in sorted(types.items()):
        sigs = [sig for _, (_, sig) in sorted(entries.items())]
        result.extend([f"## {mod}", "````lean\n" + "\n\n".join(sigs) + "\n````"])
    (TARGET / "knowledge-types.md").write_text("\n\n".join(result) + "\n")
    return types


def excerpt(module, numbers, types):
    path = source(module)
    lines = path.read_text().splitlines()
    if max(numbers) > len(lines):
        raise ValueError(f"Stale Lean ranges in {path}")
    block = []
    previous = count = 0
    namespace = None
    pending = None
    comment = False
    for i in sorted(numbers):
        if i in types:
            pending = types[i][0]
        line = lines[i-1].rstrip()
        text = line.lstrip()
        if not comment and not text:
            continue
        # Preserve the author's short explanations inside a definition.
        # Only source code contributes to the review budget.
        if not comment and text.startswith("--"):
            if block and text != line:
                block.append(line)
                previous = i
            continue
        if not comment and text.startswith("/-"):
            comment = True
        if comment:
            if "-/" in line:
                if not line.endswith("-/"):
                    raise ValueError(f"Code after comment at {module}:{i}")
                comment = False
            continue
        if block and (i > previous + 1 or text == line and not text.startswith("|")):
            block.append("")
        if pending and namespace != pending:
            block.append(f"-- {pending}")
            namespace = pending
        block.append(line)
        count += 1
        previous = i
    if comment or not block:
        raise ValueError(f"Incomplete source span in {module}")
    link = "../" + str(path.relative_to(ROOT)) + f"#L{min(numbers)}"
    anchor = module.lower().replace(".", "")
    info = f" · [types](knowledge-types.md#{anchor})" if types else ""
    return count, f"[{module}]({link}){info} · {count}\n\n````lean\n" + "\n".join(block) + "\n````"


def baseline():
    by_module = defaultdict(set)
    for mod, _, numbers in declarations(TARGET / "reference-deps.txt"):
        by_module[mod].update(numbers)
    total = sum(excerpt(mod, numbers, {})[0] for mod, numbers in by_module.items())
    return total, len(by_module)


def render(groups):
    types = context()
    guide = (ROOT / "review/Knowledge.md").read_text()
    sections = {}
    sizes = {}
    for key, modules in groups.items():
        order = list(dict.fromkeys(CHAPTERS[key].split() + list(modules)))
        if not modules or set(order) != set(modules):
            raise ValueError(f"Stale chapter {key}, check {set(order) ^ set(modules)}")
        size, pieces = 0, []
        for mod in order:
            n, block = excerpt(mod, modules[mod], types[mod])
            size += n
            pieces.append(block)
        sizes[key] = size
        sections[key] = "\n\n".join(pieces)
    core = sum(sizes[k] for k in ("Knowledge", "Verifier", "Requests", "Trials",
                                  "Bridge", "Weights", "Folds", "Encoding"))
    full = sum(sizes.values()) - sizes["Parameters"]
    spec = sizes["Transfer"] + sizes["Hashes"]
    review = full - spec
    protocol = core + sizes["Profiles"] + sizes["Merkle"]
    shared = review - protocol - sizes["Interface"]
    total, before = baseline()
    after = len({mod for group in groups.values() for mod in group})
    print(f"Non-application review {review} including shared machinery and witness interface. "
          f"With application {full}, plus {sizes['Parameters']} lines of Orchard data.")
    print(f"Same checkout including application, excluding Orchard data. "
          f"Reference {total - sizes['Parameters']} lines in {before} modules. "
          f"Reader {full} lines in {after} modules.")
    counts = f"""| What to read | Definition lines |
| --- | ---: |
| Claim, verifier, requests and equations through Encoding | {core} |
| Concrete profiles and Merkle checks | {protocol - core} |
| Shared cost, probability, tables, Drift reductions and field definitions | {shared} |
| Statement and witness interface | {sizes['Interface']} |
| **Total outside the application specification** | **{review}** |
| Additional transfer rules and application hashes | {spec} |
| **Total with the specification** | **{full:,}** |
| Orchard constant arrays checked separately | {sizes['Parameters']:,} |

"""
    for key, size in sizes.items():
        if key == "Parameters":
            continue
        marker = f"<!-- {key} -->"
        if guide.count(marker) != 1:
            raise ValueError(f"Missing or duplicate {marker}")
        guide = guide.replace(marker, sections[key])
        counts += f"[{key}](#{key.lower()}) ({size}) · "
    if guide.count("<!-- Contents -->") != 1:
        raise ValueError("Missing or duplicate contents table")
    guide = guide.replace("<!-- Contents -->", counts.removesuffix(" · "))
    (TARGET / "knowledge.md").write_text(guide)
    if core >= 500 or review >= 900:
        raise ValueError("Review budget exceeded. See target/knowledge.md for the breakdown.")


if __name__ == "__main__":
    render(spans())
