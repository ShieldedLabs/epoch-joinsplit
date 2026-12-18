"""Build the reader from Lean's declaration ranges, with no source allow-by-default."""

from collections import defaultdict
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "target"
DRIFT = ROOT / "verification/.lake/packages/drift"
def source(module):
    base = module.split(".")[0]
    project = {"Review", "Boundary", "Ironwood", "Privacy"}
    if base == "Drift":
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


def spans(root):
    return {(mod, i) for mod, name, lines in declarations(TARGET / f"{root}-deps.txt")
            for i in lines}


def modules(lines):
    result = defaultdict(set)
    for mod, i in lines:
        result[mod].add(i)
    return result


def count(lines):
    return sum(excerpt(mod, numbers, {})[0] for mod, numbers in modules(lines).items())

def signatures(roots):
    return {d["name"]: d for root in roots
            for d in json.loads((TARGET / f"{root}-types.json").read_text())}.values()


def context(reader, roots):
    types = defaultdict(dict)
    for decl in signatures(roots):
        if decl["line"] in types[decl["module"]]:
            raise ValueError(f"Conflicting Lean signatures at {decl['module']}:{decl['line']}")
        types[decl["module"]][decl["line"]] = (decl["name"].rpartition(".")[0], decl["signature"])
    result = ["# Lean signatures", "Use these to resolve section variables and implicit arguments."]
    for mod, entries in sorted(types.items()):
        sigs = [sig for _, (_, sig) in sorted(entries.items())]
        result.extend([f"## {mod}", "````lean\n" + "\n\n".join(sigs) + "\n````"])
    (TARGET / f"{reader}-types.md").write_text("\n\n".join(result) + "\n")
    return types


def excerpt(module, numbers, types, reader=None):
    path = source(module)
    lines = path.read_text().splitlines()
    if max(numbers) > len(lines):
        raise ValueError(f"Stale Lean ranges in {path}")
    block = []
    previous = count = 0
    namespace = None
    pending = None
    comment = False
    notes = []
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
            # Lean includes declaration documentation in its ranges. Preserve
            # explanations of the spec without counting them as definitions.
            if module.startswith("Spec.") and reader == "circuit":
                note = text.removeprefix("/--").removesuffix("-/").strip()
                if note:
                    notes.append("  -- " + note)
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
        block.extend(notes)
        notes.clear()
        block.append(line)
        count += 1
        previous = i
    if comment or notes or not block:
        raise ValueError(f"Incomplete source span in {module}")
    link = "../" + str(path.relative_to(ROOT)) + f"#L{min(numbers)}"
    anchor = module.lower().replace(".", "")
    info = f" · [types]({reader}-types.md#{anchor})" if types else ""
    return count, f"[{module}]({link}){info} · {count}\n\n````lean\n" + "\n".join(block) + "\n````"


def from_drift(module):
    return source(module).is_relative_to(DRIFT)


def drift_lines(lines):
    return count({(m, i) for m, i in lines if from_drift(m)})


def orchard_arrays():
    return {(mod, i) for mod, name, lines in declarations(TARGET / "opening-deps.txt")
            if mod == "Spec.Recovery.Orchard" and
            re.fullmatch(r"s\d+|rounds|matrix", name.split(".")[-1]) for i in lines}


RECOVERY = ("session", "recovery")
RECOVERY_COMPONENTS = {
    "knowledge": "Outer word extraction",
    "complete": "Honest acceptance in the typed oracle",
    "publish": "Publication in the typed oracle",
    "privacy": "Simulation for one independent attempt",
    "shared": "Released transcript on a shared compression table",
    "refusal": "Public scalar refusal",
    "field": "Refusal or singular reconstruction",
    "observer": "Adaptive observation of the Recovery sender",
}


def review_sections(reader):
    if reader == "circuit":
        return {"Circuit and opening": spans("circuit") - orchard_arrays(), "Orchard parameters": orchard_arrays()}
    if reader == "components":
        return {title: spans(root) for root, title in RECOVERY_COMPONENTS.items()}
    recovery = spans("recovery")
    arrays = orchard_arrays()
    if not arrays <= recovery:
        raise ValueError("The extractor no longer reaches the Orchard tables")
    return {
        "Knowledge soundness": recovery - arrays,
        "Honest acceptance": spans("honest") | spans("instance"),
        "Zero knowledge": spans("zk"),
        "Orchard parameters": arrays,
    }


def review_chapters(sections):
    """Print a shared definition in the first chapter that needs it."""
    result = {}
    seen = set()
    for title, reached in sections.items():
        result[title] = reached - seen
        seen.update(reached)
    return result


def statement(root):
    text = (TARGET / f"{root}-statement.txt").read_text()
    return f"```lean\n{text}```"


def review_reader(reader, roots):
    sections = review_sections(reader)
    chapters = review_chapters(sections)
    types = context(reader, roots)
    seen = set().union(*chapters.values())
    if reader == "circuit":
        if seen != spans("circuit"):
            raise ValueError("Unexpected circuit dependencies")
        intro = f"""# Circuit and opening

{statement("circuit")}

Review the result type and {count(chapters["Circuit and opening"]):,} definition lines.
The appendix contains {count(orchard_arrays()):,} lines of parameter data.
The loader checks the circuit before returning its matrix key. The equivalence
concerns existence of a satisfying assignment for each public input. It says
nothing about how a wire verifier establishes satisfiability."""
        notes = {"Circuit and opening": "Check the matrix equations, public input packing and opening predicate.",
                 "Orchard parameters": "Compare the constants with the pinned parameter file using `./check parameters`."}
    elif reader == "guarantees":
        if seen != spans("session"):
            raise ValueError("The three chapters must cover exactly the checked session")
        extra = chapters["Zero knowledge"]
        boundary = {"Review.Protocol.Recovery.ZeroKnowledge", "Review.Protocol.Recovery.realView",
                    "Review.Prefix.Rank.Sampler", "Review.Prefix.Rank.Sampler.run",
                    "Review.Prefix.Rank.Preserves", "Review.Prefix.yes"}
        names = {d["name"] for d in signatures(roots) if (d["module"], d["line"]) in extra}
        if names != boundary:
            raise ValueError(f"Zero-knowledge review boundary changed: {sorted(names ^ boundary)}")
        arrays = sections["Orchard parameters"]
        intro = f"""# Recovery guarantees

One checked circuit and key support all three guarantees in the typed random
oracle model. Read through **Zero knowledge** for **{count(seen - arrays):,} definition
lines**, including {drift_lines(seen):,} from Drift. The appendix holds {count(arrays):,} lines of
Orchard parameters. Together they cover all {count(seen):,} lines reached from the
loader's result type. Each shared definition appears once. Proof terms and
intermediate experiments are outside this review.

{statement("session")}"""
        notes = {
            "Knowledge soundness": """What can the extractor read, how much can it cost, and what must it recover?
The standalone loader below returns the verifier key with the extraction
guarantee. Check the failure bound against the verifier and the transfer
opening relation. Its Orchard tables are in the appendix.

""" + statement("recovery"),
            "Honest acceptance": """Check the covering placement and the satisfying witness, then follow the
sender into the same verifier. The first bound covers refusal. The second
also covers rejection. This chapter includes the checked session data.""",
            "Zero knowledge": f"""**{count(extra):,} additional lines** complete the review. On its own this guarantee
reaches {count(sections["Zero knowledge"]):,} lines, including
{drift_lines(sections["Zero knowledge"]):,} from Drift.

Check that the simulator is chosen before the observer and receives no
witness. Compare the real sender with the sampler on both publication and
refusal, including subsequent queries. The advantage for one attempt is at
most 977 / 2¹²⁸ for up to 2⁶³ adaptive observer calls. There is no runtime
bound on the simulator.""",
            "Orchard parameters": """These arrays belong to the transfer opening relation in Knowledge soundness.
Run `./check parameters` to compare them with the pinned parameter file.""",
        }
    else:
        intro = f"""# Component experiments

These experiments support the proofs. The full Recovery guarantees have
their own reader. The outer experiments use a supplied linear claim or
independent field draws. Stop before the final chapter to review only the
outer experiments. That chapter compares two views of the Recovery sender
which both retain the witness.

The experiments reach {count(seen):,} definition lines, including {drift_lines(seen):,} from Drift."""
        notes = {title: statement(root) for root, title in RECOVERY_COMPONENTS.items()}

    guide = ["| Chapter | Lines in isolation | New lines |", "|---|---:|---:|"]
    parts = []
    first = {"Knowledge soundness": "Review.Protocol.Extract",
             "Honest acceptance": "Review.Protocol.Complete",
             "Zero knowledge": "Review.Protocol.ZeroKnowledge"}
    for title, added in chapters.items():
        anchor = title.lower().replace(" ", "-")
        guide.append(f"| [{title}](#{anchor}) | {count(sections[title]):,} | {count(added):,} |")
        parts.extend([f"## {title}", notes[title]])
        grouped = modules(added)
        for mod in sorted(grouped, key=lambda m: (m != first.get(title), not m.startswith("Review.Protocol."), m)):
            parts.append(excerpt(mod, grouped[mod], types[mod], reader)[1])
    intro += "\n\nSee the [proof guide](../docs/verification/knowledge.md)."
    (TARGET / f"{reader}.md").write_text("\n\n".join([intro, "\n".join(guide), *parts]) + "\n")


if __name__ == "__main__":
    review_reader("circuit", ["circuit"])
    review_reader("guarantees", RECOVERY)
    review_reader("components", RECOVERY_COMPONENTS)
