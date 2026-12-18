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


def check_circuit_counts(lines, arrays):
    """Check the four-section review table against Lean's source ranges."""
    definitions = lines - arrays
    local = {(m, i) for m, i in definitions if m == "Review.Circuit"}
    spec = spans("opening") - local - arrays
    if definitions != local | spec:
        raise ValueError("Unexpected dependency outside the circuit claim and specification")
    expected = [
        f"| This file | {count(local):,} | 0 |",
        f"| Specification | {count(spec):,} | {count(arrays):,} |",
        f"| Total | {count(definitions):,} | {count(arrays):,} |",
    ]
    text = source("Review.Circuit").read_text()
    for figure in expected:
        if figure not in text:
            raise ValueError(f"Update the review counts in Review/Circuit.lean. Expected {figure}")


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
        r1cs, spec, arrays = spans("r1cs"), spans("opening"), orchard_arrays()
        bridge = spans("bridge") - r1cs - spec
        # Keep implementation details out of the contract. Never omit an
        # unexpected dependency from the reader to make the audit pass.
        if set(modules(r1cs | bridge)) != {"Review.Circuit"} or not r1cs or not bridge:
            raise ValueError("Unexpected dependencies in the R1CS definition or witness bridge")
        if any(m not in {"Security.Opening", "Review.Circuit"} and not m.startswith("Spec.")
               for m in modules(spec)):
            raise ValueError("The opening predicate depends on a non-specification module")
        interface = {name for mod, name, _ in declarations(TARGET / "opening-deps.txt")
                     if mod == "Review.Circuit"}
        if interface != {"Review.IronwoodJoinSplit.AuxiliaryInput", "Review.IronwoodJoinSplit.Satisfies"}:
            raise ValueError(f"Unexpected specification interface: {interface}")
        if not arrays or not arrays <= spec:
            raise ValueError("Missing Orchard parameters in the opening predicate")
        return {
            "Binary R1CS with copies": r1cs,
            "JoinSplit specification": spec - arrays,
            "Witness bridge": bridge,
            "Recovery circuit": spans("circuit") - r1cs - spec - bridge,
            "Orchard parameters": arrays,
        }
    if reader == "components":
        return {title: spans(root) for root, title in RECOVERY_COMPONENTS.items()}
    recovery = spans("recovery")
    arrays = orchard_arrays()
    if not arrays <= recovery:
        raise ValueError("The extractor no longer reaches the Orchard tables")
    return {
        "Knowledge soundness": recovery - arrays,
        "Honest acceptance": spans("honest"),
        "R1CS witnesses": (spans("r1cs-acceptance") | spans("r1cs-extraction")) - arrays,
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
        check_circuit_counts(seen, orchard_arrays())
        intro = f"""# From a circuit witness to a transfer

For the same 200 public bytes, which private transfers can the circuit represent?
All four sections together cover **{count(seen - orchard_arrays()):,} lines of Lean definitions**.
The appendix holds {count(orchard_arrays()):,} lines of Orchard parameters. Each definition appears
once, in the first section that uses it. The Recovery section covers the claim
about successful reads. Reader and decoder implementations, the proof system,
and the Rust codec are outside this count.
Run `./check review` for the artifact, deployment image and parameter checks."""
        notes = {
            "Binary R1CS with copies": """**Which assignments satisfy the equations?** The first `p` bits of
`w` must match the public bits `x`. Each list of indices selects bits to XOR.
For each multiplication constraint, the AND of the first two results must equal
the third. Each linear copy constraint must XOR to zero. The two families can
have different sizes.""",
            "JoinSplit specification": """**Which transfers satisfy the IronwoodJoinSplit statement?**
Start at `IronwoodJoinSplit.Satisfies` and follow `Opens`.
Check the encoding of the statement, the two inputs and outputs, and the signed
balance. The predicate `opens` requires both `transferRules` and `Sequential.defined`.
The latter checks that all five sequential hashes are defined. The remaining
definitions specify the primitives and the fixed Orchard parameters.""",
            "Witness bridge": """**Do the two relations agree for each witness?** The public
prefix holds a 64-bit one followed by the 200 bytes, low bit first. A single
decoder must satisfy both directions.

- **Soundness.** Every satisfying assignment decodes to a transfer that opens
  those exact bytes. The decoder receives only the assignment.
- **Completeness.** Every valid transfer has a satisfying assignment that
  decodes back to that same transfer.""",
            "Recovery circuit": """**Which equations does the bridge cover?** Every
successful read of `circuits/recovery.iwk` returns matrices with a verified decoder.
`loadSession_reads_circuit` proves that the proof system uses those exact matrices.
`solves_iff_satisfies` proves agreement on the meaning of every witness.

""" + statement("circuit"),
            "Orchard parameters": """These tables belong to the specification.
Run `./check parameters` to compare them with the pinned parameter file.
Run `./check review` for the separate check that identifies the circuit artifact.
The Rust implementation has a separate correspondence check.""",
        }
    elif reader == "guarantees":
        if seen != spans("session"):
            raise ValueError("The chapters must cover exactly the checked session")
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
also covers rejection.""",
            "R1CS witnesses": """The checked placement fixes the sender and verifier for this session.
Follow the same binary R1CS from honest witness values to acceptance and from
the verifier’s result and oracle history back to a satisfying assignment.
The extraction cost bound in the first chapter applies to the transfer payload.""",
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

    if reader == "circuit":
        guide = ["| Review | Lean lines |", "|---|---:|"]
    else:
        guide = ["| Chapter | Lines in isolation | New lines |", "|---|---:|---:|"]
    parts = []
    first = {"JoinSplit specification": "Review.Circuit", "Recovery circuit": "Review.Circuit",
             "Knowledge soundness": "Review.Protocol.Extract",
             "Honest acceptance": "Review.Protocol.Complete",
             "Zero knowledge": "Review.Protocol.ZeroKnowledge"}
    for title, added in chapters.items():
        anchor = title.lower().replace(" ", "-")
        if reader == "circuit":
            if title != "Orchard parameters":
                guide.append(f"| [{title}](#{anchor}) | {count(added):,} |")
        else:
            guide.append(f"| [{title}](#{anchor}) | {count(sections[title]):,} | {count(added):,} |")
        parts.extend([f"## {title}", notes[title]])
        grouped = modules(added)
        def order(m):
            if reader == "circuit":
                return (m != first.get(title), m != "Security.Opening", m != "Spec.RecoveryJoinSplit", m)
            return (m != first.get(title), not m.startswith("Review.Protocol."), m)

        for mod in sorted(grouped, key=order):
            parts.append(excerpt(mod, grouped[mod], types[mod], reader)[1])
    if reader != "circuit":
        intro += "\n\nSee the [proof guide](../docs/verification/knowledge.md)."
    (TARGET / f"{reader}.md").write_text("\n\n".join([intro, "\n".join(guide), *parts]) + "\n")


if __name__ == "__main__":
    review_reader("circuit", ["circuit"])
    review_reader("guarantees", RECOVERY)
    review_reader("components", RECOVERY_COMPONENTS)
