"""Build the reader from Lean's declaration ranges, with no source allow-by-default."""

from collections import defaultdict
from graphlib import TopologicalSorter
from pathlib import Path
import json
import os
import re

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "target"
READERS = ROOT / "docs/readers"
DRIFT = ROOT / "verification/.lake/packages/drift"

# Every source module belongs to one chapter. Within a chapter, follow
# the verifier's call order where possible. Arrays are data from Orchard.
CHAPTERS = {
    "Guarantees": "Review.Instance Review.Load Privacy.RSEndToEnd Review.Proof.Verifier Review.Proof.Inner",
    "Knowledge": "Review.Knowledge Ironwood.Composition.Budget Boundary.Ideal Ironwood.Online.Backward",
    "Verifier": """Review.Verifier Boundary.Reference Review.Inner Ironwood.BinaryR1CS.Constraints Boundary.VerifyInner
        Boundary.VerifyOuter Ironwood.Online.Replay""",
    "Requests": """Ironwood.Online.Log Ironwood.Composition.Requests Ironwood.Outer.Oracle
        Ironwood.Outer.Link Ironwood.Outer.Terminal Ironwood.Outer.Routes""",
    "Trials": """Boundary.InnerTrial Ironwood.Inner.Attempts Boundary.MaskedPath
        Ironwood.Composition.Tape Ironwood.Inner.Packet""",
    "Bridge": """Ironwood.Composition.Layout Ironwood.Composition.Bridge
        Ironwood.Inner.Replay Ironwood.Inner.Sumcheck Ironwood.Inner.Switch""",
    "Weights": """Ironwood.Privacy.Inversion.Mask Ironwood.Privacy.Algebra.Coordinates
        Ironwood.Privacy.Algebra.Order Drift.Binary.Address""",
    "Folds": """Ironwood.Outer.Wire Ironwood.Outer.Disclosure Ironwood.Outer.Opening
        Ironwood.Outer.Pin Ironwood.Outer.Reconstruct""",
    "Encoding": "Boundary.Equations Ironwood.Outer.Certified Ironwood.Outer.Batch",
    "Privacy": "Privacy.RSJoint Privacy.Query Privacy.RS Privacy.Price",
    "Messages": "Privacy.RSView Privacy.Sender Privacy.Running Privacy.Points",
    "Release": """Privacy.Positions Privacy.Folds Privacy.Interpolation
        Privacy.Local Privacy.Crossing Privacy.Replay Privacy.Current
        Privacy.Install Privacy.Propagation""",
    "Trees": """Privacy.Forest Privacy.Leaves Privacy.Ideal.Tree Privacy.Ideal.Oracle
        Drift.Data.BitPath Drift.Probability.Draw""",
    "Placement": """Boundary.Placement Proofs.Recovery.Coverage Boundary.Layout
        Boundary.PrivacyPlacement Privacy.Placement Boundary.Witness""",
    "Sender": """Ironwood.Privacy.Simulation.Inner Ironwood.Privacy.Simulation.Bridge
        Ironwood.Privacy.Simulation.Plain Ironwood.Privacy.Algebra.Folded
        Ironwood.Composition.Claim Ironwood.Composition.Form Ironwood.Inner.Completeness
        Ironwood.Inner.Reduction Ironwood.Linear Drift.Sumcheck.BoundIdentity Ironwood.BinaryR1CS.ToPacked
        Ironwood.BinaryR1CS.Protocol""",
    "Circuit": "Boundary.Circuit Proofs.Recovery.Dimensions Circuit.PublicInput Model",
    "Codes": "Ironwood.Outer.Additive Ironwood.Outer.Block Ironwood.Outer.ReedSolomon Drift.Coding.Probes",
    "Schedule": """Ironwood.Outer.Schedule Ironwood.Outer.Stages
        Ironwood.Outer.Profile Ironwood.Inner.Friendly Ironwood.Inner.Concrete Ironwood.Inner.Skip""",
    "Merkle": """Boundary.Authentication Ironwood.Commitment.Opening Drift.Folding.Projection Ironwood.Commitment.Layout
        Ironwood.Commitment.Leaf Ironwood.Commitment.Tree Ironwood.Commitment.TreeLog Ironwood.Commitment.History""",
    "Computation": "Review.Cost",
    "Probability": "Drift.Core.Oracle Drift.FiatShamir.Compression Drift.Core.Reduction Boundary.Program Ironwood.Outer.Family Drift.Oracle.Join",
    "Tables": "Drift.Binary.Tables Drift.Binary.Functional Drift.Binary.Index",
    "Drift": """Drift.LaneSkip.Interpolation Drift.Sumcheck.Round Drift.Frobenius.Switch Drift.Folding.Claims
        Drift.LaneSkip.Protocol Drift.Sumcheck.Protocol Drift.Frobenius.Protocol""",
    "Field": "Ironwood.Inner.Tower",
    "Interface": "Security.Opening Review.Payload Drift.Data.Bits Drift.Data.Bytes Spec.Bytes",
    "Transfer": "Spec.RecoveryJoinSplit Spec.Recovery.Primitives Spec.Recovery.Orchard",
    "Hashes": "Spec.Blake3 Spec.Recovery.Blake2b",
    "Parameters": "",
}


# The consumer constrains only its own verifier's definition dependencies.
# Unrelated protocols and proofs can be added to Drift independently.
REVIEW_INTERFACES = (
    "Review.Contract", "Review.Observation", "Review.Cost", "Review.Knowledge",
    "Review.Payload", "Review.Verifier", "Review.Inner", "Review.System",
)
VERIFIER_INTERFACES = {
    "Drift.Core.Oracle", "Drift.Oracle.Join", "Drift.FiatShamir.Compression",
    "Drift.Data.Bits", "Drift.Data.Bytes",
    "Drift.Binary.Tables", "Drift.Binary.Functional", "Drift.Binary.Index", "Drift.Binary.Address",
    "Drift.LaneSkip.Interpolation", "Drift.Sumcheck.Round", "Drift.Frobenius.Switch",
    "Drift.Folding.Claims", "Drift.Folding.Projection",
}


def chapter(module, name, chapters=CHAPTERS):
    if module == "Spec.Recovery.Orchard" and re.fullmatch(r"s\d+|rounds|matrix", name.split(".")[-1]):
        return "Parameters"
    matches = [key for key, modules in chapters.items() if module in modules.split()]
    if len(matches) != 1:
        raise ValueError(f"Place {module} in exactly one chapter")
    return matches[0]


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


PROVER = ("outer-knowledge", "outer-privacy", "outer-replay", "outer-prover", "outer-complete", "outer-commitments")
OUTER = (*PROVER, "outer-observer")
GUARDED = ("outer-guarded", "outer-knowledge")


def signatures(roots):
    return {d["name"]: d for root in roots
            for d in json.loads((TARGET / f"{root}-types.json").read_text())}.values()


def longest_paths(root, reviewed):
    """Count source declarations along a path, traversing generated helpers for free."""
    edges = json.loads((TARGET / f"{root}-graph.json").read_text())
    names = {d["id"]: d for d in json.loads((TARGET / f"{root}-types.json").read_text())}
    graph = defaultdict(set)
    for name, deps in edges:
        graph[name].update(deps)
    # The Lean walk doesn't expand imported libraries or theorem proofs.
    for name, deps in graph.items():
        deps.intersection_update(graph)
        deps.discard(name)
    order = list(TopologicalSorter(graph).static_order())

    def longest(stop):
        paths = {}
        for name in order:
            if name in stop:
                paths[name] = []
                continue
            tail = max((paths[d] for d in graph[name]), key=lambda p: (len(p), p), default=[])
            paths[name] = [name, *tail] if name in names else tail
        return [names[n] for n in paths[edges[0][0]]]

    return longest(set()), longest(reviewed), set(graph)


def path_links(path):
    steps = []
    for i, d in enumerate(path, 1):
        file = source(d["module"]).relative_to(ROOT)
        steps.append(f"{i}. [`{d['name']}`](../{file}#L{d['line']})")
    return "\n".join(steps)


def review_paths():
    """The line budget alone cannot detect a long chain of short definitions."""
    report = ["# Longest paths from the Recovery statements",
              "Each step follows a dependency in a Lean type or definition. "
              "Constructors count with their type. The walk follows generated helpers "
              "without counting them as reading steps. Ties show one longest path."]
    report.append("The first number counts the full path. The second stops at any definition "
                  "already covered by a preceding section. The concrete sender is a separate audit.")
    reviewed = set()
    for root, name, limit, extra in [("opening", "Security.Opens", 14, 14),
                                     ("cost", "Cost", 9, 9),
                                     ("equations", "Key.Satisfies", 4, 4),
                                     ("games", "System.Secure", 16, 10),
                                     ("recovery-system", "loadSystem", 19, 15),
                                     ("system-verifier", "loadVerifier", 23, 10),
                                     ("recovery-session", "loadSession", 29, 29)]:
        if root == "recovery-session":
            reviewed.clear()
        full, path, covered = longest_paths(root, reviewed)
        depth = len(full)
        if not path or depth > limit or len(path) > extra:
            raise ValueError(f"Review depth for {name} is {depth}, with {len(path)} new steps")
        reviewed.update(covered)
        report.append(f"## `{name}` · {depth} definitions · {len(path)} new")
        report.append(path_links(path))
        if path != full:
            report.append("<details><summary>Full path</summary>\n\n" + path_links(full) + "\n\n</details>")
    (TARGET / "system-paths.md").write_text("\n\n".join(report) + "\n")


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
            if module.startswith("Spec.") and reader == "system":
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


def system_chapters():
    """Partition the elaborated type of loadVerifier, down to source lines."""
    spec, cost, equations = spans("opening"), spans("cost"), spans("equations")
    games, checked, verifier = spans("games"), spans("recovery-system"), spans("system-verifier")
    support = {m for m, _ in verifier if m.startswith("Review.")} - set(REVIEW_INTERFACES)
    if support:
        raise ValueError(f"Verifier reached supporting review modules: {sorted(support)}")
    reached = {m for m, _ in verifier if from_drift(m)}
    unexpected = reached - VERIFIER_INTERFACES
    if unexpected:
        raise ValueError(f"Unexpected Drift dependencies in verifier: {sorted(unexpected)}")
    if not (spec | cost | equations) < games < checked <= verifier:
        raise ValueError("Missing Recovery statement dependencies")
    arrays = {(mod, i) for mod, name, lines in declarations(TARGET / "opening-deps.txt")
              if chapter(mod, name) == "Parameters" for i in lines}
    chapters = {
        "Games": games - spec - cost - equations,
        "Equations": equations,
        "Cost": cost - spec,
        "Specification": spec - arrays - equations,
        "Recovery": checked - games,
        "Verifier": verifier - checked,
        "Parameters": arrays,
    }
    if set.union(*chapters.values()) != verifier or sum(map(len, chapters.values())) != len(verifier):
        raise ValueError("Missing or duplicate source lines in the Recovery reader")
    return chapters


def sections(reader, roots):
    types = context(reader, roots)
    order_by_chapter = CHAPTERS
    if reader in {"outer", "guarded", "recovery"}:
        order_by_chapter = dict(CHAPTERS, Knowledge="Review.Outer.Knowledge " + CHAPTERS["Knowledge"],
                                Freshness="Review.Outer.Observer Review.Outer.Fresh",
                                Simulation="Review.Commitment.RawPrivacy Review.Commitment.Masking Review.Commitment.Forest Review.Commitment.ForestBudget",
                                Prover="""Review.Outer.Prove Review.Outer.First Review.Outer.Trial Review.Outer.Commit
                                    Review.Outer.Link Review.Outer.Terminal Review.Outer.Folds Review.Outer.Search""")
        # Only the concrete senders need the honest cubic and packet.
        order_by_chapter["Sender"] += " Drift.Binary.Prover Drift.Folding.Stage"
    if reader == "recovery":
        order_by_chapter = {
            "Guarantees": order_by_chapter.pop("Guarantees"),
            "Knowledge": order_by_chapter.pop("Knowledge"),
            "Contract": """Review.Rank.Session Review.Rank.Guard Review.Sender.RecoveryComplete Review.Simulation.RecoveryPrivacy
                Review.Simulation.RecoveryObserver Review.Simulation.RecoveryHybrid Review.Observation Review.Sender.Attempt""",
            "Searches": """Review.Simulation.PrefixObserver Review.Sender.InnerPublic Review.Sender.BridgeLaw Review.Challenges.Logged
                Review.Simulation.PathDraw Review.Simulation.PathMean Review.Simulation.PrefixTape Review.Sender.BridgeTape Review.Challenges.SearchDraw""",
            "Disclosure": """Review.Simulation.PrefixField Review.Simulation.PrefixScore Review.Challenges.RandomObserver Review.Challenges.FieldGame
                Review.Challenges.PublicWork Review.Challenges.FieldTrace Review.Challenges.CacheDraw Review.Challenges.FirstDraw""",
            "Simulation": order_by_chapter.pop("Simulation"),
            "Planning": """Review.Challenges.AllDraws Review.Challenges.JointPrivacy Review.Challenges.RecoveryDraw Review.Challenges.ChallengePlan
                Review.Challenges.FieldPlan Review.Challenges.Fields Review.Challenges.Carry Review.Challenges.FoldDraw Review.Challenges.LinkDraw
                Review.Challenges.FieldLinks Review.Challenges.Transcript Privacy.Endpoints Privacy.Wire Ironwood.Online.Accounts Ironwood.Online.Setup""",
            "Inner": "Review.Sender.InnerProgram Review.Sender.InnerSearch Review.Sender.Batching Boundary.InnerRounds",
            "Prover": order_by_chapter.pop("Prover"),
            **order_by_chapter,
        }
    if reader == "guarded":
        observer = order_by_chapter.pop("Freshness")
        order_by_chapter = {
            "Contract": "Review.Rank.GuardedJoint Review.Challenges.JointPrivacy Review.Challenges.JointComplete",
            "Attempt": """Review.Rank.Centered Review.Rank.Guard Review.Challenges.AttemptPrivacy Review.Challenges.RecoveryDraw
                Review.Challenges.CacheDraw""" + " " + observer,
            "Prover": order_by_chapter.pop("Prover"),
            **order_by_chapter,
        }
    if reader == "system":
        groups = {title: modules(lines) for title, lines in system_chapters().items()
                  if title != "Verifier"}
        first = list(REVIEW_INTERFACES)
        order = dict.fromkeys(first + " ".join(CHAPTERS.values()).split())
        order_by_chapter = dict.fromkeys(groups, " ".join(order))
    else:
        groups = {key: defaultdict(set) for key in order_by_chapter}
        for root in roots:
            for mod, name, numbers in declarations(TARGET / f"{root}-deps.txt"):
                groups[chapter(mod, name, order_by_chapter)][mod].update(numbers)
    result, sizes = {}, {}
    for key, by_module in groups.items():
        order = order_by_chapter[key].split()
        if reader != "knowledge":
            if not by_module:
                continue
            order = [mod for mod in order if mod in by_module]
        if key == "Parameters":
            order = list(by_module)
        if not by_module or set(order) != set(by_module):
            raise ValueError(f"Stale chapter {key}, check {set(order) ^ set(by_module)}")
        size, pieces = 0, []
        for mod in order:
            n, block = excerpt(mod, by_module[mod], types[mod], reader)
            size += n
            pieces.append(block)
        sizes[key] = size
        result[key] = "\n\n".join(pieces)
    return result, sizes


def appendix(root, title, limit, shared, previous, first=()):
    """Print exactly the definitions a reader has not already seen."""
    types = context(root, [root])
    added = spans(root) - shared
    size = count(added)
    statement = (TARGET / f"{root}-statement.txt").read_text()
    note = (f"Read after {', '.join(previous)}. This appendix adds {size:,} "
            "definition lines reachable from the following statement.")
    blocks = [f"# {title}", note, f"```lean\n{statement}```"]
    grouped = modules(added)
    for mod in [*first, *sorted(grouped.keys() - set(first))]:
        blocks.append(excerpt(mod, grouped[mod], types[mod], root)[1])
    (TARGET / f"{root}.md").write_text("\n\n".join(blocks) + "\n")
    if size > limit:
        raise ValueError(f"Appendix budget exceeded. See target/{root}.md.")
    return size


def appendices(shared):
    """Follow the intermediate theorems in order, displaying each definition once."""
    previous = ["[outer reader](outer.md)"]
    rows = []
    for root, title, limit in [
        ("outer-agreement", "Reconstructing a successful attempt", 169),
        ("outer-law", "Replaying the attempt from one field tape", 88),
        ("outer-draw", "Using the compiled Recovery equation", 228),
        ("outer-attempt", "Simulating one outer attempt", 20),
    ]:
        size = appendix(root, title, limit, shared, previous)
        shared = shared | spans(root)
        previous.append(f"[{title}]({root}.md)")
        rows.append(f"| Additional lines for {previous[-1]} | {size:,} |\n")
    return "".join(rows)


def reader_links(text):
    # Source links start in docs/readers, while generated guides share target/.
    def rebase(match):
        return "](" + os.path.relpath(READERS / match[1], TARGET) + ")"

    text = re.sub(r"\]\((\.\./[^)]+)\)", rebase, text)
    for title in ("Knowledge", "Outer", "Guarded", "Recovery", "System"):
        text = text.replace(f"]({title}.md)", f"]({title.lower()}.md)")
    return (text.replace("`target/system-verifier.md`", "[`system-verifier.md`](system-verifier.md)")
            .replace("`target/system-paths.md`", "[`system-paths.md`](system-paths.md)"))


def write_reader(reader, roots, summary):
    """Expand the theorem statements and count their union once."""
    blocks, sizes = sections(reader, roots)
    total = sum(sizes.values())
    if total != count(set().union(*(spans(root) for root in roots))):
        raise ValueError(f"{reader} reader does not match the theorem statements")
    size = total - sizes.get("Parameters", 0)
    intro = (READERS / f"{reader.title()}.md").read_text()
    for root in roots:
        statement = (TARGET / f"{root}-statement.txt").read_text()
        marker = f"<!-- {root} -->"
        if intro.count(marker) != 1:
            raise ValueError(f"Missing or duplicate {marker}")
        intro = intro.replace(marker, f"```lean\n{statement}```")
    contents = " · ".join(f"[{k}](#{k.lower()}) ({v})" for k, v in sizes.items())
    if "Parameters" in sizes:
        summary = f"**{size:,} definition lines** plus the Orchard arrays.\n"
    if reader == "system":
        if sizes["Equations"] > 17 or sizes["Games"] + sizes["Equations"] > 210 or size - sizes["Recovery"] > 619:
            raise ValueError("Security game review budget exceeded. See target/system.md.")
        drift = drift_lines(spans("recovery-system"))
        summary += (f"\nThe total includes **{drift} lines from Drift**. "
                    "Shared definitions appear once, in the first chapter that needs them.\n")
    intro = intro.replace("<!-- Contents -->", summary + "\n" + contents)
    intro = reader_links(intro)
    chapters = "".join(f"\n## {k}\n\n{block}\n" for k, block in blocks.items())
    (TARGET / f"{reader}.md").write_text(intro + chapters)
    return size


RSM4 = {
    "rsm4-knowledge": "Outer word extraction",
    "rsm4-complete": "Honest acceptance in the typed oracle",
    "rsm4-publish": "Publication in the typed oracle",
    "rsm4-privacy": "Simulation for one independent attempt",
    "rsm4-shared": "Released transcript on a shared compression table",
    "rsm4-refusal": "Public scalar refusal",
    "rsm4-field": "Refusal or singular reconstruction",
    "rsm4-recovery": "Recovery opening extraction",
    "rsm4-session": "Full Recovery guarantees",
    "rsm4-observer": "Adaptive observation of the Recovery sender",
}


def rsm4_chapters():
    """Assign each source line to the first statement that needs it."""
    result = {}
    seen = set()
    for root, title in RSM4.items():
        reached = spans(root)
        result[title] = reached - seen
        seen.update(reached)
    return result


def rsm4_reader():
    """Group outer and full Recovery experiments by the definitions they reach."""
    chapters = rsm4_chapters()
    types = context("rsm4", RSM4)
    parts = []
    guide = ["| Statement | All lines | New lines |", "|---|---:|---:|"]
    for root, title in RSM4.items():
        statement = (TARGET / f"{root}-statement.txt").read_text()
        reached = spans(root)
        added = chapters[title]
        anchor = title.lower().replace(" ", "-")
        guide.append(f"| [{title}](#{anchor}) | {count(reached):,} | {count(added):,} |")
        parts.extend([f"## {title}", f"```lean\n{statement}```"])
        grouped = modules(added)
        for mod in sorted(grouped, key=lambda m: (not m.startswith("Review.RSM4."), m)):
            parts.append(excerpt(mod, grouped[mod], types[mod], "rsm4")[1])
    recovery = {"rsm4-recovery", "rsm4-session", "rsm4-observer"}
    outer = set().union(*(chapters[RSM4[root]] for root in RSM4.keys() - recovery))
    seen = set().union(*chapters.values())
    intro = f"""# RSM4 verification

The outer statements reach **{count(outer):,} definition lines**, including
{drift_lines(outer):,} from Drift. Stop before Recovery opening extraction for an
outer-only review. The Recovery sections add {count(seen - outer):,} lines for a total
of {count(seen):,}, including {drift_lines(seen):,} from Drift.

Each section shows only the definitions it adds. Lean follows
the statements and their definitions recursively. Proof terms are outside
this count. See the [proof guide](../docs/verification/rank-free.md).

Recovery extraction uses the first 128 state bits of the first commitment
for the basis, as does the honest sender. The separate outer theorem
allows any public rule for choosing the basis from the first stamp.
The outer acceptance and publication results use a supplied linear claim.
Full Recovery runs the inner and bridge programs on the same log.
Both include nonce searches. The privacy comparisons use independent
field draws. One uses ideal indexed leaves. The other shares a compression
table with a typed observer and scores released transcripts only. The two field
bounds include the mask multiplier.

The full Recovery loader gives extraction, honest acceptance and
statistical zero knowledge in the typed random oracle model. For one
attempt, including refusal, the advantage is at most 977 / 2¹²⁸ for
up to 2⁶³ adaptive observer queries. The simulator preserves earlier
replies and receives no witness. The theorem gives no simulator runtime bound.

The last section isolates one intermediate step. It replaces structured
sender draws by independent replies while retaining the witness on both
sides. The full theorem also simulates the masked word and all three
commitments."""
    (TARGET / "rsm4.md").write_text("\n\n".join([intro, "\n".join(guide), *parts]) + "\n")


def render():
    rsm4_reader()
    blocks, sizes = sections("knowledge", ["security"])
    guide = reader_links((READERS / "Knowledge.md").read_text())
    knowledge = spans("review")
    extraction = spans("outer-knowledge")
    privacy = spans("outer-privacy")
    outer = count(extraction | privacy)
    full = sum(sizes.values()) - sizes["Parameters"]
    core = count({(m, i) for m, i in knowledge if m.split(".")[0] != "Spec" and
                  chapter(m, "") in {"Knowledge", "Verifier", "Requests", "Trials",
                                     "Bridge", "Weights", "Folds", "Encoding"}})
    review = count({(m, i) for m, i in knowledge if chapter(m, "") not in {"Transfer", "Hashes"}})
    with_replay = count(extraction | privacy | spans("outer-replay"))
    prover = set().union(*(spans(root) for root in PROVER))
    with_prover = count(prover)
    shared = prover | spans("outer-observer")
    with_observer = count(shared)
    counts = f"""| Reading scope | Definition lines |
| --- | ---: |
| Outer extraction | {count(extraction):,} |
| Outer privacy | {count(privacy):,} |
| Both outer results, counting shared lines once | {outer:,} |
"""
    extra = f"| Including replay of the standalone outer prover | {with_replay:,} |\n"
    extra += f"| Including challenge replacement and completeness | {with_prover:,} |\n"
    extra += f"| Including the adaptive observer comparison | {with_observer:,} |\n"
    extra += appendices(shared)
    write_reader("outer", OUTER, counts + extra)
    guarded = write_reader("guarded", GUARDED, "")
    added = count(spans("outer-guarded") - spans("security"))
    if guarded > 2414 or added > 263:
        raise ValueError("Guarded review budget exceeded. See target/guarded.md.")
    review_paths()
    system = write_reader("system", ["recovery-system"], "")
    contract = spans("recovery-system")
    if system > 878 or not contract <= spans("system-verifier"):
        raise ValueError("Recovery contract grew or lost its verifier link. See target/system.md.")
    # The verifier still needs interpolation nodes absent from the games.
    # Cap the full closure, including all shared definitions exactly once.
    verifier = appendix("system-verifier", "High-level verifier for the returned system", 1264 - system,
                        contract, ["[Security statement](system.md)"],
                        first=("Review.Verifier", "Review.Inner", "Boundary.VerifyInner", "Boundary.VerifyOuter"))
    session = write_reader("recovery", ["recovery-session"], "")
    shared_session = spans("recovery-session")
    if session > 2901:
        raise ValueError("Guarded Recovery review budget exceeded. See target/recovery.md.")
    extra_attempt = appendix("recovery-attempt", "Unguarded sender and fixed-entry simulation", 51,
                             shared_session, ["[Recovery reader](recovery.md)"])
    attempt = count(spans("recovery-attempt")) - sizes["Parameters"]
    simulation = count(spans("recovery-attempt") - spans("recovery-complete"))
    complete = count(spans("recovery-complete")) - sizes["Parameters"]
    if attempt != complete + simulation or simulation > 640:
        raise ValueError("Recovery simulation review budget exceeded. See target/recovery.md.")
    increment = count(spans("recovery-complete") - spans("security") - spans("outer-guarded"))
    if complete > 2237 or increment > 154:
        raise ValueError("Recovery acceptance review budget exceeded. See target/recovery.md.")
    adaptive = appendix("recovery-observer", "Adaptive Recovery challenge replacement", 13,
                        shared_session, ["[Recovery reader](recovery.md)"])
    joint = appendix("outer-joint", "Additional guarantees for the original sender", 259,
                     spans("security") | spans("outer-guarded"),
                     ["[Recovery reader](knowledge.md)", "[guarded sender](guarded.md)"],
                     first=("Review.Challenges.JointComplete", "Review.Challenges.JointPrivacy", "Review.Challenges.AttemptPrivacy",
                            "Review.Challenges.Simulation", "Review.Challenges.RandomObserver"))
    recovery = f"""| Recovery knowledge through Encoding | {core:,} |
| Recovery knowledge outside the application specification | {review:,} |
| **Both Recovery guarantees including the specification** | **{full:,}** |
| [Guarded simulation and both extraction claims](guarded.md), including the specification | {guarded:,} |
| Additional definitions for `loadGuarded` beyond the Recovery reader | {added:,} |
| **[Extraction, equations, acceptance and simulation in `loadSystem`](system.md)** | **{system:,}** |
| Additional lines for [equality with the high-level verifier](system-verifier.md) | {verifier:,} |
| [Concrete sender, verifier and simulation in `loadSession`](recovery.md) | {session:,} |
| Net reduction from `loadSession` to `loadSystem` | {session - system:,} |
| Additional lines for [the unguarded sender and fixed-entry simulation](recovery-attempt.md) | {extra_attempt:,} |
| Additional lines for [adaptive challenge replacement](recovery-observer.md) beyond `loadSession` | {adaptive:,} |
| Unguarded extraction and acceptance in `loadRecovery`, including the specification | {complete:,} |
| Additional lines for `loadRecovery` beyond the ideal privacy and guarded outer readers | {increment:,} |
| Additional lines for the two simulation claims in `loadAttempt` beyond `loadRecovery` | {simulation:,} |
| Additional lines for [the original typed sender](outer-joint.md) after both readers | {joint:,} |
| Orchard arrays checked separately | {sizes['Parameters']:,} |

"""
    print(counts + extra + recovery)
    counts += recovery
    for key, size in sizes.items():
        if key == "Parameters":
            continue
        marker = f"<!-- {key} -->"
        if guide.count(marker) != 1:
            raise ValueError(f"Missing or duplicate {marker}")
        guide = guide.replace(marker, blocks[key])
        counts += f"[{key}](#{key.lower()}) ({size}) · "
    if guide.count("<!-- Contents -->") != 1:
        raise ValueError("Missing or duplicate contents table")
    guide = guide.replace("<!-- Contents -->", counts.removesuffix(" · "))
    (TARGET / "knowledge.md").write_text(guide)
    if with_observer > 1367:
        raise ValueError("Outer observer review budget exceeded. See target/outer.md.")
    if with_prover > 1359 or with_replay > 1344:
        raise ValueError("Standalone outer prover review budget exceeded. See target/outer.md.")
    if core >= 500 or review >= 900 or outer > 1153 or full > 2549:
        raise ValueError("Review budget exceeded. See target/knowledge.md for the breakdown.")


if __name__ == "__main__":
    render()
