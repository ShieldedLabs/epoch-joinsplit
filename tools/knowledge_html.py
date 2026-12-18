"""Optional offline reader. Requires markdown-it-py and Pygments."""

from html import escape, unescape
import re

from markdown_it import MarkdownIt
from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers import Lean4Lexer

from knowledge import (
    GUARDED, OUTER, RSM4, RSM4_COMPONENTS, TARGET, drift_lines, from_drift, rsm4_chapters,
    rsm4_sections, signatures, system_chapters,
)

# Each stop must identify exactly one declaration in the audited excerpts.
ROUTES = {
    "Claim": ["Secure", "Knowledge", "FailureBound", "Cost", "unpack", "Opens"],
    "Oracle": ["family", "Question.shape", "Masked", "verifierKey", "draw", "Algo.prob",
               "Algo.expect", "maxCalls"],
    "Verifier": ["verify", "check", "inner", "bridge", "equation", "affine", "verifyStages"],
    "Inner": ["startSum", "LaneSkip.proposed", "rounds", "Sumcheck.advance", "BinaryR1CS.rhs", "transpose",
              "Review.start", "switches", "Frobenius.advance"],
    "Outer": ["folds", "foldVerifier", "Folding.advance", "Boundary.link", "Boundary.encode", "carry", "close", "solve"],
    "Openings": ["authenticate", "root", "leaf"],
}


def anchor(name):
    return "step-" + name.replace(".", "-")


CSS = """
*{box-sizing:border-box}
body{margin:0;background:#faf9f6;color:#1c3139;font:17px/1.6 system-ui,sans-serif}
main{margin:auto;display:grid;grid-template-columns:218px minmax(0,1fr);max-width:1320px}
article{padding:36px 4vw 20vh;min-width:0;background:#fff}
p{max-width:76ch}
dl{display:grid;grid-template-columns:auto 1fr;gap:.6em 1em;background:#f1f6f4;padding:1rem;font-size:.93rem}
dt{font-weight:600}
dd{margin:0;min-width:0;overflow-wrap:anywhere}
dd a{display:inline-block}
code a{color:inherit;text-decoration:underline dotted #008771}
code a:hover{color:#006959;background:#d7ede6}
code span[id]{scroll-margin-top:4em}
code span:target{background:#fff1bf;box-shadow:-4px 0 #d69e15}
a{color:#006959;text-underline-offset:3px}
h1,h2{font:500 2.45rem/1.1 Georgia,serif;letter-spacing:-.03em}
h2{padding-top:42px;margin-top:48px;border-top:2px solid #b6c8c1;scroll-margin-top:0}
h3,summary,small{font:650 .85rem/1.6 system-ui,sans-serif}
section{margin:18px 0;background:#f6f8f9;border-radius:7px;overflow:hidden}
h3{margin:0;padding:8px 12px;background:#e9f2ed;overflow-wrap:anywhere}
summary{padding:6px 12px;cursor:pointer;color:#17695f}
details{border-top:1px solid #deebe6}
@media(min-width:720px){section{display:grid;grid-template-columns:1fr auto}
section>pre{grid-column:1/-1;grid-row:2;min-width:0}
details:not([open]){grid-column:2;grid-row:1;background:#e9f2ed;border:0}
details[open],section:has(details[open]) h3{grid-column:1/-1}}
details pre{overflow-wrap:anywhere;white-space:pre-wrap;background:#fff}
code,pre{font:14px/1.65 ui-monospace,Menlo,monospace;tab-size:2}
pre{background:#f6f8f9;overflow:auto;margin:0;padding:15px}
.k,.kd,.kn,.kt,.kr,.o,.ow{color:#8a3378}
.nf,.nc,.nn,.nb{color:#074f94}
.m,.mi,.mh,.mf,.s,.s2{color:#964700}
.c,.c1,.cm{color:#526969;font-style:italic}
.err{color:inherit}
nav label{display:flex;align-items:center;gap:8px;padding:6px 8px;cursor:pointer;color:#006959}
nav input{margin:0;accent-color:#006959}
.note{white-space:pre-wrap}
main:has(#comments:not(:checked)) .note{display:none}
table{width:100%;border-collapse:collapse;font-size:.94rem}
td,th{text-align:left;padding:.6em .4em;border-bottom:1px solid #c6dbd4;font-variant-numeric:tabular-nums}
th{color:#006959;background:#f1f6f4}
nav{position:sticky;top:0;height:100vh;padding:24px 16px;overflow:auto;font-size:.92rem}
nav a{display:flex;gap:8px;break-inside:avoid;justify-content:space-between;padding:3px 8px;text-decoration:none;border-radius:5px}
nav a:hover,nav a[aria-current]{color:#fff;background:#006959}
nav span{font-variant-numeric:tabular-nums;opacity:.76}
nav small{display:block;margin:18px 8px 6px;text-transform:uppercase;letter-spacing:.08em;color:#51645d;font-size:.7rem}
@media(max-width:850px){main{display:block}nav{height:auto;position:static;columns:2}nav small{break-after:avoid}article{padding-top:8px}h1{font-size:2rem}}
@media print{main{display:block}nav{display:none}pre{white-space:pre-wrap}h2,h3{break-after:avoid}}
"""

SCRIPT = """
const menu = document.querySelectorAll('nav a');
function mark() {
  let active = menu[0];
  for (const a of menu) if (document.querySelector(a.hash).getBoundingClientRect().top <= 70) active = a;
  for (const a of menu) a.toggleAttribute('aria-current', a === active);
}
addEventListener('scroll', mark, {passive:true});
mark();
"""


OUTER_ROUTES = {
    "Prover": ["OuterProof.prove", "OuterProof.send", "OuterProof.first", "localFirst", "afterFirst", "Sender.next", "Sender.terminal"],
    "Freshness": ["realView", "releasedView", "full", "Sender.rounds", "Search.find", "branch", "independent"],
    "Extraction": ["FailureBound", "exitInputs", "Cost", "valid", "ceiling"],
    "Verifier": ["verifier", "verifyStages", "folds", "foldVerifier", "link", "carry", "close"],
    "Oracle": ["family", "Algo.expect", "maxCalls", "one", "authenticate"],
    "Simulation": ["Forest.advantage", "release", "Sender.Pass", "plan", "masked", "fromPublic", "Forest.simulate", "simLeaf", "dummy"],
}


GUARDED_ROUTES = {
    "Contract": ["Guard.Joint", "Secure", "FailureBound", "exitInputs", "OuterProof.valid"],
    "Simulation": ["realJoint", "simulateJoint", "dummy", "session", "realView"],
    "Release": ["guarded", "Guard.release", "Allowed", "Shows", "Eligible", "PositionTest", "Low", "openings", "Sender.suffix", "Sender.embed"],
    "Prover": OUTER_ROUTES["Prover"],
    "Verifier": ["verify", "OuterProof.verifier", "verifyStages", "foldVerifier", "carry", "close"],
    "Oracle": ["family", "Algo.expect", "maxCalls", "one", "authenticate"],
}


RSM4_ROUTES = {
    "Knowledge soundness": ["Recovery.Knowledge", "FailureBound", "Cost", "unpack", "Opens"],
    "Honest acceptance": ["Recovery.Complete", "Recovery.sender", "Recovery.verify"],
    "Zero knowledge": ["Recovery.ZeroKnowledge", "Recovery.realView", "Rank.Sampler",
                       "Rank.Preserves", "Sampler.run", "Prefix.yes"],
    "Oracle": ["Algo.expect", "Log.lookup", "maxCalls"],
    "Basis": ["primaryTaps", "secondaryTaps", "sourceIndex", "Shear.shear", "Shear.correction"],
    "Sender": ["Recovery.sender", "Recovery.prove", "Recovery.attempt", "Attempt.send", "Recovery.finish"],
    "Verifier": ["Recovery.verify", "Review.check", "verifyStages"],
}

RSM4_COMPONENT_ROUTES = {
    "Observation": ["Recovery.releasedView"],
    "Outer simulation": ["Transcript.real", "Transcript.simulate", "Transcript.watch"],
}

SYSTEM_ROUTES = {
    "Contract": ["Review.System", "System.Secure", "System.failure", "System.real"],
    "Extraction": ["Knowledge", "FailureBound", "Cost", "unpack", "Opens"],
    "Specification": ["Statement.encode", "RecoveryJoinSplit.opens", "transferRules",
                      "Transfer.balanced", "openInput", "membershipRoot", "Sequential.defined"],
    "Equations": ["Review.Key", "Key.Satisfies", "publicBits", "BinaryR1CS.parity", "kept"],
    "Simulation": ["Rank.Sampler", "Rank.Preserves", "Sampler.run", "Prefix.yes"],
    "Oracle": ["family", "Question.shape", "Masked", "Algo.expect", "Log.lookup", "maxCalls"],
    "Verifier": ROUTES["Verifier"],
    "Inner": ROUTES["Inner"],
    "Outer": ROUTES["Outer"],
    "Openings": ROUTES["Openings"],
}


RECOVERY_ROUTES = {
    "Extraction": ROUTES["Claim"],
    "Acceptance": ["Rank.Guarantees", "Rank.failure", "Review.prove", "Attempt.prove", "Attempt.send", "Attempt.finish"],
    "Inner": ["InnerSender.send", "seek", "InnerSender.rounds", "InnerSender.switches"],
    "Bridge": ["Batching.send", "Batching.work", "Search.find"],
    "Observation": ["RecoveryObserver.view", "Algo.expect", "maxCalls", "Rank.guarded", "Rank.release"],
    "Release": ["Guard.Allowed", "Shows", "Eligible", "PositionTest", "Low", "openings"],
    "Refusal": ["Rank.simulate", "Rank.mass", "Rank.published", "Rank.only", "Prefix.yes"],
    "Simulation": ["Prefix.sample", "InnerSender.simulate", "Prefix.pathSim", "Prefix.simulated",
                   "Prefix.watchPath", "Fields.watch", "Fields.publicWork", "Fields.resumeLog"],
    "Verifier": ["verify", "Review.check", "inner", "bridge", "equation", "affine", "verifyStages"],
    "Outer": ROUTES["Outer"],
}


GUIDE = {
    "Games": "Start at `System.Secure`. For each probability, check who chooses the inputs, "
             "what the observer sees and when the shared oracle log changes.",
    "Equations": "Check that the bit equations bind the same 200 public bytes as the opening relation. "
                 "The shared types `Public` and `Bytes` appear here.",
    "Cost": "Check which operations the extractor may use, which are free and how log access is priced.",
    "Specification": "Read `Statement.encode` for the byte order and `opens` for the full relation. "
                     "Check the signed balance, both inputs and both outputs. Zero value bypasses only "
                     "membership. Each output uses the corresponding input nullifier as rho. "
                     "`Sequential.defined` requires all five Sinsemilla computations to be defined. "
                     "Anchor recognition and duplicate nullifier rejection are separate consensus checks.",
    "Recovery": "Check the released proof type, the keys that select fresh or repeated answers "
                "and the projection of the shared log onto the compression history.",
    "Verifier": "The equality at the top fixes this algorithm on the returned key. Start with "
                "`verify` and `check`. Follow the inner claim through the bridge, the three "
                "folding stages and the final authentication checks.",
    "Parameters": "These literal tables are part of the specification. Their definitions are counted "
                  "separately. The parameter check compares the resulting 1,030 points and 201 field "
                  "elements to the generated fixture. Agreement with that fixture alone cannot "
                  "establish its provenance.",
}


def render(reader, roots, paths):
    md = MarkdownIt("commonmark").enable("table")
    source = (TARGET / f"{reader}.md").read_text()
    links = dict(re.findall(r"\[(\w+)\]\(#\w+\) \((\d+)\)", source))
    # The verifier appendix contains exactly the extra definitions. Its
    # signature file covers the union, including shared types and calls.
    portable = reader in {"system", "rsm4", "rsm4-components"}
    if reader in {"rsm4", "rsm4-components"}:
        ranges = rsm4_chapters(rsm4_sections(reader))
        links = dict(re.findall(r"^\| \[(.+?)\]\(#[^)]+\) \| [\d,]+ \| ([\d,]+) \|$", source, re.M))
        source = source.replace("\n\nSee the [proof guide](../docs/verification/rank-free.md).", "")
    elif reader == "system":
        ranges = system_chapters()
        appendix = (TARGET / "system-verifier.md").read_text().split("```lean\n", 1)[1]
        statement, extra = appendix.split("```\n", 1)
        source = source.replace((TARGET / "recovery-system-statement.txt").read_text(), statement)
        links["Verifier"] = str(sum(map(int, re.findall(r"^\[.+? · (\d+)$", extra, re.M))))
        total = sum(int(n) for title, n in links.items() if title != "Parameters")
        drift = drift_lines(ranges["Verifier"])
        guide = (f"The verifier adds **{links['Verifier']} lines**, including {drift} from Drift. "
                 f"Read through **Verifier** for all {total:,} definition lines. "
                 "The final **Parameters** chapter contains the literal Orchard tables. "
                 "Each section includes its own Lean signatures. All links stay on this page.")
        source = source.replace("**What to check**", guide + "\n\n**What to check**")
        source = source.replace("## Parameters", "## Verifier\n" + extra + "\n## Parameters")
    else:
        inferred = (TARGET / f"{reader}-types.md").read_text()
        types = dict(re.findall(r"^## (.+?)\n\n````lean\n([\s\S]+?)\n````", inferred, re.M))
    source = re.sub(r"^\[\w+\]\(#\w+\) \(\d+\).*?$", "", source, flags=re.M)
    intro, *chapters = re.split(r"^## (.+)$", source, flags=re.M)
    body = [md.render(intro)]
    menu = ['<a href="#start">Overview</a>']
    body.append('<dl id="route">')
    stops = set()
    for label, names in paths.items():
        stops.update(names)
        trail = " → ".join(f'<a href="#{anchor(name)}">{escape(name)}</a>' for name in names)
        body.append(f"<dt>{escape(label)}</dt><dd>{trail}</dd>")
    body.append("</dl>")
    menu.append('<a href="#route">Follow the calls</a>')
    menu.append('<label><input type="checkbox" id="comments" checked>Show comments</label>')
    labels = {"Guarantees": "Claim and protocol", "Privacy": "Simulation", "Schedule": "Parameters and checks",
              "Computation": "Shared definitions", "Interface": "Witness interface",
              "Transfer": "Application specification", "Orchard parameters": "Appendix"}
    # Tie the reading links to the elaborated declarations. Only link a
    # call when the enclosing Lean definition actually depends on it.
    declarations = signatures(roots)
    routes = {}
    for name in stops:
        matches = [d for d in declarations if (d["name"] == name or d["name"].endswith("." + name))
                   and (not d["module"].startswith("Spec.") or name in paths.get("Specification", []))]
        if len(matches) != 1:
            raise ValueError(f"Expected one Lean declaration for {name}")
        routes[name] = matches[0]
    found = set()
    shown = set()
    lexer = Lean4Lexer()
    formatter = HtmlFormatter(nowrap=True)

    def code(text, module=None):
        markup = highlight(text, lexer, formatter)
        if module:
            lines = markup.splitlines(keepends=True)
            if len(lines) != len(text.splitlines()):
                raise ValueError("Highlighting changed line counts")
            calls = {}
            for i, line in enumerate(text.splitlines()):
                if line.startswith(" ") and line.lstrip().startswith("--"):
                    # Hide the newline too, so the compact view has no gaps.
                    lines[i] = f'<span class="note">{lines[i]}</span>'
                    continue
                decl = re.match(r"(?:noncomputable )?(?:abbrev|def|inductive|structure) ([\w.]+)", line)
                if line and not line.startswith((" ", "|")):
                    calls = {}
                if decl:
                    name = decl[1]
                    matches = [route for route, target in routes.items()
                               if target["module"] == module and
                               (route == name or route.endswith("." + name))]
                    if not matches:
                        continue
                    name, = matches
                    if name in found:
                        raise ValueError(f"Ambiguous reading link to {name}")
                    found.add(name)
                    lines[i] = f'<span id="{anchor(name)}">{lines[i]}</span>'
                    calls = {callee: target for callee, target in routes.items()
                             if target["name"] in routes[name]["uses"] and callee != name}
                for callee, target in calls.items():
                    # Do not turn field projections like p.inner into calls to inner.
                    token = callee.split(".")[-1]
                    qualified = "." in callee and callee in line
                    spelling = callee if qualified else token
                    if not re.search(r"(?<![\w.])" + re.escape(spelling) + r"\b", line):
                        continue
                    link = f'<a href="#{anchor(callee)}" title="{target["name"]}">{token}</a>'
                    # The lexer emits dots as separate spans. Match the first bare identifier.
                    prefix = "" if qualified else r'(?<!\.</span>)'
                    pattern = prefix + r'(<span class="n">)' + re.escape(token) + r'</span>'
                    lines[i] = re.sub(pattern, rf'\g<1>{link}</span>', lines[i], count=1)
            markup = "".join(lines)
        if unescape(re.sub("<[^>]+>", "", markup)).strip() != text.strip():
            raise ValueError("Syntax highlighting changed the Lean text")
        return "<pre><code>" + markup + "</code></pre>"

    for title, content in zip(chapters[::2], chapters[1::2]):
        key = title.lower().replace(" ", "-")
        if title in labels:
            menu.append(f"<small>{labels[title]}</small>")
        menu.append(f'<a href="#{key}">{escape(title)}<span>{links.get(title,"")}</span></a>')
        body.append(f'<h2 id="{key}">{escape(title)}</h2>')
        if reader == "system":
            body.append(md.render(GUIDE[title]))
        parts = re.split(r"^\[([\w.]+)\]\(([^)]+)\).*? · (\d+)\n\n````lean\n([\s\S]+?)\n````", content, flags=re.M)
        body.append(md.render(parts[0]))
        for i in range(1, len(parts), 5):
            mod, url, count, text, tail = parts[i:i+5]
            unit = "line" if count == "1" else "lines"
            body.append("<section>")
            if portable:
                heading = ("Drift · " if from_drift(mod) else "") + escape(mod)
                local = sorted((d for d in declarations if d["module"] == mod and
                                (mod, d["line"]) in ranges[title]), key=lambda d: d["line"])
                sig = "\n\n".join(d["signature"] for d in local)
                for d in local:
                    if d["id"] in shown:
                        raise ValueError(f"Duplicate signature for {d['name']}")
                    shown.add(d["id"])
            else:
                heading = f'<a href="{escape(url)}">{escape(mod)}</a>'
                sig = types.get(mod)
            body.append(f'<h3>{heading} · {count} {unit}</h3>')
            body.append(code(text, mod))
            if sig:
                body.append("<details><summary>Lean signatures</summary>" + code(sig) + "</details>")
            body.append("</section>")
            body.append(md.render(tail))
    if stops != found:
        raise ValueError(f"Missing reading links to {stops - found}")
    if set(links) != set(chapters[::2]) - {"Audit boundary"} or source.count("````lean") != sum(s.startswith("<h3>") for s in body):
        raise ValueError("Incomplete reader")
    title = escape(source.splitlines()[0].removeprefix("# "))
    for other in ("knowledge", "outer", "system", "guarded", "recovery"):
        body[0] = body[0].replace(f'href="{other}.md"', f'href="{other}.html"')
    document = f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title><style>{CSS}</style>
<main><nav aria-label="Chapters">{''.join(menu)}</nav><article id="start">{''.join(body)}</article></main>
<script>{SCRIPT}</script></html>"""
    if portable:
        ids = re.findall(r' id="([^"]+)"', document)
        refs = set(re.findall(r' (?:href|src)="([^"]+)"', document))
        if len(set(ids)) != len(ids) or refs - {"#" + i for i in ids}:
            raise ValueError("The standalone review has missing, external or duplicate anchors")
        if shown != {d["id"] for d in declarations}:
            raise ValueError("Missing declaration signatures")
        for root in roots:
            text = (TARGET / f"{root}-statement.txt").read_text()
            if escape(text.strip()) not in document:
                raise ValueError(f"Missing statement for {root}")
        folder = TARGET / "review"
        folder.mkdir(exist_ok=True)
        filename = "index.html" if reader == "system" else f"{reader}.html"
        (folder / filename).write_text(document)
    (TARGET / f"{reader}.html").write_text(document)


if __name__ == "__main__":
    render("knowledge", ["review"], ROUTES)
    render("outer", OUTER, OUTER_ROUTES)
    render("guarded", GUARDED, GUARDED_ROUTES)
    render("system", ["system-verifier"], SYSTEM_ROUTES)
    render("recovery", ["recovery-session"], RECOVERY_ROUTES)
    render("rsm4", RSM4, RSM4_ROUTES)
    render("rsm4-components", RSM4_COMPONENTS, RSM4_COMPONENT_ROUTES)
