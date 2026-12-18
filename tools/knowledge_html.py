"""Optional offline reader. Requires markdown-it-py and Pygments."""

from html import escape, unescape
import re

from markdown_it import MarkdownIt
from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers import Lean4Lexer

from knowledge import (
    RECOVERY, RECOVERY_COMPONENTS, TARGET, count as line_count, from_drift, review_chapters,
    review_sections, signatures,
)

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


RECOVERY_ROUTES = {
    "Knowledge soundness": ["Recovery.Knowledge", "FailureBound", "Cost", "Payload.unpack", "Opens"],
    "Honest acceptance": ["Recovery.Complete", "Recovery.sender", "Recovery.verify"],
    "R1CS witnesses": ["Session.HonestAcceptance", "Session.WitnessKnowledge", "R1CS.Satisfies"],
    "Zero knowledge": ["Recovery.ZeroKnowledge", "Recovery.realView", "Rank.Sampler",
                       "Rank.Preserves", "Sampler.run", "Prefix.yes"],
    "Oracle": ["Algo.expect", "Log.lookup", "maxCalls"],
    "Basis": ["primaryTaps", "secondaryTaps", "sourceIndex", "Shear.shear", "Shear.correction"],
    "Sender": ["Recovery.sender", "Recovery.prove", "Recovery.attempt", "Attempt.send", "Recovery.finish"],
    "Verifier": ["Recovery.verify", "Review.check", "verifyStages"],
}

RECOVERY_COMPONENT_ROUTES = {
    "Observation": ["Recovery.releasedView"],
    "Outer simulation": ["Transcript.real", "Transcript.simulate", "Transcript.watch"],
}

def render(reader, roots, paths):
    md = MarkdownIt("commonmark").enable("table")
    source = (TARGET / f"{reader}.md").read_text()
    ranges = review_chapters(review_sections(reader))
    links = {title: f"{line_count(lines):,}" for title, lines in ranges.items()}
    source = source.replace("\n\nSee the [proof guide](../docs/verification/knowledge.md).", "")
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
        if title == "Orchard parameters":
            menu.append("<small>Appendix</small>")
        menu.append(f'<a href="#{key}">{escape(title)}<span>{links.get(title,"")}</span></a>')
        body.append(f'<h2 id="{key}">{escape(title)}</h2>')
        parts = re.split(r"^\[([\w.]+)\]\(([^)]+)\).*? · (\d+)\n\n````lean\n([\s\S]+?)\n````", content, flags=re.M)
        body.append(md.render(parts[0]))
        for i in range(1, len(parts), 5):
            mod, _, count, text, tail = parts[i:i+5]
            unit = "line" if count == "1" else "lines"
            body.append("<section>")
            heading = ("Drift · " if from_drift(mod) else "") + escape(mod)
            local = sorted((d for d in declarations if d["module"] == mod and
                            (mod, d["line"]) in ranges[title]), key=lambda d: d["line"])
            sig = "\n\n".join(d["signature"] for d in local)
            for d in local:
                if d["id"] in shown:
                    raise ValueError(f"Duplicate signature for {d['name']}")
                shown.add(d["id"])
            body.append(f'<h3>{heading} · {count} {unit}</h3>')
            body.append(code(text, mod))
            if sig:
                body.append("<details><summary>Lean signatures</summary>" + code(sig) + "</details>")
            body.append("</section>")
            body.append(md.render(tail))
    if stops != found:
        raise ValueError(f"Missing reading links to {stops - found}")
    if set(links) != set(chapters[::2]) or source.count("````lean") != sum(s.startswith("<h3>") for s in body):
        raise ValueError("Incomplete reader")
    title = escape(source.splitlines()[0].removeprefix("# "))
    document = f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title><style>{CSS}</style>
<main><nav aria-label="Chapters">{''.join(menu)}</nav><article id="start">{''.join(body)}</article></main>
<script>{SCRIPT}</script></html>"""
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
    filename = "index.html" if reader == "guarantees" else f"{reader}.html"
    (folder / filename).write_text(document)
    (TARGET / f"{reader}.html").write_text(document)



if __name__ == "__main__":
    render("circuit", ["circuit"], {
        "Binary R1CS with copies": ["R1CS.Satisfies"],
        "Specification": ["IronwoodJoinSplit.Satisfies", "Opens", "opens", "transferRules", "Sequential.defined"],
        "Witness bridge": ["publicInput", "CheckedCircuit"],
        "Recovery circuit": ["RecoveryBridge", "recoveryFile"],
    })
    render("guarantees", RECOVERY, RECOVERY_ROUTES)
    render("components", RECOVERY_COMPONENTS, RECOVERY_COMPONENT_ROUTES)
