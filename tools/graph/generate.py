#!/usr/bin/env python3
"""Regenerate the HTML, SVG and DOT dependency graphs.

After a Lake build, use Lean's .ilean reference indexes for resolved source
references, and its environment for type/body and inheritance dependencies.
When the project has no compiled files, produce a clearly labelled source
reference graph so the reading edition can be browsed before building.
"""
from pathlib import Path
from collections import defaultdict
import argparse
import json
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
DOCS = ROOT / "docs"
KINDS = {"def", "abbrev", "opaque", "structure", "class", "inductive", "instance"}
COMMAND = re.compile(
    r"(?m)^(?:(?:@\[[^\n]*?\]\s*)?)"
    r"(?:(?:private|protected|noncomputable|local|scoped|unsafe|partial) +)*"
    r"(?P<kind>def|abbrev|opaque|structure|class|inductive|instance|theorem|lemma)\b"
)
IDENT = r"[\w₀-₉ᵢⱼₖₗₘₙₚᵣₛₜₓ'!?]+"
NAME = re.compile(IDENT + r"(?:\." + IDENT + r")*")
START = re.compile(r"(?m)^\S")
MODULE_COLORS = {
    "RankModule": "#306aa6", "Place": "#31784f", "Filtration": "#147d83",
    "ValuedLattice": "#28868c", "CatZero": "#5a68a2", "Profile": "#8055a5",
    "Gaussian": "#947019", "Adelic": "#ba4b38", "ModP": "#257d99",
    "Probability": "#8b60aa", "NumberField": "#4b5c9d", "LinearAlgebra": "#406d70",
    "Definitions": "#707b82", "Other": "#697889",
}


def mask(source):
    """Blank comments and string literals without changing source offsets."""
    result = list(source)
    docs = []
    i = 0

    def blank(a, b):
        for j in range(a, b):
            if result[j] != "\n":
                result[j] = " "

    while i < len(source):
        if source.startswith("/-", i):
            start = i
            depth = 1
            i += 2
            while i < len(source) and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if source.startswith("/--", start):
                docs.append((start, i, source[start + 3:i - 2].strip()))
            blank(start, i)
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0:
                end = len(source)
            blank(i, end)
            i = end
        elif source[i] == '"':
            start = i
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            blank(start, min(i, len(source)))
        else:
            i += 1
    return "".join(result), docs


def modules():
    paths = sorted((ROOT / "src").rglob("*.lean")) + [ROOT / "ArithmeticFiltrationGeometry.lean"]
    result = {}
    for path in paths:
        name = ".".join(path.relative_to(ROOT / "src" if path.is_relative_to(ROOT / "src") else ROOT).with_suffix("").parts)
        result[name] = path
    return result


def group(module):
    parts = module.split(".")
    for topic in MODULE_COLORS:
        if topic in parts:
            return topic
    return "Other"


def doc_before(text, docs, start):
    for a, b, comment in reversed(docs):
        if b <= start:
            # Top-level declarations have a doc comment immediately before the
            # command, possibly followed by a declaration attribute.
            between = text[b:start].strip()
            if not between or re.fullmatch(r"(?:@\[[^\]]+\]\s*)+", between):
                return comment
            return None
    return None


def top_level_parts(text):
    """Split a list of parent structures at top-level commas."""
    depth = 0
    start = 0
    for i, c in enumerate(text):
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif c == "," and depth == 0:
            yield text[start:i]
            start = i + 1
    yield text[start:]


def source_index(files):
    records = []
    parents = {}
    imports = {}
    for module, path in files.items():
        text = path.read_text()
        masked, docs = mask(text)
        imports[module] = [name for line in masked.splitlines() if line.startswith("import ")
                           for name in line.split()[1:] if name in files]
        offsets = [m.start() for m in START.finditer(masked)] + [len(masked)]
        frames = [{"namespace": "", "opens": [], "variables": []}]
        for i, start in enumerate(offsets[:-1]):
            end = offsets[i + 1]
            block = masked[start:end]
            first = block.split("\n", 1)[0].strip()
            if first.startswith("namespace "):
                frames.append({"namespace": first.split()[1], "opens": [], "variables": []})
                continue
            if re.match(r"^(?:(?:noncomputable|public) )?section\b", first):
                frames.append({"namespace": "", "opens": [], "variables": []})
                continue
            if re.match(r"^end\b", first):
                if len(frames) > 1:
                    frames.pop()
                continue
            if first.startswith("open "):
                opens = block.strip().split()[1:]
                if opens and opens[0] != "scoped":
                    frames[-1]["opens"].extend(t for t in opens if NAME.fullmatch(t) and t not in {"in", "infix"})
                continue
            if first.startswith("variable "):
                frames[-1]["variables"].append(block)
                continue
            match = COMMAND.match(block)
            # Attributes occupy a separate unindented line in these files.
            # The following declaration is indexed at its own command.
            if not match:
                continue
            kind = match["kind"]
            rest = block[match.end():].lstrip()
            nm = NAME.match(rest)
            namespace = ".".join(f["namespace"] for f in frames if f["namespace"])
            line = text.count("\n", 0, start + match.start("kind")) + 1
            if kind == "instance" and (nm is None or nm.group() in {"where", "priority"}):
                # Anonymous instance names are generated by Lean. Use its
                # source location as the stable identifier until elaborated.
                short = f"instance@{line}"
                identifier = f"{module}::{short}"
                label = "instance " + rest.split(":=", 1)[0].split(" where", 1)[0].split("\n", 1)[0].strip()
            elif nm:
                short = nm.group()
                identifier = short.removeprefix("_root_.") if short.startswith("_root_.") else ".".join(filter(None, (namespace, short)))
                if "private" in first.split():
                    identifier = module + "::" + identifier
                label = identifier.split("::")[-1]
            else:
                continue
            r = {
                "id": identifier, "label": label, "kind": kind, "module": group(module),
                "sourceModule": module, "file": str(path.relative_to(ROOT)), "line": line,
                "docstring": doc_before(text, docs, start), "body": block,
                "namespace": namespace, "opens": [n for f in frames for n in f["opens"]],
                "variables": [v for f in frames for v in f["variables"]],
                "short": short, "sourceOffset": start,
            }
            if kind in {"structure", "class", "inductive"}:
                r["fields"] = re.findall(r"(?m)^  (" + IDENT + r")\s*(?=[:({\[])", block)
                header = block.split(" where", 1)[0]
                if " extends " in header or re.search(r"\bextends\b", header):
                    clause = re.split(r"\bextends\b", header, maxsplit=1)[1]
                    extends = []
                    for part in top_level_parts(clause):
                        part = part.strip()
                        alias = re.match(IDENT + r"\s*:\s*", part)
                        if alias:
                            part = part[alias.end():]
                        n = NAME.match(part)
                        if n:
                            extends.append(n.group())
                    parents[identifier] = extends
            records.append(r)
    return records, parents, imports


def source_graph(files):
    records, parent_names, imports = source_index(files)
    nodes = [r for r in records if r["kind"] in KINDS]
    by_name = defaultdict(list)
    by_suffix = defaultdict(list)
    for r in records:
        name = r["id"].split("::")[-1]
        for alias in [name] + [name + "." + f for f in r.get("fields", [])]:
            by_name[alias].append(r)
            by_suffix[alias.rsplit(".", 1)[-1]].append(r)

    ancestors = {}
    def visible_modules(module):
        if module not in ancestors:
            closure = {module}
            for dependency in imports[module]:
                closure.update(visible_modules(dependency))
            ancestors[module] = closure
        return ancestors[module]
    for m in files:
        visible_modules(m)

    def available(r, origin):
        return r["sourceModule"] in ancestors[origin["sourceModule"]] and (
            r["sourceModule"] != origin["sourceModule"] or r["sourceOffset"] < origin["sourceOffset"]
        ) and ("::" not in r["id"] or r["sourceModule"] == origin["sourceModule"])

    def resolve(token, origin, parent=False):
        clean = token.removeprefix("_root_.")
        ns = origin["namespace"].split(".") if origin["namespace"] else []
        # Lean's usual namespace lookup. Local binder names cannot be
        # reliably resolved without elaboration, so only consider project names.
        names = [".".join(ns[:i] + [clean]) for i in range(len(ns), 0, -1)]
        names += [clean] + [n + "." + clean for n in origin["opens"]]
        for name in names:
            found = {r["id"]:r for r in by_name.get(name, []) if available(r, origin)}
            if len(found) == 1:
                return next(iter(found.values()))
        # Resolve explicit dot notation conservatively. Ambiguous suffixes
        # are omitted until the compiled reference index is available.
        if parent or "." in clean:
            tail = clean.rsplit(".", 1)[-1]
            if parent or len(tail) >= 5:
                found = {r["id"]:r for r in by_suffix.get(tail, []) if available(r, origin)}
                if len(found) == 1:
                    return next(iter(found.values()))
        return None

    edges = {}
    ids = {n["id"] for n in nodes}
    for r in nodes:
        text = r["body"]
        # Include the section variables that actually occur in this declaration.
        tokens = set(NAME.findall(text))
        for v in reversed(r["variables"]):
            binders = set(re.findall(r"(?<![.\w])(" + IDENT + r")\s*:", v))
            used = set(NAME.findall(text))
            if binders & {t.split(".")[0] for t in used}:
                text += "\n" + v
        for token in set(NAME.findall(text)):
            t = resolve(token, r)
            if t and t["id"] in ids and t["id"] != r["id"]:
                edges[t["id"], r["id"]] = "dependency"
        for parent in parent_names.get(r["id"], []):
            t = resolve(parent, r, parent=True)
            if t and t["id"] in ids:
                edges[t["id"], r["id"]] = "extends"
    return nodes, edges


def compiled_graph(files):
    """Use actual elaborator-resolved names and inheritance metadata."""
    lib = ROOT / ".lake/build/lib/lean"
    ix = {}
    stale = False
    for module, file in files.items():
        index = lib / Path(*module.split(".")).with_suffix(".ilean")
        if not index.exists():
            return None
        stale = stale or index.stat().st_mtime < file.stat().st_mtime
        ix[module] = json.loads(index.read_text())
    if stale:
        # Lake tracks source content hashes, so copied sources can be newer
        # than their still-valid elaboration indexes.
        check = subprocess.run(
            ["lake", "--no-build", "build", "ArithmeticFiltrationGeometry"],
            cwd=ROOT, capture_output=True,
        )
        if check.returncode:
            return None
    records, _, _ = source_index(files)
    by_source = {(r["sourceModule"], r["line"]): r for r in records}
    nodes = []
    all_names = set()
    represented = set()
    for module, index in ix.items():
        for name, pos in index["decls"].items():
            all_names.add(name)
            r = by_source.get((module, pos[4] + 1))
            if r and r["kind"] in KINDS:
                nodes.append({**r, "id": name, "label": name if r["kind"] != "instance" else r["label"]})
                represented.add((module, r["line"]))
    # The source index occasionally omits a named abbreviation or definition.
    # Ask the elaborated environment about those names as well.
    for r in records:
        if (r["kind"] in KINDS and (r["sourceModule"], r["line"]) not in represented
                and "::" not in r["id"]):
            nodes.append(r)
    ids = {n["id"] for n in nodes}
    names = ROOT / ".lake/graph-names.txt"
    names.write_text("\n".join(sorted(ids)))
    output = subprocess.run(
        ["lake", "env", "lean", "--run", str(HERE / "Extract.lean"), str(names)],
        cwd=ROOT, capture_output=True, text=True, check=True,
    )
    extracted = {r["name"]: r for line in output.stdout.splitlines() if line.strip()
                 for r in [json.loads(line)]}
    nodes = [n for n in nodes if n["id"] in extracted]
    missing = ids - extracted.keys()
    if missing:
        print("Names absent from compiled environment:", sorted(missing))
    ids = set(extracted)
    def owner(name):
        while name:
            if name in ids:
                return name
            if name in all_names:
                return None
            name = name.rpartition(".")[0]
        return None
    edges = {}
    for index in ix.values():
        references = index["references"]
        if isinstance(references, list):
            # Lean 4.38+ encodes reference entries as alternating key and
            # value records. Constant keys have tag 0, module, and name.
            entries = ((key[2], ref) for key, ref in zip(references[::2], references[1::2])
                       if isinstance(key, list) and len(key) == 3 and key[0] == 0)
        else:
            # Earlier Lean versions store JSON-encoded keys in an object.
            entries = ((c["n"], ref) for key, ref in references.items()
                       if (c := json.loads(key).get("c")))
        for name, ref in entries:
            target = owner(name)
            if not target:
                continue
            for use in ref["usages"]:
                if len(use) >= 5 and use[4] in ids and target != use[4]:
                    edges[target, use[4]] = "dependency"
    # The environment provides the actual structure-extension relation and
    # references in elaborated types, including implicit arguments.
    for r in extracted.values():
        for ref in r["refs"]:
            t = owner(ref)
            if t and t != r["name"]:
                edges[t, r["name"]] = "dependency"
        for p in r["parents"]:
            if p in ids:
                edges[p, r["name"]] = "extends"
    return nodes, edges


def render(nodes, edges, source_only):
    public_fields = ["id", "label", "kind", "module", "sourceModule", "file", "line", "docstring"]
    nodes = [{key: r[key] for key in public_fields} for r in nodes]
    data = {"nodes": nodes, "edges": [
        {"source": s, "target": t, "kind": kind} for (s, t), kind in sorted(edges.items())
    ], "description": (
        "Source-reference graph. Arrows record conservatively resolved project declaration names "
        "in the source, including explicit structure inheritance. Implicit dependencies and ambiguous "
        "field notation require Lean's compiled reference index and are omitted here."
        if source_only else
        "Arrows record dependencies in elaborated Lean types, definition bodies and resolved source "
        "references. Red arrows are Lean structure extensions. Mathlib declarations are excluded."
    )}
    label = "Source-reference graph (before Lean elaboration)" if source_only else "Lean elaborated dependency graph"
    data["status"] = label
    counts = f"{len(nodes)} project declarations · {label}. Click a node to explore its neighbors."
    layout = (HERE / "layout.js").read_text()
    template = (HERE / "template.html").read_text()
    encoded = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    (DOCS / "dependency-graph.html").write_text(
        template.replace("__SUBTITLE__", counts).replace("__GRAPH_DATA__", encoded).replace("__LAYOUT_CODE__", layout)
    )
    subprocess.run(
        ["node", str(HERE / "render.js"), str(DOCS)],
        input=json.dumps(data, ensure_ascii=False), text=True, check=True,
    )
    print(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="use explicit source references without Lean")
    args = parser.parse_args()
    files = modules()
    result = None if args.source_only else compiled_graph(files)
    if result is None:
        result = source_graph(files)
        source_only = True
    else:
        source_only = False
    render(*result, source_only)


if __name__ == "__main__":
    main()
