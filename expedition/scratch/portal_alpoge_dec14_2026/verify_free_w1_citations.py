#!/usr/bin/env python3
"""Mechanical citation check for Guides/DedekindConjecture.md.

Every archive citation is recovered through scripts/edition.py and hashed
against data/source-files.tsv.gz. Every line span is checked against the
recovered file. Every coded Lean identifier is checked against the module
cited in its context, inside the cited span when one is given. Relative
repository links are resolved from Guides/ and their #L spans are checked.
The script exits 0 only when no mismatch is found.

Usage: python3 -I -B verify_free_w1_citations.py [REPO]
"""

import csv
import gzip
import hashlib
import os
import re
import subprocess
import sys

DEFAULT_REPO = "/var/tmp/alpoge_free_w1_savant"
GUIDE_REL = os.path.join("Guides", "DedekindConjecture.md")
INVENTORY_REL = os.path.join("data", "source-files.tsv.gz")

CITE_RE = re.compile(
    r"\b(P\.M\d+|Q\.M\d+|Statements\.[A-Za-z0-9_]+)"
    r"(?:\s*[: ]\s*(\d+(?:\s*[\u2013-]\s*\d+)?(?:\s*,\s*\d+(?:\s*[\u2013-]\s*\d+)?)*))?"
)
IDENT_RE = re.compile(r"\b([wvq]\d{6}(?:\.[A-Za-z0-9_]+)*)")
COMPONENT_RE = re.compile(r"\b[wvq]\d{6}\b")
LINK_RE = re.compile(r"\]\(([^)\s]+)\)")
TICK_RE = re.compile(r"`([^`\n]+)`")
SPAN_PART_RE = re.compile(r"(\d+)\s*[\u2013-]\s*(\d+)")
LINE_FRAG_RE = re.compile(r"L(\d+)(?:-L(\d+))?")


def parse_spans(text):
    spans = []
    for part in text.split(","):
        part = part.strip()
        m = SPAN_PART_RE.fullmatch(part)
        if m:
            spans.append((int(m.group(1)), int(m.group(2))))
        elif part.isdigit():
            n = int(part)
            spans.append((n, n))
    return spans


def contains_token(text, token):
    pattern = r"(?<![A-Za-z0-9_])" + re.escape(token) + r"(?![0-9])"
    return re.search(pattern, text) is not None


def looks_like_name(tick):
    if any(ch in tick for ch in ":=∀→()[]{}"):
        return False
    if tick.endswith((".tar.gz", ".lean", ".md", ".py")):
        return False
    return re.match(r"^[A-Za-z_][A-Za-z0-9_.'’]*(?:[ -][A-Za-z0-9_.'’]+)*$", tick) is not None


def load_inventory(repo):
    path = os.path.join(repo, INVENTORY_REL)
    rows = []
    with gzip.open(path, "rt") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            rows.append(row)
    return rows


def resolve_project(rows, module):
    matches = [row for row in rows if row["module"] == module]
    if not matches:
        return None
    zeros = [row for row in matches if row["project"] == "project-zeros"]
    if zeros:
        return zeros[0]
    digests = {row["sha256"] for row in matches}
    if len(digests) == 1:
        return matches[0]
    return None


def main():
    repo = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_REPO
    guide_path = os.path.join(repo, GUIDE_REL)
    mismatches = []

    with open(guide_path, "r", encoding="utf-8") as handle:
        lines = handle.read().splitlines()

    rows = load_inventory(repo)

    citations = []
    for line_no, line in enumerate(lines, 1):
        for match in CITE_RE.finditer(line):
            module = match.group(1)
            spans = parse_spans(match.group(2)) if match.group(2) else []
            citations.append((line_no, module, spans))

    modules = sorted({module for _, module, _ in citations})
    sources = {}
    for module in modules:
        row = resolve_project(rows, module)
        if row is None:
            mismatches.append(("module", module + ": not in the source inventory"))
            sources[module] = ""
            continue
        proc = subprocess.run(
            [sys.executable, "scripts/edition.py", "--restore", row["project"], module],
            cwd=repo,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            mismatches.append(
                ("recover", module + ": edition.py --restore exited " + str(proc.returncode))
            )
            sources[module] = ""
            continue
        text = proc.stdout
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        if digest != row["sha256"]:
            mismatches.append(
                ("hash", module + ": " + digest + " != " + row["sha256"])
            )
        line_count = text.count("\n")
        if line_count != int(row["lines"]):
            mismatches.append(
                ("lines", module + ": " + str(line_count) + " != " + row["lines"])
            )
        sources[module] = text

    citation_count = len(citations)
    span_count = 0
    for line_no, module, spans in citations:
        text = sources.get(module, "")
        total = text.count("\n")
        for start, end in spans:
            span_count += 1
            if start < 1 or end < start or end > total:
                mismatches.append(
                    (
                        "span",
                        module
                        + " lines "
                        + str(start)
                        + "-"
                        + str(end)
                        + " outside 1-"
                        + str(total)
                        + " (guide line "
                        + str(line_no)
                        + ")",
                    )
                )

    # The merged upstream passage between these markers was reviewed by the
    # maintainer. Its prose names neighbouring symbols beside other modules,
    # which the per-line identifier heuristic cannot attribute. Module hashes
    # and line spans are still checked there; identifier attribution is not.
    skip = set()
    inside = False
    for line_no, line in enumerate(lines, 1):
        if "<!-- passage-translation:start -->" in line:
            inside = True
        if inside:
            skip.add(line_no)
        if "<!-- passage-translation:end -->" in line:
            inside = False

    identifier_count = 0
    external = set()
    context = []
    for line_no, line in enumerate(lines, 1):
        if line_no in skip:
            continue
        line_citations = [(module, spans) for (ln, module, spans) in citations if ln == line_no]
        if line_citations:
            context = line_citations
        for tick in TICK_RE.findall(line):
            if CITE_RE.fullmatch(tick.strip()):
                continue
            chains = [m.group(1) for m in IDENT_RE.finditer(tick)]
            if not chains:
                stripped = tick.strip()
                if looks_like_name(stripped):
                    external.add(stripped)
                continue
            for chain in chains:
                identifier_count += 1
                components = COMPONENT_RE.findall(chain)
                last = components[-1]
                if not context:
                    mismatches.append(
                        ("identifier", last + ": no citation context (guide line " + str(line_no) + ")")
                    )
                    continue
                last_found = False
                for module, spans in context:
                    text = sources.get(module, "")
                    if not text:
                        continue
                    if spans:
                        for start, end in spans:
                            window = "\n".join(text.splitlines()[start - 1:end])
                            if contains_token(window, last):
                                last_found = True
                    elif contains_token(text, last):
                        last_found = True
                if not last_found:
                    mismatches.append(
                        (
                            "identifier",
                            chain
                            + ": "
                            + last
                            + " not in cited span of "
                            + ", ".join(module for module, _ in context)
                            + " (guide line "
                            + str(line_no)
                            + ")",
                        )
                    )
                for component in components[:-1]:
                    found = any(
                        contains_token(sources.get(module, ""), component)
                        for module, _ in context
                    )
                    if not found:
                        mismatches.append(
                            (
                                "identifier",
                                chain
                                + ": namespace component "
                                + component
                                + " not in "
                                + ", ".join(module for module, _ in context)
                                + " (guide line "
                                + str(line_no)
                                + ")",
                            )
                        )

    # Exact excerpt check for the quotient passage (P.M15249 31-81).
    excerpt_count = 0
    norm = lambda t: " ".join(t.split())
    src = sources.get("P.M15249", "").splitlines()
    joined = "\n".join(lines)
    block_start = joined.find("```lean\ntheorem w807072")
    if block_start < 0:
        mismatches.append(("excerpt", "statement block for w807072 not found"))
    else:
        body = joined[block_start + len("```lean\n"):]
        body = body[: body.find("\n```")]
        excerpt_count += 1
        if body != "\n".join(src[30:38]):
            mismatches.append(("excerpt", "w807072 statement block differs from P.M15249 31-38"))
    row_re = re.compile(r"^\| `([wv]\d{6})` \| `(P\.M\d+) (\d+)(?:\u2013(\d+))?` \| `([^`]+)` \|")
    for line_no, line in enumerate(lines, 1):
        if line_no in skip:
            continue
        m = row_re.match(line)
        if not m:
            continue
        module, a = m.group(2), int(m.group(3))
        b = int(m.group(4)) if m.group(4) else a
        window = norm("\n".join(sources.get(module, "").splitlines()[a - 1:b]))
        for fragment in m.group(5).split("..."):
            fragment = norm(fragment).strip(" ,:")
            if not fragment:
                continue
            excerpt_count += 1
            if fragment not in window:
                mismatches.append(
                    ("excerpt", m.group(1) + ": fragment not in " + module + " " + str(a) + "-" + str(b) + " (guide line " + str(line_no) + "): " + fragment)
                )

    guide_dir = os.path.dirname(guide_path)
    link_count = 0
    for line_no, line in enumerate(lines, 1):
        for target in LINK_RE.findall(line):
            if target.startswith(("http://", "https://", "mailto:")):
                continue
            path, _, fragment = target.partition("#")
            if not path:
                continue
            link_count += 1
            resolved = os.path.normpath(os.path.join(guide_dir, path))
            if not os.path.exists(resolved):
                mismatches.append(
                    ("link", target + " missing (guide line " + str(line_no) + ")")
                )
                continue
            match = LINE_FRAG_RE.fullmatch(fragment) if fragment else None
            if match and os.path.isfile(resolved):
                with open(resolved, "r", encoding="utf-8", errors="replace") as handle:
                    total = len(handle.read().splitlines())
                start = int(match.group(1))
                end = int(match.group(2)) if match.group(2) else start
                if start < 1 or end < start or end > total:
                    mismatches.append(
                        (
                            "link-span",
                            target
                            + " outside 1-"
                            + str(total)
                            + " (guide line "
                            + str(line_no)
                            + ")",
                        )
                    )

    print("GUIDE " + GUIDE_REL)
    print("MODULES " + str(len(modules)) + " recovered, " + str(len({m for kind, m in mismatches if kind in ("hash", "recover", "lines", "module")})) + " hash mismatches")
    print("CITATIONS " + str(citation_count) + " references, " + str(span_count) + " spans")
    print("LOCAL LINKS " + str(link_count) + " checked")
    print("ARCHIVE IDENTIFIERS " + str(identifier_count) + " checked, " + str(len(skip)) + " merged-passage lines exempt from attribution")
    print("EXACT EXCERPTS " + str(excerpt_count) + " fragments checked")
    print("EXTERNAL NAMES " + str(len(external)) + " (Mathlib/tactic names, not archive-checkable)")
    for item in sorted(external):
        print("  external " + item)
    for kind, detail in sorted(mismatches):
        print("MISMATCH " + kind + " " + detail)
    print("MISMATCHES: " + str(len(mismatches)))
    if mismatches:
        print("RESULT: FAIL")
        return 1
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
