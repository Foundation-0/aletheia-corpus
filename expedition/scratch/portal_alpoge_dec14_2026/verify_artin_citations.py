#!/usr/bin/env python3
"""Mechanically verify every file:line and coded identifier cited in
Guides/ArtinHolomorphy.md of the alpoge-lean-deobfuscated reading edition.

Original obfuscated sources are recovered byte-for-byte with the repository's
own scripts/edition.py machinery and checked against data/source-files.tsv.gz
SHA-256 hashes. No bare asserts: every check appends to a mismatch ledger and
the exit code reflects the ledger. Output is deterministic (sorted, no clocks)
so repeated `python3 -I -B` runs are byte-identical.

Usage: python3 -I -B verify_artin_citations.py [REPO_ROOT]
"""
import csv
import gzip
import hashlib
import importlib.util
import re
import sys
from pathlib import Path

REPO = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/var/tmp/alpoge_artin_strike")
GUIDE = REPO / "Guides" / "ArtinHolomorphy.md"
CACHE = REPO / ".strike_restore"
PROJECT = "project-zeros"

CODE = re.compile(r"\b[vw][0-9]{6}\b")
CITE_COLON = re.compile(r"P\.M([0-9]{5}):([0-9]+)(?:\u2013([0-9]+))?")
CITE_SPACE = re.compile(r"P\.M([0-9]{5}) ([0-9]+)\u2013([0-9]+)")
EDITION_CITE = re.compile(r"(Edition/[A-Za-z0-9_/]+\.lean):([0-9]+)(?:\u2013([0-9]+))?")
LINK_ANCHOR = re.compile(
    r"\(((?:\.\./)?(?:Edition|EntryPoints)/[A-Za-z0-9_/.\-]+\.lean)#L([0-9]+)(?:-L([0-9]+))?\)"
)
BACKTICK = re.compile(r"`([^`]+)`")
START = "<!-- passage-translation:start -->"
END = "<!-- passage-translation:end -->"

mismatches = []
counts = {"line_citations": 0, "identifier_checks": 0, "edition_anchors": 0, "link_anchors": 0}


def fail(where, detail):
    mismatches.append(f"{where}: {detail}")


def inventory_hashes():
    with gzip.open(REPO / "data" / "source-files.tsv.gz", "rt") as stream:
        return {(r["project"], r["module"]): r["sha256"]
                for r in csv.DictReader(stream, delimiter="\t")}


HASHES = inventory_hashes()
LIB = None
SOURCES = {}


def library():
    global LIB
    if LIB is None:
        sys.path.insert(0, str(REPO / "scripts"))
        spec = importlib.util.spec_from_file_location("edition", REPO / "scripts" / "edition.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        LIB = mod.Library()
    return LIB


def source(module):
    """Recovered original bytes as text, SHA-256 verified against the inventory."""
    if module in SOURCES:
        return SOURCES[module]
    key = (PROJECT, module)
    if key not in HASHES:
        fail("inventory", f"{module} not in source inventory")
        SOURCES[module] = ""
        return ""
    want = HASHES[key]
    cached = CACHE / (module + ".lean")
    if cached.exists():
        data = cached.read_bytes()
        if hashlib.sha256(data).hexdigest() == want:
            SOURCES[module] = data.decode("utf-8")
            return SOURCES[module]
    lib = library()
    data = lib.recover(lib.lookup(PROJECT, module))
    if hashlib.sha256(data).hexdigest() != want:
        fail("recovery", f"{module} recovered hash differs from inventory")
    CACHE.mkdir(exist_ok=True)
    cached.write_bytes(data)
    SOURCES[module] = data.decode("utf-8")
    return SOURCES[module]


def lines_of(module):
    return source(module).split("\n")


def range_text(module, start, end):
    rows = lines_of(module)
    if not 1 <= start <= end <= len(rows):
        fail("range", f"{module}:{start}\u2013{end} outside 1\u2013{len(rows)}")
        return ""
    counts["line_citations"] += 1
    return "\n".join(rows[start - 1:end])


def citations(line):
    found = []
    for match in CITE_COLON.finditer(line):
        start = int(match.group(2))
        end = int(match.group(3)) if match.group(3) else start
        found.append(("P.M" + match.group(1), start, end))
    for match in CITE_SPACE.finditer(line):
        found.append(("P.M" + match.group(1), int(match.group(2)), int(match.group(3))))
    return found


def union_text(cites):
    return "\n".join(range_text(m, a, b) for m, a, b in cites)


def check_tokens(tokens, text, where):
    for token in sorted(set(tokens)):
        counts["identifier_checks"] += 1
        if token not in text:
            fail(where, f"coded identifier {token} not found in cited source range(s)")


def names_dictionary():
    spellings = set()
    for path in sorted((REPO / "Edition" / "Names").glob("*.tsv")):
        with path.open("r", encoding="utf-8") as stream:
            for row in stream:
                spellings.add(row.split("\t", 1)[0])
    return spellings


def main():
    text = GUIDE.read_text(encoding="utf-8")
    if START not in text or END not in text:
        fail("markers", "passage-translation markers missing from guide")
        report(text)
        return
    before, rest = text.split(START, 1)
    section, after = rest.split(END, 1)
    legacy = before + after

    # --- new section: every coded token on a prose line must occur inside a
    # line range cited on that same line; fenced blocks inherit the citations
    # of the nearest preceding prose line.
    prose_lines = section.split("\n")
    in_block = False
    block_tokens = []
    block_cites = []
    last_prose_cites = []
    for number, line in enumerate(prose_lines, 1):
        where = f"guide+section:{number}"
        if line.startswith("```"):
            if in_block:
                check_tokens(block_tokens, union_text(block_cites), where + " (block)")
                block_tokens, block_cites = [], []
            else:
                block_cites = last_prose_cites
            in_block = not in_block
            continue
        if in_block:
            block_tokens.extend(CODE.findall(line))
            continue
        cites = citations(line)
        if line.strip():
            last_prose_cites = cites
        tokens = CODE.findall(line)
        if tokens:
            if not cites:
                fail(where, f"coded identifiers {sorted(set(tokens))} without a line citation")
            else:
                check_tokens(tokens, union_text(cites), where)
        for match in EDITION_CITE.finditer(line):
            rel, start = match.group(1), int(match.group(2))
            end = int(match.group(3)) if match.group(3) else start
            path = REPO / rel
            if not path.exists():
                fail(where, f"{rel} does not exist")
                continue
            rows = path.read_text(encoding="utf-8").split("\n")
            if not 1 <= start <= end <= len(rows):
                fail(where, f"{rel}:{start}\u2013{end} outside 1\u2013{len(rows)}")
                continue
            counts["edition_anchors"] += 1
            excerpt = "\n".join(rows[start - 1:end])
            for token in BACKTICK.findall(line):
                if re.fullmatch(r"[a-z][A-Za-z0-9_]*", token) and not CODE.fullmatch(token):
                    counts["identifier_checks"] += 1
                    if token not in excerpt:
                        fail(where, f"renamed identifier {token} not in {rel}:{start}\u2013{end}")

    # --- legacy prose: ranges must exist; coded tokens must occur in a module
    # cited on the same line, else anywhere in the cited corpus, else in the
    # repository's name dictionary.
    all_cited = sorted({m for m, _, _ in citations(legacy)})
    corpus = None
    dictionary = None
    for number, line in enumerate(legacy.split("\n"), 1):
        where = f"guide-legacy:{number}"
        cites = citations(line)
        for module, start, end in cites:
            range_text(module, start, end)
        tokens = CODE.findall(line)
        if not tokens:
            continue
        # Legacy prose may cross-reference an identifier whose home module is
        # cited elsewhere in the guide; accept line-local, then corpus, then
        # the repository name dictionary.
        local = "\n".join(source(m) for m, _, _ in cites) if cites else ""
        if corpus is None:
            corpus = "\n".join(source(m) for m in all_cited)
        for token in sorted(set(tokens)):
            counts["identifier_checks"] += 1
            if token in local or token in corpus:
                continue
            if dictionary is None:
                dictionary = names_dictionary()
            if token not in dictionary:
                fail(where, f"coded identifier {token} absent from cited corpus and name dictionary")

    # --- markdown links with #L anchors into Edition/EntryPoints.
    for match in LINK_ANCHOR.finditer(text):
        rel = match.group(1).removeprefix("../")
        path = REPO / rel
        start = int(match.group(2))
        end = int(match.group(3)) if match.group(3) else start
        if not path.exists():
            fail("link", f"{rel} does not exist")
            continue
        rows = path.read_text(encoding="utf-8").split("\n")
        counts["link_anchors"] += 1
        if not 1 <= start <= end <= len(rows):
            fail("link", f"{rel}#L{start}-L{end} outside 1\u2013{len(rows)}")

    report(text)


def report(text):
    modules = sorted(SOURCES)
    digest_rows = []
    for module in modules:
        data = source(module).encode("utf-8")
        digest_rows.append(f"{module}\t{hashlib.sha256(data).hexdigest()}")
    print(f"guide: {GUIDE.relative_to(REPO)}")
    print(f"guide_sha256: {hashlib.sha256(text.encode('utf-8')).hexdigest()}")
    print(f"modules_recovered: {len(modules)}")
    print(f"line_citations_checked: {counts['line_citations']}")
    print(f"identifier_checks: {counts['identifier_checks']}")
    print(f"edition_anchors_checked: {counts['edition_anchors']}")
    print(f"link_anchors_checked: {counts['link_anchors']}")
    corpus_hash = hashlib.sha256("\n".join(digest_rows).encode("utf-8")).hexdigest()
    print(f"recovered_corpus_sha256: {corpus_hash}")
    if mismatches:
        print(f"MISMATCHES: {len(mismatches)}")
        for item in sorted(mismatches):
            print("  " + item)
        sys.exit(1)
    print("MISMATCHES: 0")
    print("VERDICT: PASS")
    sys.exit(0)


if __name__ == "__main__":
    main()
