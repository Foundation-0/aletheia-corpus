#!/usr/bin/env python3
"""Harvest literal research claims and check that each appears or is accounted for.

JSONL records keep the original excerpt, absolute source path, line, and hash.
Lean declarations cover theorem, lemma, def, abbrev, structure, inductive,
class, instance, axiom and opaque, tagged with decl_kind; ledgers are written mode 0644.
A paired CONSERVATION_SPEC.json takes {"downstream": ["post.md"],
"accounting": "ACCOUNTING.json", "require_t0_provenance": true}. Paths are relative
to the spec directory unless absolute. The latter two keys are optional.

Exit codes: 0 pass, 1 failed conservation/brief, 2 invalid input.
"""

from __future__ import annotations

import argparse
import ast
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from html import unescape
import json
import os
from pathlib import Path
import re
import sys
from tempfile import NamedTemporaryFile


STATUSES = frozenset({
    "PUBLISHED", "PROTOTYPED", "QUEUED", "FALSIFIED", "DEFERRED", "OUT_OF_SCOPE",
    "SHIPPED_VERBATIM", "LINKED_WITH_FORMULA", "EXPLICITLY_DEFERRED",
})
VISIBLE_EVIDENCE = frozenset({"SHIPPED_VERBATIM", "LINKED_WITH_FORMULA"})
REASON_REQUIRED = frozenset({"DEFERRED", "EXPLICITLY_DEFERRED", "OUT_OF_SCOPE"})
DOWNSTREAM = frozenset({".md", ".py", ".lean", ".html"})
RECEIPT = re.compile(r"(?:^|[_-])receipt\.md$", re.I)
DERIVED = re.compile(r"(?:^|[_. -])(?:receipts?|summar(?:y|ies)|recap|digest|synopsis)(?:$|[_. -])", re.I)
JSON_SOURCE = re.compile(r"VERDICT|RESULTS|INVENTORY", re.I)
JSON_CLAIM = re.compile(r"(?:^|_)(?:verif(?:ied|ication)|claims?|formulae?|formulas|metrics?|identit(?:y|ies)|equations?|theorems?|mechanisms?)(?:_|$)", re.I)
JSON_NEGATIVE = re.compile(r"(?:^|_)(?:unverified|unconfirmed|candidate[s]?|proposed|pending)(?:_|$)", re.I)
IDENTIFIER = r"(?:«[^»\n]+»|[^\W\d][\w'!?\u0300-\u036f]*)(?:\.(?:«[^»\n]+»|[^\W\d][\w'!?\u0300-\u036f]*))*"
TOKEN = re.compile(r"""\\[A-Za-z]+|«[^»\n]+»|\d+(?:\.\d+)?|[^\W\d][\w'!?\u0300-\u036f]*|[^\s]""")
LEAN_KINDS = ("theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance", "axiom", "opaque")
LEAN_DECL = re.compile(r"«[^»\n]+»|\b(" + "|".join(LEAN_KINDS) + r")\s+(" + IDENTIFIER + r")")
LEAN_PART = re.compile(r"""/-|-\/|--[^\n]*|«[^»\n]+»|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'""")
LEAN_COMMENT = re.compile(r"/-|-\/")
LEAN_END = re.compile(r"«[^»\n]+»|:=|\bwhere\b|[(){}\[\]⟨⟩]|^[ \t]*\|(?=\s)", re.M)
MARKER = re.compile(r"^\s*(?:>\s*)?(?:[-*+]\s+)?\**(CLAIM|THEOREM|FORMULA|MECHANISM)\s*:\**\s*(\S.*)$", re.I)
NAMED = re.compile(r"^\x60?(" + IDENTIFIER + r")\x60?\s*:\s*(?=\S)")
SYMBOL = re.compile(IDENTIFIER)
DISPLAY = re.compile(r"(?<!\\)\$\$(.+?)(?<!\\)\$\$|\\\[(.+?)\\\]|\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}(.+?)\\end\{\3\}", re.S)
LABEL = re.compile(r"\\(?:tag\*?|label)\s*\{[^{}]*\}")
EQUATION_HEAD = re.compile(r"^(?:#{1,6}\s+)?(?:\*\*)?(?:eq(?:uation)?\.?\s+|\((?=\d))[\w.:-]+\)?\s*[:.)-]?\s*(?:\*\*)?\s*(.+)$", re.I)
RELATION = re.compile(r"=|≤|≥|≠|≈|<|>|\\(?:leq?|geq?|neq?|approx|equiv)\b")
NUMBER = re.compile(r"(?<![\w.])[-+]?\d+(?:[.,]\d+)?(?:[eE][-+]?\d+)?")
TABLE_SEPARATOR = re.compile(r"\s*\|?\s*:?-+:?\s*(?:\|\s*:?-+:?\s*)+\|?\s*")
CITATION = re.compile(r"""[\w./%+@~:-]+\.(?:md|lean|py|jsonl?|png|jpe?g|webp|gif|svg|avif|tiff?|bmp|raw|heic)\b""", re.I)
HTML_HIDDEN = re.compile(r"<!--[\s\S]*?-->|<(script|style)\b[^>]*>[\s\S]*?</\1\s*>", re.I)


def blank(text: str) -> str:
    return re.sub(r"[^\n]", " ", text)


def canonical_path(path: Path) -> Path:
    # Check the lexical path as well as the target before traversing inputs.
    if "chabi" in path.absolute().parts:
        raise ValueError(f"excluded path: {path}")
    resolved = path.resolve(strict=True)
    if "chabi" in resolved.parts:
        raise ValueError(f"excluded path: {path}")
    return resolved


def raw_source(path: str) -> bool:
    return not any(DERIVED.search(part) for part in Path(path).parts)


def tokens(value: str) -> tuple[str, ...]:
    value = unescape(value)
    value = LABEL.sub("", value)
    value = re.sub(r"\\(?:left|right)(?![A-Za-z])|\\[,;! ]", "", value)
    return tuple(TOKEN.findall(value))


def mask_lean(source: str, *, strings: bool) -> str:
    """Blank nested comments and optionally strings, preserving offsets."""
    parts = []
    pos = depth = 0
    while match := (LEAN_COMMENT if depth else LEAN_PART).search(source, pos):
        word = match[0]
        parts.append(blank(source[pos:match.start()]) if depth else source[pos:match.start()])
        mask = depth or word.startswith(("/-", "--")) or (strings and not word.startswith("«"))
        if word == "/-":
            depth += 1
        elif word == "-/" and depth:
            depth -= 1
        parts.append(blank(word) if mask else word)
        pos = match.end()
    if depth:
        raise ValueError("unterminated Lean block comment")
    parts.append(source[pos:])
    return "".join(parts)


def lean_claims(source: str):
    syntax = mask_lean(source, strings=True)
    decls = [match for match in LEAN_DECL.finditer(syntax) if match[2]]
    for index, decl in enumerate(decls):
        stop = decls[index + 1].start() if index + 1 < len(decls) else len(source)
        depth = 0
        for part in LEAN_END.finditer(syntax, decl.end(), stop):
            word = part[0]
            if word.startswith("«"):
                continue
            if word in ("(", "{", "[", "⟨"):
                depth += 1
            elif word in (")", "}", "]", "⟩"):
                depth -= 1
            elif depth == 0:
                signature = source[decl.end():part.start()].strip()
                cleaned = mask_lean(signature, strings=False).strip()
                if not cleaned:
                    signature = source[decl.end():stop].strip()
                    cleaned = mask_lean(signature, strings=False).strip()
                if cleaned:
                    yield decl.start(), "lean", decl[2], signature, [decl[2], cleaned.strip().lstrip(":=").strip()], decl[1]
                    break
        else:
            if decl[1] in {"axiom", "opaque"} and depth == 0:
                signature = source[decl.end():stop].strip()
                cleaned = mask_lean(signature, strings=False).strip()
                if cleaned:
                    yield decl.start(), "lean", decl[2], signature, [decl[2], cleaned.strip().lstrip(":=").strip()], decl[1]
                    continue
            raise ValueError(f"could not locate the signature/body boundary for {decl[2]}")


def markdown_claims(source: str):
    visible = HTML_HIDDEN.sub(lambda match: blank(match[0]), source)
    spans = []
    for block in DISPLAY.finditer(visible):
        body = next(group for group in (block[1], block[2], block[4]) if group is not None).strip()
        label = LABEL.search(body)
        if tokens(body):
            yield block.start(), "equation", label[0] if label else "display equation", source[block.start():block.end()], [body]
        spans.append((block.start(), block.end()))
    lines = visible.splitlines(keepends=True)
    span = 0
    offset = 0
    in_table = False
    for index, line in enumerate(lines):
        start, offset = offset, offset + len(line)
        while span < len(spans) and spans[span][1] <= start:
            span += 1
        in_display = span < len(spans) and spans[span][0] < offset
        if TABLE_SEPARATOR.fullmatch(line):
            in_table = not in_display and index > 0 and "|" in lines[index - 1]
            continue
        in_table = in_table and not in_display and "|" in line
        if marker := MARKER.match(line.rstrip()):
            body = marker[2]
            named = NAMED.match(body)
            probes = [] if in_display else [body.strip("`$")]
            if named:
                probes.extend((named[1], body[named.end():].strip("`$")))
            elif SYMBOL.fullmatch(body.strip("`")):
                probes.append(body.strip("`"))
            yield start, marker[1].lower(), named[1] if named else marker[1].upper(), line.strip(), probes
        elif not in_display and (head := EQUATION_HEAD.match(line.rstrip())) and RELATION.search(head[1]):
            yield start, "equation", "numbered equation", line.strip(), [head[1].strip("`$ ")]
        elif not in_display and (in_table or line.lstrip().startswith("|")):
            cells = [cell.strip() for cell in re.split(r"(?<!\\)\|", line.strip().strip("|"))]
            if len(cells) > 1 and any(NUMBER.search(c) or RELATION.search(c) for c in cells):
                yield start, "table_row", cells[0], line.strip(), [" | ".join(cells)]


def python_claims(source: str, path: Path):
    """Read literal named check() calls from standalone verification scripts."""
    lines = source.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    try:
        tree = ast.parse(source, filename=str(path))
    except SyntaxError as exc:
        raise ValueError(f"invalid Python at line {exc.lineno}: {exc.msg}") from exc
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "check"
                and len(node.args) >= 2 and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, str) and node.args[0].value.strip()):
            name = node.args[0].value
            offset = offsets[node.lineno - 1] + len(lines[node.lineno - 1].encode()[:node.col_offset].decode())
            yield offset, "python_check", name, ast.get_source_segment(source, node), [name]


def strict_json(source: str):
    def object_pairs(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key: {key!r}")
            result[key] = value
        return result

    def invalid_constant(value):
        raise ValueError(f"invalid JSON constant: {value}")

    return json.loads(source, object_pairs_hook=object_pairs, parse_constant=invalid_constant)


def top_json_entries(source: str):
    # The object is validated first. Decode only its outer members here to keep
    # the physical key offset and literal key/value excerpt.
    if not isinstance(strict_json(source), dict):
        raise ValueError("claim JSON must be a top-level object")
    decoder = json.JSONDecoder()
    pos = source.index("{") + 1
    while True:
        pos += len(source[pos:]) - len(source[pos:].lstrip())
        if source[pos] == "}":
            break
        start = pos
        key, pos = decoder.raw_decode(source, pos)
        pos = source.index(":", pos) + 1
        pos += len(source[pos:]) - len(source[pos:].lstrip())
        value, pos = decoder.raw_decode(source, pos)
        key_parts = re.sub(r"(?<=[a-z])(?=[A-Z])", "_", key)
        key_parts = re.sub(r"\W+", "_", key_parts).replace("-", "_")
        if JSON_CLAIM.search(key_parts) and not JSON_NEGATIVE.search(key_parts) and value is not None and value is not False:
            literal = json.dumps(value, ensure_ascii=False, sort_keys=True)
            probes = [f"{key}: {literal}", f"{json.dumps(key, ensure_ascii=False)}: {literal}"]
            if isinstance(value, str) and value.strip():
                probes.append(value)
            yield start, "json_key", key, source[start:pos], probes
        pos += len(source[pos:]) - len(source[pos:].lstrip())
        if source[pos] == ",":
            pos += 1


def source_files(inputs: list[Path]):
    files = set()

    def onerror(error):
        raise error

    for item in inputs:
        path = canonical_path(item)
        if path.is_dir():
            for root, dirs, names in os.walk(path, onerror=onerror):
                dirs[:] = sorted(d for d in dirs if d != "chabi" and not d.startswith("."))
                files.update(Path(root) / n for n in names if not n.startswith(".") and n != "chabi")
        elif path.is_file():
            files.add(path)
        else:
            raise ValueError(f"not a regular file or directory: {item}")
    return sorted(files)


def harvest(inputs: list[Path], *, include_receipts: bool):
    for path in source_files(inputs):
        suffix = path.suffix.lower()
        if suffix == ".lean":
            extract = lean_claims
        elif suffix == ".py":
            extract = None
        elif suffix == ".md" and (include_receipts or not RECEIPT.search(path.name)):
            extract = markdown_claims
        elif suffix == ".json" and JSON_SOURCE.search(path.name):
            extract = top_json_entries
        else:
            continue
        if path.is_symlink() or not path.is_file():
            continue
        data = path.read_bytes()
        source = data.decode("utf-8")
        digest = sha256(data).hexdigest()
        newlines = [match.start() + 1 for match in re.finditer("\n", source)]
        seen = Counter()
        try:
            claims = python_claims(source, path) if extract is None else extract(source)
            for claim in sorted(claims):
                offset, kind, name, snippet, probes, *extra = claim
                key = json.dumps([str(path), kind, name, tokens(snippet)], ensure_ascii=False)
                occurrence = seen[key]
                seen[key] += 1
                row = {
                    "claim_id": sha256(f"{key}\n{occurrence}".encode()).hexdigest()[:24],
                    "kind": kind,
                    "name": name,
                    "source_file": str(path),
                    "line": bisect_right(newlines, offset) + 1,
                    "source_sha256": digest,
                    "snippet": snippet,
                    "match": sorted(set(probe for probe in probes if tokens(probe))),
                    "t0_provenance": raw_source(str(path)),
                }
                if extra:
                    row["decl_kind"] = extra[0]
                yield row
        except ValueError as exc:
            raise ValueError(f"{path}: {exc}") from exc


def read_ledger(path: Path):
    records = {}
    with canonical_path(path).open(encoding="utf-8") as ledger:
        for line_no, line in enumerate(ledger, 1):
            if not line.strip():
                continue
            row = strict_json(line)
            if (not isinstance(row, dict)
                    or not all(isinstance(row.get(k), str) and row[k].strip()
                               for k in ("claim_id", "kind", "name", "source_file", "source_sha256", "snippet"))
                    or not re.fullmatch(r"[0-9a-f]{64}", row["source_sha256"])
                    or type(row.get("line")) is not int or row["line"] < 1
                    or type(row.get("t0_provenance")) is not bool
                    or not isinstance(row.get("match"), list)
                    or not all(isinstance(p, str) and tokens(p) for p in row["match"])):
                raise ValueError(f"{path}:{line_no}: invalid ledger record")
            previous = records.setdefault(row["claim_id"], row)
            if row != previous:
                raise ValueError(f"{path}:{line_no}: conflicting claim_id {row['claim_id']}")
    return records


def accounting_errors(accounting, records):
    if not isinstance(accounting, dict):
        raise ValueError("accounting must be a JSON object keyed by claim_id")
    errors = {}
    for claim_id, entry in accounting.items():
        if claim_id not in records:
            errors[claim_id] = "unknown claim_id"
        elif not isinstance(entry, dict) or not isinstance(entry.get("status"), str) or entry["status"] not in STATUSES:
            errors[claim_id] = "invalid disposition"
        elif not isinstance(entry.get("reason", ""), str) or (
                entry["status"] in REASON_REQUIRED and not entry.get("reason", "").strip()):
            errors[claim_id] = "invalid or empty reason"
    return errors


def downstream_tokens(paths: list[Path]):
    indexes = []
    for path in sorted({canonical_path(p) for p in paths}):
        if path.suffix.lower() not in DOWNSTREAM or not path.is_file():
            raise ValueError(f"unsupported downstream file: {path}")
        source = path.read_text(encoding="utf-8")
        if path.suffix.lower() in {".md", ".html"}:
            source = HTML_HIDDEN.sub("\n", source)
        if path.suffix.lower() == ".html":
            source = re.sub(r"<\/?[A-Za-z][\w:-]*(?:\s+[^<>]*?)?\s*/?>", " ", source)
        if path.suffix.lower() == ".lean":
            source = mask_lean(source, strings=False)
        stream = tokens(source)
        start = {}
        for i, token in enumerate(stream):
            start.setdefault(token, []).append(i)
        indexes.append((stream, start))
    return indexes


def check(ledger: Path, downstream: list[Path], accounting_path: Path | None, require_t0: bool):
    records = read_ledger(ledger)
    accounting = strict_json(canonical_path(accounting_path).read_text(encoding="utf-8")) if accounting_path else {}
    errors = accounting_errors(accounting, records)
    indexes = downstream_tokens(downstream)
    counts = dict.fromkeys(("PUBLISHED_MATCHED", "EXPLICITLY_ACCOUNTED", "SILENTLY_DROPPED"), 0)
    dropped = []
    for claim_id, row in sorted(records.items()):
        status = accounting[claim_id]["status"] if claim_id in accounting and claim_id not in errors else None
        published = False
        for probe in row["match"]:
            seq = tokens(probe)
            if status == "LINKED_WITH_FORMULA" and (seq == tokens(row["name"]) or not RELATION.search(probe)):
                continue
            if any(stream[i:i + len(seq)] == seq for stream, starts in indexes for i in starts.get(seq[0], ())):
                published = True
                break
        if published:
            counts["PUBLISHED_MATCHED"] += 1
        elif status is not None and status not in VISIBLE_EVIDENCE:
            counts["EXPLICITLY_ACCOUNTED"] += 1
        else:
            counts["SILENTLY_DROPPED"] += 1
            dropped.append({k: row[k] for k in ("claim_id", "name", "source_file", "line", "snippet")})
    raw = {r["source_file"] for r in records.values() if r["t0_provenance"] and raw_source(r["source_file"])}
    missing_t0 = require_t0 and not raw
    return {
        **counts,
        "accounting_errors": errors,
        "missing_t0_provenance": missing_t0,
        "raw_t0_sources": len(raw),
        "silently_dropped": dropped,
    }


def brief(path: Path):
    from urllib.parse import unquote

    source = unquote(canonical_path(path).read_text(encoding="utf-8"))
    source = HTML_HIDDEN.sub("\n", source)
    refs = {m[0] for m in CITATION.finditer(source)}
    receipts = sorted(ref for ref in refs if RECEIPT.search(Path(ref).name))
    primary = sorted(ref for ref in refs if raw_source(ref)
                     and (Path(ref).name == "T0_CLAIMS_LEDGER.jsonl"
                          or Path(ref).suffix.lower() not in {".md", ".jsonl"}))
    return receipts, primary


def telemetry(root: Path) -> str:
    """Check existing sibling pairs read-only. The caller enforces a wall timeout."""
    total = ledgers = unpaired = 0
    unavailable = False

    def onerror(_error):
        nonlocal unavailable
        unavailable = True

    if root.is_symlink() or "chabi" in root.resolve().parts:
        return "unavailable ledgers=unknown"
    if not root.exists():
        return "n/a ledgers=0"
    for directory, dirs, files in os.walk(root, onerror=onerror):
        dirs[:] = [d for d in dirs if d not in {"chabi", "node_modules", "__pycache__"} and not d.startswith(".")]
        if "T0_CLAIMS_LEDGER.jsonl" not in files:
            continue
        ledgers += 1
        if "CONSERVATION_SPEC.json" not in files:
            unpaired += 1
            continue
        base = Path(directory)
        try:
            spec = strict_json(canonical_path(base / "CONSERVATION_SPEC.json").read_text(encoding="utf-8"))
            if not isinstance(spec, dict):
                raise ValueError("invalid conservation spec")
            paths = spec.get("downstream")
            account = spec.get("accounting")
            required = spec.get("require_t0_provenance", True)
            if (not isinstance(paths, list) or not paths or not all(isinstance(p, str) and p for p in paths)
                    or (account is not None and (not isinstance(account, str) or not account))
                    or type(required) is not bool):
                raise ValueError("invalid conservation spec")
            report = check(base / "T0_CLAIMS_LEDGER.jsonl", [base / p for p in paths],
                           base / account if account else None, required)
            total += report["SILENTLY_DROPPED"]
            unavailable |= bool(report["missing_t0_provenance"] or report["accounting_errors"])
        except (OSError, ValueError, RecursionError):
            unavailable = True
    status = "unavailable" if unavailable else "OK" if ledgers > unpaired else "n/a"
    if total:
        status = f"DROPPED:{total}"
    return f"{status} ledgers={ledgers} unpaired={unpaired}"


def write_ledger(path: Path, rows) -> None:
    if "chabi" in path.resolve().parts or "chabi" in path.absolute().parts:
        raise ValueError(f"excluded path: {path}")
    temp = None
    try:
        with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as out:
            temp = Path(out.name)
            for row in rows:
                out.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
        os.chmod(temp, 0o644)
        temp.replace(path)
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    h = commands.add_parser("harvest", help="Extract literal T⁰ claim records")
    h.add_argument("--sources", nargs="+", type=Path, required=True)
    h.add_argument("--out", type=Path, required=True)
    h.add_argument("--include-receipts", action="store_true")
    c = commands.add_parser("check", help="Check every ledger record")
    c.add_argument("--ledger", type=Path, required=True)
    c.add_argument("--downstream", nargs="+", type=Path, required=True)
    c.add_argument("--accounting", type=Path)
    c.add_argument("--require-t0-provenance", action="store_true")
    c.add_argument("--json", action="store_true")
    b = commands.add_parser("check-brief", help="Require primary citations in receipt-based briefs")
    b.add_argument("brief", type=Path)
    b.add_argument("--warn-only", action="store_true")
    t = commands.add_parser("telemetry", help="Summarize paired conservation specs read-only")
    t.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    try:
        if args.command == "harvest":
            write_ledger(args.out, harvest(args.sources, include_receipts=args.include_receipts))
            return 0
        if args.command == "check-brief":
            receipts, primary = brief(args.brief)
            if receipts and not primary:
                print("WARNING: receipt references without a raw T⁰ citation: " + ", ".join(receipts))
                return 0 if args.warn_only else 1
            print("check-brief=OK")
            return 0
        if args.command == "telemetry":
            print(telemetry(args.root))
            return 0
        report = check(args.ledger, args.downstream, args.accounting, args.require_t0_provenance)
        if args.json:
            print(json.dumps(report, ensure_ascii=False, sort_keys=True))
        else:
            print(" ".join(f"{key}={report[key]}" for key in
                           ("PUBLISHED_MATCHED", "EXPLICITLY_ACCOUNTED", "SILENTLY_DROPPED")))
            if report["missing_t0_provenance"]:
                print("ERROR: ledger contains zero raw T⁰ sources")
            for claim_id, error in sorted(report["accounting_errors"].items()):
                print(f"ERROR: {claim_id}: {error}")
            for row in report["silently_dropped"]:
                print(f"{row['claim_id']} {row['name']} {row['source_file']}:{row['line']}\n{row['snippet']}")
        return int(bool(report["SILENTLY_DROPPED"] or report["missing_t0_provenance"] or report["accounting_errors"]))
    except (OSError, ValueError, RecursionError) as exc:
        print(f"lossless_coverage_gate: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
