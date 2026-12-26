"""Deterministic Claim-to-Witness Tomography (PCTW) engine.

Pure Python stdlib only. No floats, no third-party imports, no bare asserts.
Verifies structured claim manifests against on-disk witness bundles without
executing any untrusted code.
"""

import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

FINDING_CODES = (
    "SHA_MISMATCH",
    "MISSING_WITNESS",
    "PATH_TRAVERSAL",
    "JSON_VALUE_MISMATCH",
    "THEOREM_COUNT_MISMATCH",
    "LEAN_FORBIDDEN_TOKEN",
    "LEAN_IMPORT_VIOLATION",
    "PY_BARE_ASSERT",
    "PY_STDLIB_VIOLATION",
    "PY_NONDETERMINISM",
    "PROSE_DRIFT",
    "RATIONAL_IDENTITY_FAIL",
)

LEAN_FORBIDDEN_WORDS = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "implemented_by",
    "extern",
)

STDLIB_ROOTS = frozenset({
    "ast", "re", "json", "hashlib", "fractions", "pathlib", "tempfile",
    "shutil", "math", "os", "sys", "io", "abc", "argparse", "base64",
    "bisect", "collections", "copy", "csv", "dataclasses", "datetime",
    "decimal", "enum", "functools", "glob", "gzip", "heapq", "hmac",
    "inspect", "itertools", "keyword", "linecache", "locale", "numbers",
    "operator", "pickle", "platform", "pprint", "queue", "random", "secrets",
    "signal", "socket", "sqlite3", "stat", "string", "struct", "subprocess",
    "textwrap", "threading", "time", "traceback", "types", "typing", "unittest",
    "urllib", "uuid", "warnings", "weakref", "xml", "zipfile", "zlib",
    "contextlib", "datetime", "importlib", "traceback", "graphlib",
})

NONDET_CALLS = frozenset({
    "time.time",
    "time.time_ns",
    "datetime.now",
    "datetime.utcnow",
    "datetime.today",
    "uuid.uuid4",
    "uuid.uuid1",
})


def _word_pattern(word):
    return re.compile(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])")


def strip_lean_comments(src):
    """Remove Lean line comments, nested block comments, and string literals.

    Returns code with comments replaced by spaces and string literal contents
    blanked, so keyword scans never see text inside comments or strings.
    Handles nested /- ... -/ blocks and escaped quotes in strings.
    """
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0:
            if src.startswith("--", i):
                j = src.find("\n", i)
                if j == -1:
                    j = n
                out.append(" " * (j - i))
                i = j
            elif src.startswith("/-", i):
                depth = 1
                out.append("  ")
                i += 2
            elif src[i] == '"':
                j = i + 1
                closed = False
                while j < n:
                    if src[j] == "\\":
                        j += 2
                        continue
                    if src[j] == '"':
                        j += 1
                        closed = True
                        break
                    j += 1
                out.append('"' + " " * max(0, j - i - 2) + ('"' if closed else ""))
                i = j
            else:
                out.append(src[i])
                i += 1
        else:
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
    return "".join(out)


def lean_theorem_names(stripped):
    """Extract declared theorem/lemma names from stripped Lean source."""
    names = []
    for m in re.finditer(r"(?<![A-Za-z0-9_])(?:theorem|lemma)(?![A-Za-z0-9_])\s+([A-Za-z_][A-Za-z0-9_.']*)", stripped):
        names.append(m.group(1))
    return names


def resolve_json_path(doc, path):
    """Resolve a dotted/bracketed path like a.b[0].c against parsed JSON."""
    current = doc
    for token in re.findall(r"[^.\[\]]+|\[\d+\]", path):  # noqa: raw regex, no float math
        if token.startswith("["):
            idx = int(token[1:-1])
            if not isinstance(current, list) or idx >= len(current):
                raise KeyError(path)
            current = current[idx]
        else:
            if not isinstance(current, dict) or token not in current:
                raise KeyError(path)
            current = current[token]
    return current


def to_fraction(value):
    """Exact conversion: int stays int-exact; 'p/q' or 'p' strings become Fraction."""
    if isinstance(value, bool):
        raise ValueError("bool is not a quantitative value")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value)
    raise ValueError("unsupported quantitative value: %r" % (value,))


def values_equal(actual, expected):
    if isinstance(expected, str) or isinstance(actual, str) and "/" in str(expected):
        return to_fraction(actual) == to_fraction(expected)
    if isinstance(expected, bool) or isinstance(actual, bool):
        return actual is expected
    return actual == expected


def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _safe_witness_path(bundle_dir, rel):
    base = bundle_dir.resolve()
    candidate = (base / rel).resolve()
    if candidate != base and base not in candidate.parents:
        return None
    return candidate


def _verify_sha256sums(bundle_dir, findings, claim_id):
    sums = bundle_dir / "SHA256SUMS"
    if not sums.is_file():
        return 0
    count = 0
    for line in sums.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            continue
        digest, rel = parts[0], parts[1].strip().lstrip("*")
        count += 1
        p = _safe_witness_path(bundle_dir, rel)
        if p is None or not p.is_file():
            findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim_id, "detail": "SHA256SUMS entry missing: " + rel})
        elif _sha256_file(p) != digest:
            findings.append({"code": "SHA_MISMATCH", "severity": "error", "claim_id": claim_id, "detail": "SHA256SUMS digest mismatch: " + rel})
    return count


def _check_json_claim(bundle_dir, claim, findings):
    rel = claim["witness"]
    p = _safe_witness_path(bundle_dir, rel)
    if p is None:
        findings.append({"code": "PATH_TRAVERSAL", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    if not p.is_file():
        findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    doc = json.loads(p.read_text(encoding="utf-8"))
    try:
        actual = resolve_json_path(doc, claim["json_path"])
    except (KeyError, TypeError, ValueError):
        findings.append({"code": "JSON_VALUE_MISMATCH", "severity": "error", "claim_id": claim["claim_id"], "detail": "unresolvable path " + claim["json_path"]})
        return 1
    expected = claim["expected"]
    ok = False
    if claim.get("claim_type") == "json_fraction":
        try:
            ok = to_fraction(actual) == to_fraction(expected)
        except (ValueError, ZeroDivisionError):
            ok = False
    else:
        ok = values_equal(actual, expected)
    if not ok:
        findings.append({"code": "JSON_VALUE_MISMATCH", "severity": "error", "claim_id": claim["claim_id"], "detail": claim["json_path"] + " expected " + repr(expected) + " got " + repr(actual)})
    return 1


def _check_lean_claim(bundle_dir, claim, findings):
    rel = claim["witness"]
    p = _safe_witness_path(bundle_dir, rel)
    if p is None:
        findings.append({"code": "PATH_TRAVERSAL", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    if not p.is_file():
        findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    stripped = strip_lean_comments(p.read_text(encoding="utf-8"))
    names = lean_theorem_names(stripped)
    checks = 0
    if len(names) != int(claim["theorem_count"]):
        findings.append({"code": "THEOREM_COUNT_MISMATCH", "severity": "error", "claim_id": claim["claim_id"], "detail": "claimed %d theorems, found %d" % (int(claim["theorem_count"]), len(names))})
    checks += 1
    for word in LEAN_FORBIDDEN_WORDS:
        if _word_pattern(word).search(stripped):
            findings.append({"code": "LEAN_FORBIDDEN_TOKEN", "severity": "error", "claim_id": claim["claim_id"], "detail": "forbidden token '" + word + "' in " + rel})
    checks += 1
    if claim.get("pure_init"):
        if re.search(r"(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])\s+Mathlib", stripped):
            findings.append({"code": "LEAN_IMPORT_VIOLATION", "severity": "error", "claim_id": claim["claim_id"], "detail": "import Mathlib in pure_init module " + rel})
        checks += 1
    for name in claim.get("theorems", []):
        if name not in names:
            findings.append({"code": "THEOREM_COUNT_MISMATCH", "severity": "error", "claim_id": claim["claim_id"], "detail": "claimed theorem missing: " + name})
        checks += 1
    return checks


def _dotted_name(node):
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    if isinstance(node, ast.Name):
        parts.append(node.id)
    return ".".join(reversed(parts))


def _check_python_claim(bundle_dir, claim, findings):
    rel = claim["witness"]
    p = _safe_witness_path(bundle_dir, rel)
    if p is None:
        findings.append({"code": "PATH_TRAVERSAL", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    if not p.is_file():
        findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    src = p.read_text(encoding="utf-8")
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        findings.append({"code": "PY_BARE_ASSERT", "severity": "error", "claim_id": claim["claim_id"], "detail": "syntax error: " + str(exc)})
        return 1
    checks = 0
    has_assert = False
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            has_assert = True
    if has_assert:
        findings.append({"code": "PY_BARE_ASSERT", "severity": "error", "claim_id": claim["claim_id"], "detail": "bare assert in " + rel})
    checks += 1
    if claim.get("stdlib_only"):
        for node in ast.walk(tree):
            mods = []
            if isinstance(node, ast.Import):
                mods = [a.name.split(".")[0] for a in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module and node.level == 0:
                mods = [node.module.split(".")[0]]
            for root in mods:
                if root not in STDLIB_ROOTS:
                    findings.append({"code": "PY_STDLIB_VIOLATION", "severity": "error", "claim_id": claim["claim_id"], "detail": "third-party import '" + root + "' in " + rel})
        checks += 1
    if claim.get("deterministic"):
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                dotted = _dotted_name(node.func).replace("datetime.datetime", "datetime")
                if dotted in NONDET_CALLS or dotted.startswith("random."):
                    findings.append({"code": "PY_NONDETERMINISM", "severity": "error", "claim_id": claim["claim_id"], "detail": "non-deterministic call '" + dotted + "' in " + rel})
        checks += 1
    return checks


def _check_prose_claim(bundle_dir, manifest, claim, findings, lean_counts):
    rel = claim.get("witness", "README.md")
    p = _safe_witness_path(bundle_dir, rel)
    if p is None or not p.is_file():
        findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim["claim_id"], "detail": rel})
        return 1
    text = p.read_text(encoding="utf-8")
    checks = 0
    for spec in claim.get("checks", []):
        tag = spec["tag"]
        m = re.search("`" + re.escape(tag) + r"\s*[:=]?\s*([^`]*)`", text)
        found = m is not None
        value = m.group(1) if found else None
        checks += 1
        if not found:
            findings.append({"code": "PROSE_DRIFT", "severity": "error", "claim_id": claim["claim_id"], "detail": "tag missing in prose: " + tag})
            continue
        if "json_path" in spec:
            wpath = _safe_witness_path(bundle_dir, spec["witness"])
            if wpath is None or not wpath.is_file():
                findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim["claim_id"], "detail": spec["witness"]})
                continue
            doc = json.loads(wpath.read_text(encoding="utf-8"))
            actual = resolve_json_path(doc, spec["json_path"])
            if isinstance(actual, float):
                findings.append({"code": "PROSE_DRIFT", "severity": "error", "claim_id": claim["claim_id"], "detail": "float in witness for " + tag})
            elif str(actual) != value:
                findings.append({"code": "PROSE_DRIFT", "severity": "error", "claim_id": claim["claim_id"], "detail": tag + " prose '" + value + "' != witness '" + str(actual) + "'"})
        if "lean_count_claim" in spec:
            expected = lean_counts.get(spec["lean_count_claim"])
            if expected is None or str(expected) != value:
                findings.append({"code": "PROSE_DRIFT", "severity": "error", "claim_id": claim["claim_id"], "detail": tag + " prose count drift"})
    return checks


def _check_rational_identity(bundle_dir, claim, findings):
    wpath = _safe_witness_path(bundle_dir, claim["witness"])
    if wpath is None:
        findings.append({"code": "PATH_TRAVERSAL", "severity": "error", "claim_id": claim["claim_id"], "detail": claim["witness"]})
        return 1
    if not wpath.is_file():
        findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": claim["claim_id"], "detail": claim["witness"]})
        return 1
    doc = json.loads(wpath.read_text(encoding="utf-8"))
    def side(entries):
        total = Fraction(0)
        for e in entries:
            total += to_fraction(e["coeff"]) * to_fraction(resolve_json_path(doc, e["path"]))
        return total
    lhs = side(claim["lhs"])
    rhs = side(claim["rhs"])
    if lhs != rhs:
        findings.append({"code": "RATIONAL_IDENTITY_FAIL", "severity": "error", "claim_id": claim["claim_id"], "detail": "lhs=%s rhs=%s" % (lhs, rhs)})
    return 1


def audit_claim_bundle(bundle_dir, manifest):
    """Deterministically audit a claim bundle. Returns a sorted-key report."""
    bundle_dir = Path(bundle_dir)
    findings = []
    checks = 0
    lean_counts = {}
    for w in manifest.get("witnesses", []):
        rel = w["path"]
        p = _safe_witness_path(bundle_dir, rel)
        if p is None:
            findings.append({"code": "PATH_TRAVERSAL", "severity": "error", "claim_id": w.get("claim_id", rel), "detail": rel})
            checks += 1
            continue
        if not p.is_file():
            findings.append({"code": "MISSING_WITNESS", "severity": "error", "claim_id": w.get("claim_id", rel), "detail": rel})
        elif "sha256" in w and _sha256_file(p) != w["sha256"]:
            findings.append({"code": "SHA_MISMATCH", "severity": "error", "claim_id": w.get("claim_id", rel), "detail": rel})
        checks += 1
    checks += _verify_sha256sums(bundle_dir, findings, "sha256sums")
    for claim in manifest.get("claims", []):
        ctype = claim.get("claim_type")
        if ctype in ("json_exact", "json_fraction"):
            checks += _check_json_claim(bundle_dir, claim, findings)
        elif ctype == "lean_witness":
            checks += _check_lean_claim(bundle_dir, claim, findings)
            lean_counts[claim["claim_id"]] = int(claim["theorem_count"])
        elif ctype == "python_witness":
            checks += _check_python_claim(bundle_dir, claim, findings)
        elif ctype == "prose_binding":
            checks += _check_prose_claim(bundle_dir, manifest, claim, findings, lean_counts)
        elif ctype == "rational_identity":
            checks += _check_rational_identity(bundle_dir, claim, findings)
    findings.sort(key=lambda f: (f["code"], f["claim_id"], f["detail"]))
    return {
        "passed": len(findings) == 0,
        "checks_total": checks,
        "checks_failed": len(findings),
        "findings": findings,
    }
