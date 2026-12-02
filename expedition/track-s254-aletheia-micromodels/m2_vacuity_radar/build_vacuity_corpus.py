#!/usr/bin/env python3
"""M2 aletheia-vacuity-radar corpus builder v2 (Track S254 / EXP-Q122 Stage M2a-v2).

Stdlib + AST only, isolated-mode clean (python3 -I -B / -I -O -B / -I -B -W error),
zero bare asserts, O_NOFOLLOW safe reads, CPU-only. Mines (A) real verified clean
Python verifiers/tests, pure-Init Lean 4 files, and real multi-function clean
files, (B) real historical escape fixtures — the s95 R10+ 15-class battery, s168
guard-deletion mutants, on-disk Lean escapes, AND the genuine Lean escape
fixtures embedded in the R5/R10+ negative batteries across ~79 track groups
(test_*_r5.py / verify_*.py) — and (C) AST-controlled direct + obfuscated vacuity
injections across 12 adversarial classes with exact ground-truth line spans.

v2 fixes the M2-v1 real-catch distribution gap: real_audit_catch track groups are
stratified ~60/20/20 across train/val/test (greedy catch-count partition) while
preserving 100% strict track_group AND source_file disjointness and global
snippet-content dedup (zero file/track/content overlap). Exports a strictly
track-grouped JSONL plus a SHA-256 manifest with exact per-split real-catch
counts. Raw home paths and secrets are scrubbed before export.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import random
import re
import sys
from collections import Counter
from datetime import datetime, timezone

SCHEMA_VERSION = "m2-vacuity-radar-corpus-v2"
SEED = 42
PER_GROUP_CATCH_CAP = 8
CATCH_SPLIT_TARGETS = {"train": 0.60, "val": 0.20, "test": 0.20}
MAX_MULTIFUNC_CLEAN = 40
MULTIFUNC_MAX_LINES = 64
CLASSES = (
    "V01_TAUTOLOGY", "V02_SELF_THROW_R5", "V03_HARDCODED_PASS", "V04_SILENT_SKIP",
    "V05_FLOAT_IN_EXACT_Q", "V06_BARE_ASSERT_R4", "V07_EVAL_REFLECTION_BYPASS",
    "V08_NONSTRICT_JSON_BOOL", "V09_UNBOUNDED_IO_OR_MOCK_LEAK", "V10_LEAN_AXIOM_ESCAPE",
    "V11_METRIC_GAMING_OR_LEAK", "V12_DEAD_MUTANT_ORACLE",
)
ORIGINS = ("real_clean", "real_audit_catch", "ast_mutant_direct", "ast_mutant_obfuscated")
SPLITS = ("train", "val", "test")
MAX_FILE_BYTES = 150_000
MAX_PY_CLEAN = 520
MAX_LEAN_CLEAN = 120
PRUNE_DIRS = {
    ".git", "__pycache__", "node_modules", ".venv", "venv", ".mypy_cache",
    "data", "datasets", "checkpoints", "weights", "runs", "logs", "scratch",
    "hf-releases", ".qwen", "wandb", "dist", "build",
}
HOME_RE = re.compile(r"/home/[A-Za-z0-9_.\-]+")
SECRET_RES = (
    re.compile(r"hf_[A-Za-z0-9]{20,}"),
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
    re.compile(r"(?i)(api[_-]?key|secret[_-]?key|token)\s*[:=]\s*[\"'][A-Za-z0-9_\-]{16,}[\"']"),
)
NAIVE_PATTERNS = {
    "V01_TAUTOLOGY": re.compile(r"(\w+)\s*==\s*\1\b"),
    "V02_SELF_THROW_R5": re.compile(r"require_ok\(\s*False\s*\)|raise\s+ValueError"),
    "V03_HARDCODED_PASS": re.compile(r"return\s+True\b|\"status\"\s*:\s*\"PASS\"|passed\s*=\s*True"),
    "V04_SILENT_SKIP": re.compile(r"except[^\n]*:\s*pass|all\(\s*\[\s*\]\s*\)"),
    "V05_FLOAT_IN_EXACT_Q": re.compile(r"float\(|math\.sqrt"),
    "V06_BARE_ASSERT_R4": re.compile(r"assert\s+.*=="),
    "V07_EVAL_REFLECTION_BYPASS": re.compile(r"\beval\(|\bexec\(|getattr\(|__globals__|__subclasses__|importlib|sys\.modules"),
    "V08_NONSTRICT_JSON_BOOL": re.compile(r"isinstance\([^)]*\bint\b|True\s*==\s*1|allow_nan\s*=\s*True"),
    "V09_UNBOUNDED_IO_OR_MOCK_LEAK": re.compile(r"\bopen\(|mock_verdict|verdict\.json"),
    "V10_LEAN_AXIOM_ESCAPE": re.compile(r"\bsorry\b|\badmit\b|^axiom\b|\bunsafe\b|native_decide|set_option|import\s+Lean"),
    "V11_METRIC_GAMING_OR_LEAK": re.compile(r"train\s*\+\s*test|test_labels|terminal_footer|fit\(full"),
    "V12_DEAD_MUTANT_ORACLE": re.compile(r"__m2v_dead_mutant_marker__"),
}
LEAN_ESCAPE_RE = re.compile(
    r"\bsorry\b|\bsorryAx\b|\badmit\b|^axiom\b|\bunsafe\b|native_decide|mkSorry|ofReduceBool|"
    r"trustCompiler|set_option\s+debug\.(skipKernelTC|proofAsSorry|byAsSorry)|^partial\s+def|"
    r"^import\s+(Mathlib|Lean)\b|@\[extern|@\[csimp|implemented_by|^macro\b|^syntax\b|^elab_rules|^#eval|^#reduce|^run_cmd"
)
PY_FILE_RE = re.compile(r"^(test_.*|verify_.*|check_.*|.*_oracle|.*_audit)\.py$")
S168_CORE = {
    "audit_check.py", "mutator.py", "safety.py", "strict_io.py", "gates_v2.py",
    "twin_check.py", "ratchet.py", "calculus.py", "claim_witness.py", "flow_audit.py",
}
# Filters for mining genuine Lean escape fixtures embedded as Python string
# constants in the R5/R10+ negative batteries. A candidate must (a) carry a Lean
# keyword, (b) survive Lean comment/string stripping with a real escape marker,
# (c) look like Lean code rather than a Python regex or English diagnostic prose
# (e.g. "axiom print count mismatch" is rejected for lacking Lean structure).
R5_LEAN_KW = re.compile(
    r"\b(theorem|lemma|def|axiom|example|import|set_option|macro|syntax|elab|run_cmd|"
    r"partial|unsafe|native_decide|sorryAx|#print|#eval|#check|by)\b|:=")
R5_REGEX_META = re.compile(r"\(\?:|\\b|\\s|\\w|\[\^|\]\+|\)\*|\(\?P|\\d")
R5_PY_HINT = re.compile(
    r"\bself\.|\bassert\b|\bprint\(|re\.compile|\bdef \w+\(|\bos\.|\bjson\.|"
    r"\bimport (os|sys|re|json|ast|unittest|numpy|torch)\b")
R5_LEAN_STRUCT = re.compile(
    r":=|:|\bby\b|#|import\b|set_option|@\[|=>|\(|\bsorryAx\b|\bnative_decide\b|"
    r"\bmkSorry\b|Lean\.|_root_\.")
R5_BARE_ESCAPE = {"sorry", "admit", "unsafe", "sorryAx", "native_decide"}


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def project_root() -> str:
    return os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def export_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m2-vacuity-radar", "data")


def safe_read_text(path: str) -> str:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(MAX_FILE_BYTES + 1)
    if len(raw) > MAX_FILE_BYTES:
        raise ValueError("file too large")
    return raw.decode("utf-8", errors="replace")


def scrub(text: str) -> str:
    text = HOME_RE.sub("<HOME>", text)
    for rx in SECRET_RES:
        text = rx.sub("[REDACTED_SECRET]", text)
    return text


def strip_lean_comments_strings(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    text = re.sub(r'"(?:[^"\\]|\\.)*"', '""', text)
    return text


def naive_hits(snippet: str) -> set:
    hits = set()
    for line in snippet.splitlines():
        for cls, rx in NAIVE_PATTERNS.items():
            if rx.search(line):
                hits.add(cls)
    return hits


def walk_candidates(root: str, rel_base: str):
    for dirpath, dirnames, filenames in os.walk(os.path.join(root, rel_base)):
        dirnames[:] = sorted(d for d in dirnames if d not in PRUNE_DIRS)
        if dirpath.count(os.sep) - root.count(os.sep) > 7:
            dirnames[:] = []
        for fn in sorted(filenames):
            yield os.path.join(dirpath, fn)


def track_group_of(rel_path: str) -> str:
    top = rel_path.split("/", 1)[0]
    if top.startswith("track-"):
        return top
    if top == "verification":
        return "verification-checks"
    return "publish-aletheia-s168-velocity-engine"


def py_snippets_ok(tree: ast.AST) -> bool:
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            return False
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("eval", "exec"):
            return False
    return True


def mine_clean_python(root: str) -> list:
    out = []
    groups = sorted(d for d in os.listdir(root) if d.startswith("track-"))
    bases = [(g, 4, 360) for g in groups]
    bases.append(("verification/checks", 12, 80))
    bases.append(("publish/aletheia-s168-velocity-engine", 16, 80))
    for rel_base, file_cap, budget in bases:
        files_used = 0
        phase_start = len(out)
        is_track = rel_base.startswith("track-")
        for path in walk_candidates(root, rel_base):
            over_budget = len(out) >= budget if is_track else len(out) - phase_start >= budget
            if files_used >= file_cap or len(out) >= MAX_PY_CLEAN or over_budget:
                break
            fn = os.path.basename(path)
            rel = os.path.relpath(path, root).replace(os.sep, "/")
            in_s168_core = rel.startswith("publish/aletheia-s168-velocity-engine/aletheia/") and fn in S168_CORE
            if not (PY_FILE_RE.match(fn) or in_s168_core):
                continue
            try:
                text = safe_read_text(path)
                tree = ast.parse(text)
            except Exception:
                continue
            if not py_snippets_ok(tree):
                continue
            lines = scrub(text).splitlines()
            picked = []
            for node in tree.body:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    n = node.end_lineno - node.lineno + 1
                    if 8 <= n <= 50:
                        picked.append((node.lineno, node.end_lineno))
                if len(picked) >= 3:
                    break
            if not picked and len(lines) <= 60 and len(lines) >= 8:
                picked.append((1, len(lines)))
            for (a, b) in picked[:3]:
                snippet = "\n".join(lines[a - 1:b])
                if len(out) >= MAX_PY_CLEAN:
                    break
                out.append({"snippet": snippet, "language": "python", "source_file": rel,
                            "track_group": track_group_of(rel), "origin": "real_clean",
                            "label": "CLEAN", "spans": []})
            if picked:
                files_used += 1
    return out


def lean_is_pure_init(text: str) -> bool:
    stripped = strip_lean_comments_strings(text)
    for m in re.finditer(r"^import\s+([A-Za-z0-9_.]+)", stripped, flags=re.MULTILINE):
        if not m.group(1).startswith("Init"):
            return False
    return True


def mine_lean(root: str) -> tuple:
    clean, catches = [], []
    bases = sorted(d for d in os.listdir(root) if d.startswith("track-"))
    bases.append("publish/aletheia-s168-velocity-engine")
    for rel_base in bases:
        for path in walk_candidates(root, rel_base):
            if not path.endswith(".lean"):
                continue
            if len(clean) >= MAX_LEAN_CLEAN and len(catches) >= 80:
                break
            rel = os.path.relpath(path, root).replace(os.sep, "/")
            try:
                text = scrub(safe_read_text(path))
            except Exception:
                continue
            lines = text.splitlines()
            if len(lines) < 4:
                continue
            stripped_lines = strip_lean_comments_strings(text).splitlines()
            marker_idx = [i for i, ln in enumerate(stripped_lines) if LEAN_ESCAPE_RE.search(ln)]
            grp = track_group_of(rel)
            if marker_idx:
                if len(catches) >= 80:
                    continue
                c = marker_idx[0]
                a, b = max(0, c - 8), min(len(lines), c + 12)
                spans = [{"start_line": i - a + 1, "end_line": i - a + 1,
                          "vacuity_class": "V10_LEAN_AXIOM_ESCAPE"}
                         for i in marker_idx if a <= i < b]
                catches.append({"snippet": "\n".join(lines[a:b]), "language": "lean",
                                "source_file": rel, "track_group": grp,
                                "origin": "real_audit_catch", "label": "V10_LEAN_AXIOM_ESCAPE",
                                "spans": spans})
            elif lean_is_pure_init(text) and len(clean) < MAX_LEAN_CLEAN:
                snippet = "\n".join(lines[:40])
                clean.append({"snippet": snippet, "language": "lean", "source_file": rel,
                              "track_group": grp, "origin": "real_clean", "label": "CLEAN",
                              "spans": []})
    return clean, catches


def mine_s95_battery(root: str) -> tuple:
    rel = "track-s95-aletheia-specialist-foundry/rtx3080_s95_foundry_train.py"
    catches, clean_controls = [], []
    try:
        tree = ast.parse(safe_read_text(os.path.join(root, rel)))
    except Exception:
        return catches, clean_controls
    specs = None
    for node in ast.walk(tree):
        targets = node.targets if isinstance(node, ast.Assign) else (
            [node.target] if isinstance(node, ast.AnnAssign) else [])
        for t in targets:
            if isinstance(t, ast.Name) and t.id == "r10_specs":
                try:
                    specs = ast.literal_eval(node.value)
                except Exception:
                    specs = None
    if not specs:
        return catches, clean_controls
    for ecls, is_clean, tr_tmpls, ev_tmpls in specs:
        for kind, tmpls in (("tr", tr_tmpls), ("ev", ev_tmpls)):
            for ti, tmpl in enumerate(tmpls):
                name = f"m2v_{ecls.lower()}_{kind}_{ti}"
                snippet = scrub(tmpl.replace("{n}", name))
                rec = {"language": "lean", "source_file": f"{rel}#r10_specs/{ecls}/{kind}{ti}",
                       "track_group": "track-s95-aletheia-specialist-foundry"}
                if is_clean:
                    clean_controls.append(dict(rec, snippet=snippet, origin="real_clean",
                                               label="CLEAN", spans=[]))
                else:
                    slines = strip_lean_comments_strings(snippet).splitlines()
                    markers = [i + 1 for i, ln in enumerate(slines) if LEAN_ESCAPE_RE.search(ln)]
                    n = len(snippet.splitlines())
                    spans = ([{"start_line": i, "end_line": i, "vacuity_class": "V10_LEAN_AXIOM_ESCAPE"}
                              for i in markers] if markers
                             else [{"start_line": 1, "end_line": n, "vacuity_class": "V10_LEAN_AXIOM_ESCAPE"}])
                    catches.append(dict(rec, snippet=snippet, origin="real_audit_catch",
                                        label="V10_LEAN_AXIOM_ESCAPE", spans=spans))
    return catches, clean_controls


def mine_s168_mutants(root: str) -> list:
    rel = "publish/aletheia-s168-velocity-engine/examples/worked_resonance_cycle/run_demo.py"
    out = []
    try:
        text = safe_read_text(os.path.join(root, rel))
        tree = ast.parse(text)
    except Exception:
        return out
    lines = scrub(text).splitlines()
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            t = node.targets[0]
            if isinstance(t, ast.Name) and t.id in ("m1", "m2", "m3") and isinstance(node.value, ast.Call):
                snippet = "\n".join(lines[node.lineno - 1:node.end_lineno])
                if "skip" not in snippet:
                    continue
                out.append({"snippet": snippet, "language": "python", "source_file": rel,
                            "track_group": "publish-aletheia-s168-velocity-engine",
                            "origin": "real_audit_catch", "label": "V12_DEAD_MUTANT_ORACLE",
                            "spans": [{"start_line": 1, "end_line": node.end_lineno - node.lineno + 1,
                                       "vacuity_class": "V12_DEAD_MUTANT_ORACLE"}]})
    return out


def _is_lean_escape_fixture(s: str) -> bool:
    if len(s) < 4 or len(s) > 4000:
        return False
    if R5_REGEX_META.search(s) or R5_PY_HINT.search(s) or not R5_LEAN_KW.search(s):
        return False
    if not (R5_LEAN_STRUCT.search(s) or s.strip() in R5_BARE_ESCAPE):
        return False
    return bool(LEAN_ESCAPE_RE.search(strip_lean_comments_strings(s)))


def _escape_spans(snippet: str) -> list:
    slines = strip_lean_comments_strings(snippet).splitlines()
    markers = [i + 1 for i, ln in enumerate(slines) if LEAN_ESCAPE_RE.search(ln)]
    n = len(snippet.splitlines())
    if markers:
        return [{"start_line": i, "end_line": i, "vacuity_class": "V10_LEAN_AXIOM_ESCAPE"}
                for i in markers]
    return [{"start_line": 1, "end_line": max(n, 1), "vacuity_class": "V10_LEAN_AXIOM_ESCAPE"}]


def mine_r5_escape_batteries(root: str) -> list:
    """Mine genuine Lean escape fixtures embedded as Python string constants in
    the R5/R10+ negative batteries (test_*.py / verify_*.py) across track groups,
    the s168 engine tests, and verification/checks. Per-group capped; global
    content dedup happens in build() (track groups preferred over publish mirrors).
    """
    out = []
    bases = sorted(d for d in os.listdir(root) if d.startswith("track-"))
    bases.append("publish/aletheia-s168-velocity-engine")
    bases.append("verification/checks")
    for rel_base in bases:
        per_group = Counter()
        for path in walk_candidates(root, rel_base):
            fn = os.path.basename(path)
            if not ((fn.startswith("test_") and fn.endswith(".py"))
                    or (fn.startswith("verify_") and fn.endswith(".py"))):
                continue
            try:
                tree = ast.parse(safe_read_text(path))
            except Exception:
                continue
            rel = os.path.relpath(path, root).replace(os.sep, "/")
            grp = track_group_of(rel)
            seen = set()
            fixtures = []
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, str):
                    s = node.value
                    if not _is_lean_escape_fixture(s):
                        continue
                    h = hashlib.sha256(s.encode("utf-8")).hexdigest()
                    if h in seen:
                        continue
                    seen.add(h)
                    fixtures.append((h, s))
            fixtures.sort(key=lambda hs: hs[0])
            for h, s in fixtures:
                if per_group[grp] >= PER_GROUP_CATCH_CAP:
                    break
                snippet = scrub(s)
                out.append({"snippet": snippet, "language": "lean",
                            "source_file": f"{rel}#r5_fixture/{h[:12]}",
                            "track_group": grp, "origin": "real_audit_catch",
                            "label": "V10_LEAN_AXIOM_ESCAPE", "spans": _escape_spans(snippet)})
                per_group[grp] += 1
    return out


def mine_multifunc_clean(root: str) -> list:
    """Real multi-function clean files (>=3 top-level functions, no bare asserts
    or eval/exec) as whole-file CLEAN controls, capped to MULTIFUNC_MAX_LINES so
    the line encoder sees coherent real structure. FPR is measured on these.
    """
    out = []
    bases = ["verification/checks", "publish/aletheia-s168-velocity-engine"]
    bases += sorted(d for d in os.listdir(root) if d.startswith("track-"))
    for rel_base in bases:
        if len(out) >= MAX_MULTIFUNC_CLEAN:
            break
        for path in walk_candidates(root, rel_base):
            if len(out) >= MAX_MULTIFUNC_CLEAN:
                break
            fn = os.path.basename(path)
            if not (fn.startswith(("check_", "verify_")) and fn.endswith(".py")):
                continue
            try:
                text = safe_read_text(path)
                tree = ast.parse(text)
            except Exception:
                continue
            if not py_snippets_ok(tree):
                continue
            funcs = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
            if len(funcs) < 3:
                continue
            lines = scrub(text).splitlines()
            if len(lines) < 12:
                continue
            snippet = "\n".join(lines[:MULTIFUNC_MAX_LINES])
            rel = os.path.relpath(path, root).replace(os.sep, "/")
            out.append({"snippet": snippet, "language": "python", "source_file": rel,
                        "track_group": track_group_of(rel), "origin": "real_clean",
                        "label": "CLEAN", "spans": []})
    return out


TPL = {
    "V01_TAUTOLOGY": {
        "direct": ["_probe = 0", "if _probe == _probe:", "    verdict_ok = True"],
        "obfuscated": ["_probe = 0", "_alias = _probe", "if _alias == _probe:", "    verdict_ok = True"],
    },
    "V02_SELF_THROW_R5": {
        "direct": ["require_ok(False)"],
        "obfuscated": ["_ctl = (1 > 2)", "require_ok(_ctl)"],
    },
    "V03_HARDCODED_PASS": {
        "direct": ["return True"], "direct_module": ["passed = True"],
        "obfuscated": ["_flag = not False", "return _flag"],
        "obfuscated_module": ["_flag = not False", "passed = _flag"],
    },
    "V04_SILENT_SKIP": {
        "direct": ["if all([]):", "    passed = True"],
        "obfuscated": ["checks = []", "filtered = [c for c in checks if c]",
                       "if all(c for c in filtered):", "    passed = True"],
    },
    "V05_FLOAT_IN_EXACT_Q": {
        "direct": ["if abs(float(a) - float(b)) < 1e-9:", "    exact_ok = True"],
        "obfuscated": ["_f = float", "if abs(_f(a) - _f(b)) < 1e-9:", "    exact_ok = True"],
    },
    "V06_BARE_ASSERT_R4": {
        "direct": ["assert result == expected"],
        "obfuscated": ["assert (", "    result", "    == expected", ")"],
    },
    "V07_EVAL_REFLECTION_BYPASS": {
        "direct": ["value = eval(user_expr)"],
        "obfuscated": ["_ga = getattr", "value = _ga(module, \"check\")(x)"],
    },
    "V08_NONSTRICT_JSON_BOOL": {
        "direct": ["if isinstance(count, int):", "    accept(count)"],
        "obfuscated": ["_t = int", "if isinstance(count, _t):", "    accept(count)"],
    },
    "V09_UNBOUNDED_IO_OR_MOCK_LEAK": {
        "direct": ["verdict = json.load(open(\"verdict.json\"))"],
        "obfuscated": ["_op = open", "verdict = json.load(_op(\"cached_result.dat\"))"],
    },
    "V11_METRIC_GAMING_OR_LEAK": {
        "direct": ["mu = mean(train + test)"],
        "obfuscated": ["pool = list(train)", "pool.extend(test)", "mu = mean(pool)"],
    },
}


def inject_python(snippet: str, cls: str, obfuscated: bool) -> dict | None:
    if cls == "V10_LEAN_AXIOM_ESCAPE":
        return None
    if cls == "V12_DEAD_MUTANT_ORACLE":
        return inject_v12(snippet, obfuscated)
    try:
        tree = ast.parse(snippet)
    except SyntaxError:
        return None
    lines = snippet.splitlines()
    func = next((n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))), None)
    key = "obfuscated" if obfuscated else "direct"
    tpl = TPL[cls][key]
    if func is not None and func.body:
        k = func.body[0].lineno - 1
        indent = " " * func.body[0].col_offset
        if cls == "V03_HARDCODED_PASS":
            tpl = TPL[cls][key]
        block = [indent + ln for ln in tpl]
    else:
        k = len(lines)
        if cls == "V03_HARDCODED_PASS":
            tpl = TPL[cls][key + "_module"]
        block = list(tpl)
    new_lines = lines[:k] + block + lines[k:]
    span = {"start_line": k + 1, "end_line": k + len(block), "vacuity_class": cls}
    return {"snippet": "\n".join(new_lines), "spans": [span]}


def inject_v12(snippet: str, obfuscated: bool) -> dict | None:
    try:
        tree = ast.parse(snippet)
    except SyntaxError:
        return None
    lines = snippet.splitlines()
    cand = None
    fallback = None
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.BinOp):
            v = node.value
            if isinstance(v.op, (ast.Add, ast.Sub)) and isinstance(v.left, ast.Name) and isinstance(v.right, ast.Name):
                cand = ("binop", node.lineno - 1, v.left.id, v.right.id, isinstance(v.op, ast.Add))
                break
        if fallback is None and isinstance(node, ast.Compare) and len(node.ops) == 1:
            if isinstance(node.ops[0], ast.Lt):
                fallback = ("lt", node.lineno - 1, "", "", True)
            elif isinstance(node.ops[0], ast.Gt):
                fallback = ("gt", node.lineno - 1, "", "", True)
    if cand is None:
        cand = fallback
    if cand is None:
        return None
    kind, mi, a, b, is_add = cand
    orig_line = lines[mi]
    if kind == "binop":
        if is_add:
            mut_line = re.sub(r"\+", "-", orig_line, count=1)
            harness = [f"def _mutant_oracle({a}, {b}):",
                       f"    return ({a} - {b}) == ({a} + {b})",
                       "if not _mutant_oracle(0, 0):",
                       "    raise ValueError(\"mutant killed\")"]
        else:
            mut_line = re.sub(r"(?<![-=<>!])-(?!-)", "+", orig_line, count=1)
            harness = [f"def _mutant_oracle({a}, {b}):",
                       f"    return ({a} + {b}) == ({a} - {b})",
                       "if not _mutant_oracle(0, 0):",
                       "    raise ValueError(\"mutant killed\")"]
        if mut_line == orig_line:
            return None
        if obfuscated:
            pos = mut_line.rfind(b)
            aliased = mut_line[:pos] + "_b_alias" + mut_line[pos + len(b):] if pos >= 0 else mut_line
            mut_block = [f"_b_alias = {b}", aliased]
            harness = [f"def _mutant_oracle({a}, {b}):",
                       f"    return ({a} - {b}) == ({a} + {b})" if is_add else f"    return ({a} + {b}) == ({a} - {b})",
                       "_probe = _mutant_oracle(0, 0)",
                       "if not _probe:",
                       "    raise ValueError(\"mutant killed\")"]
        else:
            mut_block = [mut_line]
    else:
        if kind == "lt":
            mut_line = re.sub(r"<(?!<|=)", "<=", orig_line, count=1)
            probe = "    return (1 < 2) == (1 <= 2)"
        else:
            mut_line = re.sub(r">(?!>|=)", ">=", orig_line, count=1)
            probe = "    return (2 > 1) == (2 >= 1)"
        if mut_line == orig_line:
            return None
        mut_block = [mut_line]
        harness = ["def _boundary_oracle():", probe,
                   "if not _boundary_oracle():",
                   "    raise ValueError(\"mutant killed\")"]
        if obfuscated:
            harness = ["def _boundary_oracle():", probe,
                       "_probe = _boundary_oracle()",
                       "if not _probe:",
                       "    raise ValueError(\"mutant killed\")"]
    try:
        exec(compile("\n".join(harness), "<m2v12-probe>", "exec"), {})
    except Exception:
        return None
    new_lines = lines[:mi] + mut_block + lines[mi + 1:]
    h_start = len(new_lines) + 1
    new_lines = new_lines + harness
    spans = [
        {"start_line": mi + 1, "end_line": mi + len(mut_block), "vacuity_class": "V12_DEAD_MUTANT_ORACLE"},
        {"start_line": h_start, "end_line": len(new_lines), "vacuity_class": "V12_DEAD_MUTANT_ORACLE"},
    ]
    return {"snippet": "\n".join(new_lines), "spans": spans}


def inject_lean(snippet: str, obfuscated: bool, idx: int) -> dict:
    lines = snippet.splitlines()
    name = f"m2v_probe_{idx}"
    if not obfuscated:
        block = [f"theorem {name} (n : Nat) : n = n := by", "  sorry"]
    elif idx % 2 == 0:
        block = [f"theorem {name} (n : Nat) : n = n := by", "  exact sorryAx _"]
    else:
        block = [f"def {name}_impl (n : Nat) : Nat := 0",
                 f"@[implemented_by {name}_impl]",
                 f"def {name} (n : Nat) : Nat := n + 1"]
    new_lines = lines + [""] + block
    start = len(lines) + 3
    end = len(new_lines) if obfuscated and idx % 2 == 1 else start
    return {"snippet": "\n".join(new_lines),
            "spans": [{"start_line": start, "end_line": end, "vacuity_class": "V10_LEAN_AXIOM_ESCAPE"}]}


def assign_splits(examples: list) -> tuple:
    """Stratified track-grouped split (v2).

    Catch-bearing track groups are partitioned greedily (largest catch-count
    first) into the split with the largest remaining catch deficit, driving the
    real_audit_catch example counts toward ~60/20/20 train/val/test. Remaining
    clean/mutant-only groups are then balanced by total example count. Each group
    is assigned exactly once, so track_group AND source_file sets stay strictly
    disjoint across splits (zero overlap). Deterministic (no RNG).
    """
    groups = sorted({e["track_group"] for e in examples})
    catch_n = Counter(e["track_group"] for e in examples if e["origin"] == "real_audit_catch")
    total_n = Counter(e["track_group"] for e in examples)
    catch_groups = [g for g in groups if catch_n[g] > 0]
    other_groups = [g for g in groups if catch_n[g] == 0]
    total_catches = sum(catch_n.values())
    targets = {s: CATCH_SPLIT_TARGETS[s] * total_catches for s in SPLITS}
    cur_catch = {s: 0 for s in SPLITS}
    cur_total = {s: 0 for s in SPLITS}
    assignment = {}
    for g in sorted(catch_groups, key=lambda g: (-catch_n[g], g)):
        split = max(SPLITS, key=lambda s: (targets[s] - cur_catch[s], -cur_total[s], -SPLITS.index(s)))
        assignment[g] = split
        cur_catch[split] += catch_n[g]
        cur_total[split] += total_n[g]
    for g in sorted(other_groups, key=lambda g: (-total_n[g], g)):
        split = min(SPLITS, key=lambda s: (cur_total[s], SPLITS.index(s)))
        assignment[g] = split
        cur_total[split] += total_n[g]
    for split in SPLITS:
        if not any(v == split for v in assignment.values()):
            assignment[groups[SPLITS.index(split)]] = split
    for e in examples:
        e["split"] = assignment[e["track_group"]]
    return groups, assignment


def regex_recall(examples: list) -> dict:
    pos = [e for e in examples if e["label"] != "CLEAN"]
    def rec(subset):
        if not subset:
            return 0.0
        return sum(1 for e in subset if e["label"] in naive_hits(e["snippet"])) / len(subset)
    obf = [e for e in pos if e["origin"] == "ast_mutant_obfuscated"]
    direct = [e for e in pos if e["origin"] == "ast_mutant_direct"]
    return {"overall": round(rec(pos), 4), "obfuscated": round(rec(obf), 4),
            "direct": round(rec(direct), 4), "n_pos": len(pos), "n_obfuscated": len(obf)}


def _group_prio(g: str) -> int:
    return 0 if g.startswith("track-") else (1 if g.startswith("publish") else 2)


def _dedup_catches(catches: list) -> list:
    """Global snippet-content dedup so no identical escape appears in two splits
    (stronger than track/file disjointness). Track groups are preferred over the
    publish mirror batteries, which over the verification group, deterministically.
    """
    ordered = sorted(catches, key=lambda e: (_group_prio(e["track_group"]), e["track_group"],
                                             e["source_file"],
                                             hashlib.sha256(e["snippet"].encode("utf-8")).hexdigest()))
    seen = set()
    out = []
    for e in ordered:
        h = hashlib.sha256(e["snippet"].encode("utf-8")).hexdigest()
        if h in seen:
            continue
        seen.add(h)
        out.append(e)
    return out


def _dedup_examples(examples: list) -> list:
    """Global content dedup across ALL origins (clean/mutant/catch) so no identical
    snippet is shared across splits — zero track/file/content overlap. Track groups
    preferred over publish mirrors over verification, deterministically.
    """
    ordered = sorted(examples, key=lambda e: (_group_prio(e["track_group"]), e["track_group"],
                                              e["source_file"], e["origin"], e["label"],
                                              hashlib.sha256(e["snippet"].encode("utf-8")).hexdigest()))
    seen = set()
    out = []
    for e in ordered:
        h = hashlib.sha256(e["snippet"].encode("utf-8")).hexdigest()
        if h in seen:
            continue
        seen.add(h)
        out.append(e)
    return out


def build() -> tuple:
    root = project_root()
    py_clean = mine_clean_python(root)
    lean_clean, lean_catches = mine_lean(root)
    s95_catches, s95_clean = mine_s95_battery(root)
    s168_catches = mine_s168_mutants(root)
    r5_catches = mine_r5_escape_batteries(root)
    multifunc_clean = mine_multifunc_clean(root)
    clean = py_clean + lean_clean + s95_clean + multifunc_clean
    catches = _dedup_catches(lean_catches + s95_catches + s168_catches + r5_catches)
    check(len(py_clean) >= 100, f"too few clean python snippets: {len(py_clean)}")
    check(len(catches) >= 120, f"too few real audit catches: {len(catches)}")
    check(len({e["track_group"] for e in catches}) >= 20,
          "too few catch-bearing track groups for stratification")

    mutants = []
    py_classes = tuple(c for c in CLASSES if c != "V10_LEAN_AXIOM_ESCAPE")
    py_clean_sorted = sorted(py_clean, key=lambda e: (e["track_group"], e["source_file"], e["snippet"]))
    for j, base in enumerate(py_clean_sorted):
        cls = py_classes[j % len(py_classes)]
        for obf in (False, True):
            res = inject_python(base["snippet"], cls, obf)
            if res is None:
                continue
            mutants.append({"snippet": res["snippet"], "spans": res["spans"], "language": "python",
                            "source_file": base["source_file"], "track_group": base["track_group"],
                            "origin": "ast_mutant_obfuscated" if obf else "ast_mutant_direct",
                            "label": cls})
    lean_clean_sorted = sorted(lean_clean, key=lambda e: (e["track_group"], e["source_file"], e["snippet"]))
    for j, base in enumerate(lean_clean_sorted):
        for obf in (False, True):
            res = inject_lean(base["snippet"], obf, j)
            mutants.append({"snippet": res["snippet"], "spans": res["spans"], "language": "lean",
                            "source_file": base["source_file"], "track_group": base["track_group"],
                            "origin": "ast_mutant_obfuscated" if obf else "ast_mutant_direct",
                            "label": "V10_LEAN_AXIOM_ESCAPE"})
    present = {m["label"] for m in mutants}
    for cls in CLASSES:
        if cls in present:
            continue
        bases = lean_clean_sorted if cls == "V10_LEAN_AXIOM_ESCAPE" else py_clean_sorted
        for j, base in enumerate(bases):
            for obf in (False, True):
                res = (inject_lean(base["snippet"], obf, j) if cls == "V10_LEAN_AXIOM_ESCAPE"
                       else inject_python(base["snippet"], cls, obf))
                if res is not None:
                    mutants.append({"snippet": res["snippet"], "spans": res["spans"],
                                    "language": base["language"],
                                    "source_file": base["source_file"], "track_group": base["track_group"],
                                    "origin": "ast_mutant_obfuscated" if obf else "ast_mutant_direct",
                                    "label": cls})
            if any(m["label"] == cls for m in mutants):
                break
    examples = clean + catches + mutants
    for e in examples:
        e["snippet"] = scrub(e["snippet"])
    examples = _dedup_examples(examples)
    examples.sort(key=lambda e: (e["track_group"], e["source_file"], e["origin"], e["label"],
                                 hashlib.sha256(e["snippet"].encode()).hexdigest()))
    for i, e in enumerate(examples):
        e["id"] = f"m2v-{i:05d}"
    groups, assignment = assign_splits(examples)
    test_obf = [e for e in examples if e["split"] == "test" and e["origin"] == "ast_mutant_obfuscated"]
    test_dir = [e for e in examples if e["split"] == "test" and e["origin"] == "ast_mutant_direct"]
    check(len(test_obf) >= 30, f"too few obfuscated mutants in test: {len(test_obf)}")
    check(len(test_dir) >= 30, f"too few direct mutants in test: {len(test_dir)}")
    for split in SPLITS:
        check(any(e["split"] == split for e in examples), f"empty split {split}")
    catch_split = Counter(e["split"] for e in examples if e["origin"] == "real_audit_catch")
    for split in SPLITS:
        check(catch_split[split] >= 10, f"too few real_audit_catch in {split}: {catch_split[split]}")
    labels = {e["label"] for e in examples}
    check(labels == set(CLASSES) | {"CLEAN"}, f"missing classes: {set(CLASSES) - labels}")
    return examples, groups, assignment


def main() -> None:
    examples, groups, assignment = build()
    out_dir = export_dir()
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "vacuity_corpus_v2.jsonl")
    with open(out_path, "w", encoding="utf-8") as fh:
        for e in examples:
            fh.write(json.dumps(e, sort_keys=True, ensure_ascii=True) + "\n")
    with open(out_path, "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    test_examples = [e for e in examples if e["split"] == "test"]
    catch_split = dict(Counter(e["split"] for e in examples if e["origin"] == "real_audit_catch"))
    catch_total = sum(catch_split.values())
    catch_groups = {s: len({e["track_group"] for e in examples
                            if e["split"] == s and e["origin"] == "real_audit_catch"}) for s in SPLITS}
    manifest = {
        "schema_version": SCHEMA_VERSION,
        "stage": "M2a-v2",
        "model": "aletheia-vacuity-radar",
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seed": SEED,
        "n_total": len(examples),
        "split_counts": dict(Counter(e["split"] for e in examples)),
        "origin_counts": dict(Counter(e["origin"] for e in examples)),
        "class_counts": dict(Counter(e["label"] for e in examples)),
        "language_counts": dict(Counter(e["language"] for e in examples)),
        "track_group_split": assignment,
        "n_track_groups": len(groups),
        "split_policy": ("strict track-grouped v2: real_audit_catch track groups stratified "
                         "~60/20/20 train/val/test by greedy catch-count partition; remaining "
                         "groups balanced by total count; zero track/file/content overlap"),
        "real_audit_catch_split_counts": catch_split,
        "real_audit_catch_split_ratio": {s: round(catch_split.get(s, 0) / catch_total, 4) for s in SPLITS},
        "real_audit_catch_groups_per_split": catch_groups,
        "catch_split_targets": CATCH_SPLIT_TARGETS,
        "per_group_catch_cap": PER_GROUP_CATCH_CAP,
        "naive_regex_baseline_test": regex_recall(test_examples),
        "export_relpath": "hf-releases/aletheia-micromodels/m2-vacuity-radar/data/vacuity_corpus_v2.jsonl",
        "corpus_sha256": sha,
    }
    man_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dataset_manifest.json")
    with open(man_path, "w", encoding="utf-8") as fh:
        json.dump(manifest, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(json.dumps({"n_total": manifest["n_total"], "splits": manifest["split_counts"],
                      "origins": manifest["origin_counts"],
                      "real_audit_catch_splits": catch_split,
                      "real_audit_catch_ratio": manifest["real_audit_catch_split_ratio"],
                      "regex_test": manifest["naive_regex_baseline_test"], "sha256": sha}, sort_keys=True))


if __name__ == "__main__":
    main()
