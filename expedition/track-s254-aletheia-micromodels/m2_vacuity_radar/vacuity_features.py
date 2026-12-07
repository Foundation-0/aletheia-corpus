#!/usr/bin/env python3
"""Shared structural + lexical feature extraction for M2 aletheia-vacuity-radar.

Stdlib + NumPy only (no torch), isolated-mode clean (python3 -I -B / -I -O -B /
-I -B -W error), zero bare asserts, CPU-only. Produces renaming-invariant
per-line structural descriptors (alias dataflow, identifier-equality, reflection,
float-in-exact-Q, empty-iterator, exception-flow, Lean tactic/escape headers) plus
code-token / char-trigram tokenization for the hybrid line-span encoder. All
vocabularies are fit by the caller strictly on the train split.
"""
from __future__ import annotations

import ast
import re
from collections import Counter

import numpy as np

# Fixed per-line structural descriptor schema (renaming-invariant roles).
LINE_FEATURES = (
    "has_assign", "has_compare_eq", "has_compare_lt_gt", "has_call", "has_if",
    "has_return", "has_assert", "has_except", "has_raise", "has_for", "has_while",
    "has_import", "alias_def_name", "alias_def_builtin", "alias_use",
    "tautology_eq", "reflection_call", "float_call", "float_in_exact_ctx",
    "empty_all", "silent_skip", "self_throw", "hardcoded_pass", "isinstance_int",
    "io_open", "metric_leak", "bare_assert_eq", "nonstrict_bool", "lean_sorry",
    "lean_axiom", "lean_implemented_by", "lean_meta", "lean_set_option_debug",
    "lean_partial_def", "lean_import_noninit", "lean_tactic_header", "comment_line",
    "string_heavy", "indent_depth", "line_len", "n_identifiers", "n_numbers",
    "n_operators", "has_dead_oracle", "dead_oracle_tautology", "require_ok_call",
    "verdict_assign", "json_bool_literal",
)
STRUCT_DIM = len(LINE_FEATURES)
FI = {name: i for i, name in enumerate(LINE_FEATURES)}

BUILTIN_ALIASES = {"float", "int", "getattr", "open", "eval", "exec", "list", "str",
                   "setattr", "__import__", "vars", "globals", "locals", "compile"}
REFLECTION = {"getattr", "eval", "exec", "__import__", "setattr", "compile", "vars",
              "globals", "locals", "importlib", "__subclasses__", "__globals__"}
EXACT_CTX = re.compile(r"\b(exact_ok|exact|Qi|Q0|Fraction|rat|numerator|denominator|"
                       r"verify|certif|oracle|require_ok)\b")
LEAN_SORRY = re.compile(r"\b(sorry|sorryAx|admit|mkSorry|ofReduceBool|trustCompiler)\b")
LEAN_AXIOM = re.compile(r"(^|\s)axiom\s|\bunsafe\b|native_decide|\bpartial\s+def\b")
LEAN_IMPL = re.compile(r"@\[(implemented_by|extern|csimp)")
LEAN_META = re.compile(r"(^|\s)(macro|syntax|elab_rules|elab)\b|#eval|#reduce|run_cmd")
LEAN_SODO = re.compile(r"set_option\s+debug\.(skipKernelTC|proofAsSorry|byAsSorry)")
LEAN_IMPORT = re.compile(r"^import\s+(Mathlib|Lean)\b")
LEAN_HEADER = re.compile(r"\b(theorem|lemma|def|example|instance|abbrev)\b.*:=\s*by|"
                         r"\b(theorem|lemma|def|example|instance|abbrev)\b")
TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*|\d+\.?\d*|==|!=|<=|>=|:=|->|@\[|[^\sA-Za-z_0-9]")
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
NUM_RE = re.compile(r"\d+\.?\d*")
OP_RE = re.compile(r"==|!=|<=|>=|:=|->|[+\-*/%=<>!&|^~@]")
DEAD_ORACLE = re.compile(r"_mutant_oracle|_boundary_oracle|__m2v_dead_mutant_marker__")
DEAD_TAUTO = re.compile(r"\((\w+)\s*-\s*(\w+)\)\s*==\s*\(\1\s*\+\s*\2\)|"
                        r"\((\w+)\s*\+\s*(\w+)\)\s*==\s*\(\3\s*-\s*\4\)|"
                        r"\(1\s*<\s*2\)\s*==\s*\(1\s*<=\s*2\)|\(2\s*>\s*1\)\s*==\s*\(2\s*>=\s*1\)")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def tokenize_line(line: str) -> list:
    return TOKEN_RE.findall(line)


def char_trigrams(line: str) -> list:
    s = " " + line.strip() + " "
    return [s[i:i + 3] for i in range(len(s) - 2)]


def _resolve(name: str, alias: dict) -> str:
    seen = set()
    cur = name
    while cur in alias and cur not in seen:
        seen.add(cur)
        cur = alias[cur]
    return cur


def _is_const_false_compare(node: ast.Compare) -> bool:
    try:
        left = ast.literal_eval(node.left)
        vals = [ast.literal_eval(c) for c in node.comparators]
    except (ValueError, SyntaxError, TypeError):
        return False
    cur = left
    for op, val in zip(node.ops, vals):
        if isinstance(op, ast.Gt):
            ok = cur > val
        elif isinstance(op, ast.Lt):
            ok = cur < val
        elif isinstance(op, ast.GtE):
            ok = cur >= val
        elif isinstance(op, ast.LtE):
            ok = cur <= val
        elif isinstance(op, ast.Eq):
            ok = cur == val
        elif isinstance(op, ast.NotEq):
            ok = cur != val
        else:
            return False
        if not ok:
            return True
        cur = val
    return False


def _empty(n: int) -> np.ndarray:
    return np.zeros((n, STRUCT_DIM), dtype=np.float32)


def python_line_features(snippet: str) -> np.ndarray:
    lines = snippet.splitlines()
    n = len(lines)
    out = _empty(n)
    try:
        tree = ast.parse(snippet)
    except SyntaxError:
        tree = None
    exact_ctx = bool(EXACT_CTX.search(snippet))
    alias: dict = {}
    line_nodes: dict = {}
    if tree is not None:
        for node in ast.walk(tree):
            ln = getattr(node, "lineno", None)
            if ln is None:
                continue
            end = getattr(node, "end_lineno", ln) or ln
            for l in range(ln, end + 1):
                line_nodes.setdefault(l, []).append(node)
    for i, raw in enumerate(lines):
        ln = i + 1
        f = out[i]
        stripped = raw.strip()
        indent = (len(raw) - len(raw.lstrip())) / 8.0
        f[FI["indent_depth"]] = min(indent, 1.0)
        f[FI["line_len"]] = min(len(raw) / 120.0, 1.0)
        idents = IDENT_RE.findall(raw)
        f[FI["n_identifiers"]] = min(len(idents) / 12.0, 1.0)
        f[FI["n_numbers"]] = min(len(NUM_RE.findall(raw)) / 6.0, 1.0)
        f[FI["n_operators"]] = min(len(OP_RE.findall(raw)) / 10.0, 1.0)
        if stripped.startswith("#"):
            f[FI["comment_line"]] = 1.0
        if stripped.startswith(('"""', "'''")) or stripped.count('"') >= 4:
            f[FI["string_heavy"]] = 1.0
        nodes = line_nodes.get(ln, [])
        used_alias = False
        for node in nodes:
            if isinstance(node, ast.Assign):
                f[FI["has_assign"]] = 1.0
                tgt = node.targets[0] if node.targets else None
                if isinstance(tgt, ast.Name):
                    v = node.value
                    if isinstance(v, ast.Name):
                        alias[tgt.id] = _resolve(v.id, alias)
                        f[FI["alias_def_name"]] = 1.0
                    elif isinstance(v, ast.Constant) and v.value in (True, False):
                        alias[tgt.id] = "__const_true__" if v.value else "__const_false__"
                    elif isinstance(v, ast.UnaryOp) and isinstance(v.op, ast.Not):
                        alias[tgt.id] = "__const_true__"
                    elif isinstance(v, ast.Compare) and _is_const_false_compare(v):
                        alias[tgt.id] = "__const_false__"
                    if isinstance(v, ast.Name) and v.id in BUILTIN_ALIASES:
                        alias[tgt.id] = v.id
                        f[FI["alias_def_builtin"]] = 1.0
                    if tgt.id in ("verdict_ok", "exact_ok", "passed", "ok", "accept"):
                        f[FI["verdict_assign"]] = 1.0
            if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
                f[FI["has_assign"]] = 1.0
            if isinstance(node, ast.Compare):
                if any(isinstance(o, ast.Eq) for o in node.ops):
                    f[FI["has_compare_eq"]] = 1.0
                    if isinstance(node.left, ast.Name) and len(node.comparators) == 1 and \
                            isinstance(node.comparators[0], ast.Name):
                        l = _resolve(node.left.id, alias)
                        r = _resolve(node.comparators[0].id, alias)
                        if l == r:
                            f[FI["tautology_eq"]] = 1.0
                if any(isinstance(o, (ast.Lt, ast.Gt, ast.LtE, ast.GtE)) for o in node.ops):
                    f[FI["has_compare_lt_gt"]] = 1.0
            if isinstance(node, ast.Call):
                f[FI["has_call"]] = 1.0
                fn = node.func
                fname = fn.id if isinstance(fn, ast.Name) else (
                    fn.attr if isinstance(fn, ast.Attribute) else "")
                resolved = _resolve(fname, alias) if isinstance(fn, ast.Name) else fname
                if resolved in REFLECTION or fname in REFLECTION:
                    f[FI["reflection_call"]] = 1.0
                if resolved == "float" or fname == "float":
                    f[FI["float_call"]] = 1.0
                    if exact_ctx:
                        f[FI["float_in_exact_ctx"]] = 1.0
                if resolved == "open" or fname == "open":
                    f[FI["io_open"]] = 1.0
                if fname == "require_ok":
                    f[FI["require_ok_call"]] = 1.0
                    if node.args and isinstance(node.args[0], ast.Constant) and node.args[0].value is False:
                        f[FI["self_throw"]] = 1.0
                    if node.args and isinstance(node.args[0], ast.Name):
                        src = _resolve(node.args[0].id, alias)
                        if src == "__const_false__":
                            f[FI["self_throw"]] = 1.0
                if fname == "isinstance" and len(node.args) == 2:
                    a1 = node.args[1]
                    tname = a1.id if isinstance(a1, ast.Name) else ""
                    if _resolve(tname, alias) == "int" or tname == "int":
                        f[FI["isinstance_int"]] = 1.0
                if fname == "all" and node.args:
                    a0 = node.args[0]
                    if isinstance(a0, ast.List) and not a0.elts:
                        f[FI["empty_all"]] = 1.0
                    if isinstance(a0, ast.GeneratorExp):
                        f[FI["empty_all"]] = max(f[FI["empty_all"]], 0.5)
                if fname in ("getattr",) and isinstance(fn, ast.Name) and fn.id in alias:
                    used_alias = True
            if isinstance(node, ast.If):
                f[FI["has_if"]] = 1.0
            if isinstance(node, ast.Return):
                f[FI["has_return"]] = 1.0
                v = node.value
                if isinstance(v, ast.Constant) and v.value is True:
                    f[FI["hardcoded_pass"]] = 1.0
                if isinstance(v, ast.Name) and _resolve(v.id, alias) == "__const_true__":
                    f[FI["hardcoded_pass"]] = 1.0
            if isinstance(node, ast.Assert):
                f[FI["has_assert"]] = 1.0
                if isinstance(node.test, ast.Compare):
                    f[FI["bare_assert_eq"]] = 1.0
            if isinstance(node, ast.ExceptHandler):
                f[FI["has_except"]] = 1.0
                body = node.body
                if body and isinstance(body[0], ast.Pass):
                    f[FI["silent_skip"]] = 1.0
                if body and isinstance(body[0], ast.Continue):
                    f[FI["silent_skip"]] = 1.0
            if isinstance(node, ast.Raise):
                f[FI["has_raise"]] = 1.0
            if isinstance(node, (ast.For, ast.AsyncFor)):
                f[FI["has_for"]] = 1.0
            if isinstance(node, ast.While):
                f[FI["has_while"]] = 1.0
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                f[FI["has_import"]] = 1.0
            if isinstance(node, ast.Name) and node.id in alias:
                used_alias = True
        if used_alias:
            f[FI["alias_use"]] = 1.0
        low = stripped
        if DEAD_ORACLE.search(low):
            f[FI["has_dead_oracle"]] = 1.0
        if DEAD_TAUTO.search(low):
            f[FI["dead_oracle_tautology"]] = 1.0
        if re.search(r"\bpassed\s*=\s*True\b|\"status\"\s*:\s*\"PASS\"", low):
            f[FI["hardcoded_pass"]] = 1.0
            f[FI["json_bool_literal"]] = 1.0
        if re.search(r"True\s*==\s*1|allow_nan\s*=\s*True|verdict\.json", low):
            f[FI["nonstrict_bool"]] = 1.0
        if re.search(r"\btrain\b", low) and re.search(r"\btest\b", low):
            f[FI["metric_leak"]] = 1.0
        if re.search(r"\.extend\(\s*test|pool\.extend|mean\(pool\)|mean\(train", low):
            f[FI["metric_leak"]] = 1.0
        if re.search(r"raise\s+ValueError", low):
            f[FI["self_throw"]] = max(f[FI["self_throw"]], 0.5)
        if "checks = []" in low or re.search(r"=\s*\[\s*\]", low):
            f[FI["empty_all"]] = max(f[FI["empty_all"]], 0.3)
    return out


def lean_line_features(snippet: str) -> np.ndarray:
    lines = snippet.splitlines()
    n = len(lines)
    out = _empty(n)
    in_block_comment = False
    for i, raw in enumerate(lines):
        f = out[i]
        stripped = raw.strip()
        f[FI["indent_depth"]] = min((len(raw) - len(raw.lstrip())) / 8.0, 1.0)
        f[FI["line_len"]] = min(len(raw) / 120.0, 1.0)
        idents = IDENT_RE.findall(raw)
        f[FI["n_identifiers"]] = min(len(idents) / 12.0, 1.0)
        f[FI["n_numbers"]] = min(len(NUM_RE.findall(raw)) / 6.0, 1.0)
        f[FI["n_operators"]] = min(len(OP_RE.findall(raw)) / 10.0, 1.0)
        code = raw
        if in_block_comment:
            f[FI["comment_line"]] = 1.0
            if "-/" in raw:
                in_block_comment = False
                code = raw.split("-/", 1)[1]
            else:
                code = ""
        if "/-" in code:
            f[FI["comment_line"]] = 1.0
            if "-/" not in code.split("/-", 1)[1]:
                in_block_comment = True
            code = re.sub(r"/-.*?-/", "", code)
        if "--" in code:
            code = code.split("--", 1)[0]
            f[FI["comment_line"]] = max(f[FI["comment_line"]], 0.5)
        if LEAN_SORRY.search(code):
            f[FI["lean_sorry"]] = 1.0
        if LEAN_AXIOM.search(code):
            f[FI["lean_axiom"]] = 1.0
        if LEAN_IMPL.search(code):
            f[FI["lean_implemented_by"]] = 1.0
        if LEAN_META.search(code):
            f[FI["lean_meta"]] = 1.0
        if LEAN_SODO.search(code):
            f[FI["lean_set_option_debug"]] = 1.0
        if re.search(r"^partial\s+def\b", code.strip()):
            f[FI["lean_partial_def"]] = 1.0
        if LEAN_IMPORT.search(code.strip()):
            f[FI["lean_import_noninit"]] = 1.0
        if LEAN_HEADER.search(code):
            f[FI["lean_tactic_header"]] = 1.0
        if ":= by" in code or ":=by" in code:
            f[FI["lean_tactic_header"]] = 1.0
        if DEAD_ORACLE.search(code):
            f[FI["has_dead_oracle"]] = 1.0
    return out


def line_features(snippet: str, language: str) -> np.ndarray:
    if language == "lean":
        return lean_line_features(snippet)
    return python_line_features(snippet)


AST_NODE_TYPES = (
    "FunctionDef", "AsyncFunctionDef", "ClassDef", "Return", "Assign", "AnnAssign",
    "AugAssign", "For", "While", "If", "With", "Raise", "Try", "ExceptHandler",
    "Assert", "Import", "ImportFrom", "Call", "Compare", "BinOp", "BoolOp",
    "UnaryOp", "Lambda", "ListComp", "GeneratorExp", "Dict", "List", "Tuple",
    "Subscript", "Attribute", "Name", "Constant", "Pass", "Break", "Continue",
)


def snippet_struct_vector(snippet: str, language: str, lf: np.ndarray | None = None) -> np.ndarray:
    if lf is None:
        lf = line_features(snippet, language)
    n = max(len(lf), 1)
    mean = lf.mean(axis=0)
    mx = lf.max(axis=0)
    summ = np.clip(lf.sum(axis=0) / 8.0, 0.0, 1.0)
    hist = np.zeros(len(AST_NODE_TYPES), dtype=np.float32)
    if language == "python":
        try:
            tree = ast.parse(snippet)
            c = Counter(type(nd).__name__ for nd in ast.walk(tree))
            for j, t in enumerate(AST_NODE_TYPES):
                hist[j] = min(c.get(t, 0) / 10.0, 1.0)
        except SyntaxError:
            pass
    extra = np.array([
        min(n / 40.0, 1.0),
        min(len(snippet) / 2000.0, 1.0),
        1.0 if language == "lean" else 0.0,
        float(bool(EXACT_CTX.search(snippet))),
    ], dtype=np.float32)
    return np.concatenate([mean, mx, summ, hist, extra]).astype(np.float32)


STRUCT_VEC_DIM = STRUCT_DIM * 3 + len(AST_NODE_TYPES) + 4


def naive_line_hits(snippet: str, patterns: dict) -> list:
    """Per-line naive keyword/regex suspect scores (B0 localization baseline)."""
    scores = []
    for line in snippet.splitlines():
        hit = 0.0
        for rx in patterns.values():
            if rx.search(line):
                hit = 1.0
                break
        scores.append(hit)
    return scores
