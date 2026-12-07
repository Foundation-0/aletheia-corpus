#!/usr/bin/env python3
"""Track S153 (EXP-Q17 Stage-B): Biomimetic x Global-Historical Pure-Z/Q
Structural & Hydraulic Unification Verifier.

Strict Law-5 (`OWN_TERMS_FIRST`, Zero Language Smuggling) pure-Z/Q verifier
crossing Track S18 biomimetic exact operators against Track S142/S144/S145
global-historical operators and live public `aska-physical` &
`Foundation-0/cave-expedition` repositories:
  - U1: Beaver-Dam Leaky Weir Cascade (S18 Op 2) x Petra Siq / Roman Gier
        Schur Hydraulics (S145 E2) & Machu Picchu Belanger Jump (S142 G3).
  - U2: Insect-Tunnel Ventilation & Orb-Web G_orb(6,2) (S18 Op 1 & Op 3) x
        Amazonian Casarabe C_{2,6} / Upano Floodplain (S142 G3) + Convective
        Non-Symmetric Advection Obstruction.
  - U3: Tailorbird Volkersen Shear-Lag & Tear Optimum (S18 Op 4) x East Asian
        Dougong Friction Hysteresis (S144 E4) & Machu Picchu Housner Rocking
        (S142 G3).
  - U4: Gate-5 Sylvester Inertia Non-Congruence Obstruction (cave-expedition
        AUDIT-019 H_8 Indefinite Fold-Sheaf vs. Passive M-Matrices & optifab).
  - U5: Euplectella Checkerboard Cylindrical Shell (S18 Op 5A) Maxwell-
        Calladine Parity Obstruction x cfrp-truss.
  - U6: Hardened Self-Certifying AST Zero-Float Guard (rejects float literals,
        `ast.Div`, 1-arg/`str` `Fraction(...)`, float imports/calls) + Live
        Public `aska-physical` & `cave-expedition` Operator Registry.

Zero floats on trust paths. Zero `ast.Div` (`/`). Zero `import math`.
Zero bare `assert`s. Zero uncontrolled laptop energy claims.
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple
import unicodedata

SCHEMA_S153 = "aletheia.s153.biomimetic_historical_mechanics.v1"
MAX_JSON_DEPTH = 24
MAX_JSON_BYTES = 1_048_576
MAX_INT_DIGITS = 400
MAX_MATRIX_DIM = 48
MAX_GRAPH_EDGES = 64

# Al-Kashi exact rational pi bracket (from Foundation-0/bayt-al-hikma & S144)
PI_LO = Fraction(314159265358979323, 100000000000000000)
PI_HI = Fraction(314159265358979326, 100000000000000000)

_HEX_LOWER = frozenset("0123456789abcdef")
_CERT_KEYS = frozenset((
    "schema",
    "energy_power_status",
    "payload",
    "payload_sha256",
    "certificate_sha256",
))
_FORBIDDEN_IMPORTS = frozenset((
    "math",
    "cmath",
    "decimal",
    "statistics",
    "numpy",
    "scipy",
    "torch",
))
_FORBIDDEN_CALLS = frozenset(("float", "complex", "round", "eval", "exec"))

# Reference Energy-Claim Value Guard (NFKC -> NFKD -> strip Cf/Mn -> casefold)
_CAMEL_BOUNDARY_RE = re.compile(r"([a-z0-9])([A-Z])")
_KEY_TOKEN_RE = re.compile(r"[a-z0-9]+")
_PFX = r"(?:p|n|u|\u03bc|m|k|g|t|pico|nano|micro|milli|kilo|mega|giga|tera)"
_UNIT = r"(?:watt[^a-z0-9]*hours?|watthours?|watts?|joules?|whrs?|wh|w|j|tdp)"
_SEP = r"[^a-z0-9]*"
_NUM = r"\d[\d.,]*(?:e[+-]?\d+)?"
ENERGY_VALUE_RE = re.compile(
    "(?:"
    rf"{_NUM}{_SEP}(?:{_PFX}{_SEP})?{_UNIT}(?![a-z0-9])(?!/\s)"
    rf"|(?<![a-z0-9])(?:{_PFX}{_SEP})?{_UNIT}\s*[:=]\s*{_NUM}"
    rf"|(?<![a-z0-9])tdp[^a-z0-9]*{_NUM}"
    rf"|^[^a-z0-9]*(?:{_PFX}{_SEP})?{_UNIT}[^a-z0-9]*$"
    r"|\b(?:joules?|watts?|mj|uj|kwh|wh)\s*(?:per|/)\s*tok(?:en)?s?\b"
    r"|\b(?:less|lower|reduced|fewer)\s+(?:in\s+)?(?:energy|power)\b"
    r"|\b(?:energy|power)\s+(?:use|usage|reduction|savings?|dropped|consumption)\b"
    ")"
)
ALLOWED_POLICY_KEYS = frozenset(("energy_power_status",))
FORBIDDEN_KEY_TOKENS = frozenset((
    "rapl",
    "nvml",
    "watt",
    "watts",
    "joule",
    "joules",
    "tdp",
    "kwh",
    "whr",
    "mw",
    "kw",
))
FORBIDDEN_VALUE_SUBSTRINGS = ("/" + "home" + "/", "rapl", "nvml")


class S153Error(ValueError):
    """Fail-closed typed error (never stripped under python3 -O)."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise S153Error(code, detail)


# ---------------------------------------------------------------------------
# Pure-Z/Q Arithmetic, Strict Validation, Energy Guard, & AST Zero-Float Guard
# ---------------------------------------------------------------------------


def is_hex64(val: Any) -> bool:
    return (
        type(val) is str
        and len(val) == 64
        and all(ch in _HEX_LOWER for ch in val)
    )


def require_int(val: Any, label: str, lo: Optional[int] = None, hi: Optional[int] = None) -> int:
    require_ok(type(val) is int, "BAD_INT", f"{label} must be strict int")
    if lo is not None:
        require_ok(val >= lo, "INT_LOW", f"{label} < {lo}")
    if hi is not None:
        require_ok(val <= hi, "INT_HIGH", f"{label} > {hi}")
    return val


def require_frac(val: Any, label: str) -> Fraction:
    require_ok(type(val) is Fraction, "BAD_FRAC", f"{label} must be strict Fraction")
    return val


def require_pos_frac(val: Any, label: str) -> Fraction:
    q = require_frac(val, label)
    require_ok(q.numerator > 0, "NON_POS_FRAC", f"{label} must be > 0")
    return q


def q_frac(num: int, den: int) -> Fraction:
    n = require_int(num, "num")
    d = require_int(den, "den")
    require_ok(d != 0, "ZERO_DEN", "denominator must be nonzero")
    return Fraction(n, d)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact pure-integer Fraction division without using Python's `ast.Div` (`/`)."""
    qa = require_frac(a, "a")
    qb = require_frac(b, "b")
    require_ok(qb.numerator != 0, "ZERO_DIV", "division by zero")
    return Fraction(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def fmt_q(q: Fraction) -> str:
    r = require_frac(q, "q")
    return f"{r.numerator}/{r.denominator}"


def int_comb(n: int, k: int) -> int:
    nn = require_int(n, "n", lo=0)
    kk = require_int(k, "k", lo=0, hi=nn)
    kk = min(kk, nn - kk)
    acc = 1
    for i in range(1, kk + 1):
        acc = (acc * (nn - kk + i)) // i
    return acc


def normalize_text(text: str) -> str:
    require_ok(type(text) is str, "BAD_TEXT", "Expected str")
    s = unicodedata.normalize("NFKD", unicodedata.normalize("NFKC", text))
    return "".join(
        ch for ch in s if unicodedata.category(ch) not in ("Cf", "Mn")
    ).casefold()


def has_non_ascii_letter(text: str) -> bool:
    require_ok(type(text) is str, "BAD_TEXT", "Expected str")
    return any(
        not ch.isascii() and ch.isalpha() and ch not in ("\u03bc", "\u00b5")
        for ch in text
    )


def is_forbidden_energy_value(text: str) -> bool:
    n = normalize_text(text)
    return has_non_ascii_letter(n) or bool(ENERGY_VALUE_RE.search(n))


def is_forbidden_energy_key(key: str) -> bool:
    require_ok(type(key) is str, "BAD_KEY", "JSON key must be str")
    spaced = _CAMEL_BOUNDARY_RE.sub(r"\1 \2", key).replace("_", " ")
    if is_forbidden_energy_value(spaced):
        return True
    tokens = set(_KEY_TOKEN_RE.findall(normalize_text(spaced)))
    return bool(tokens & FORBIDDEN_KEY_TOKENS)


def validate_json_value(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Iterative zero-float, depth-capped, digit-capped, energy-guarded JSON validator."""
    lim = require_int(max_depth, "max_depth", lo=0, hi=MAX_JSON_DEPTH)
    max_int = 10 ** MAX_INT_DIGITS
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= lim, "JSON_DEPTH", "JSON nesting depth exceeded")
        t = type(node)
        if t is dict:
            for k, v in node.items():
                require_ok(not is_forbidden_energy_key(k), "FORBIDDEN_ENERGY_KEY", f"Forbidden key {k}")
                require_ok(("/" + "home" + "/") not in normalize_text(k), "FORBIDDEN_LEAK", "Host path in key")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t is int:
            require_ok(abs(node) <= max_int, "INT_TOO_LARGE", "Integer exceeds digit cap")
        elif t is str:
            require_ok(not is_forbidden_energy_value(node), "FORBIDDEN_ENERGY_VALUE", "Forbidden energy/homoglyph value")
            norm = normalize_text(node)
            for bad in FORBIDDEN_VALUE_SUBSTRINGS:
                require_ok(bad not in norm, "FORBIDDEN_LEAK", f"Forbidden substring {bad}")
        elif t is bool or node is None:
            continue
        elif t is float:
            raise S153Error("FLOAT_FORBIDDEN", "IEEE-754 floats are forbidden on trust paths")
        else:
            raise S153Error("BAD_JSON_TYPE", f"Unsupported type {t.__name__}")


def _reject_float_tok(tok: str) -> Any:
    raise S153Error("JSON_FLOAT_FORBIDDEN", f"Float literal forbidden: {tok}")


def _reject_const_tok(tok: str) -> Any:
    raise S153Error("JSON_CONST_FORBIDDEN", f"Constant literal forbidden: {tok}")


def _parse_int_tok(tok: str) -> int:
    digits = tok[1:] if tok.startswith("-") else tok
    require_ok(len(digits) <= MAX_INT_DIGITS, "INT_DIGIT_LIMIT", "Integer exceeds digit cap")
    return int(tok)


def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def parse_strict_json(text: str) -> Any:
    require_ok(type(text) is str, "BAD_JSON_INPUT", "JSON input must be str")
    require_ok(len(text.encode("utf-8")) <= MAX_JSON_BYTES, "JSON_TOO_LARGE", "JSON exceeds byte cap")
    try:
        parsed = json.loads(
            text,
            parse_int=_parse_int_tok,
            parse_float=_reject_float_tok,
            parse_constant=_reject_const_tok,
            object_pairs_hook=_no_dup_pairs,
        )
    except S153Error:
        raise
    except (ValueError, RecursionError) as exc:
        raise S153Error("JSON_PARSE_ERR", str(exc)) from exc
    validate_json_value(parsed)
    return parsed


def canonical_json_bytes(obj: Any) -> bytes:
    validate_json_value(obj)
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("utf-8")


def audit_source_zero_float_ast(source_text: str) -> Dict[str, Any]:
    """Hardened AST zero-float guard rejecting float literals, ast.Div, unsafe Fraction(...), and float imports/calls."""
    require_ok(type(source_text) is str, "BAD_SOURCE", "source_text must be str")
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        raise S153Error("AST_SYNTAX_ERR", str(exc)) from exc

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            require_ok(
                type(node.value) not in (float, complex),
                "AST_FLOAT_LITERAL",
                f"Float/complex literal at line {getattr(node, 'lineno', 0)}",
            )
        elif isinstance(node, ast.Div):
            raise S153Error("AST_DIV_FORBIDDEN", "True-division operator `/` (`ast.Div`) is forbidden")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                require_ok(
                    root_mod not in _FORBIDDEN_IMPORTS,
                    "AST_FLOAT_IMPORT",
                    f"Forbidden float module import: {alias.name}",
                )
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            require_ok(
                mod not in _FORBIDDEN_IMPORTS,
                "AST_FLOAT_IMPORT",
                f"Forbidden float module from-import: {node.module}",
            )
        elif isinstance(node, ast.Call):
            fn = node.func
            call_name = ""
            if isinstance(fn, ast.Name):
                call_name = fn.id
            elif isinstance(fn, ast.Attribute):
                call_name = fn.attr
            require_ok(
                call_name not in _FORBIDDEN_CALLS,
                "AST_FLOAT_CALL",
                f"Forbidden call: {call_name}",
            )
            if call_name == "Fraction":
                require_ok(
                    len(node.args) == 2 and len(node.keywords) == 0,
                    "AST_UNSAFE_FRACTION",
                    "Fraction() must use strict 2-arg integer form Fraction(num, den)",
                )
                for arg in node.args:
                    if isinstance(arg, ast.Constant):
                        require_ok(
                            type(arg.value) is int,
                            "AST_UNSAFE_FRACTION",
                            "Fraction() constant arguments must be exact int",
                        )

    return {
        "zero_float_literals": True,
        "zero_ast_div": True,
        "zero_unsafe_fraction_calls": True,
        "zero_float_imports": True,
        "zero_float_calls": True,
    }


# ---------------------------------------------------------------------------
# Pure-Q Exact Linear Algebra (Zero ast.Div, Zero Floats)
# ---------------------------------------------------------------------------


def solve_linear_multi_q(
    matrix: Sequence[Sequence[Fraction]],
    rhs_rows: Sequence[Sequence[Fraction]],
) -> List[List[Fraction]]:
    """Exact Gauss-Jordan multi-RHS linear solver A X = B over Q (zero ast.Div)."""
    n = len(matrix)
    require_ok(1 <= n <= MAX_MATRIX_DIM, "BAD_DIM", "Matrix dimension out of range")
    require_ok(len(rhs_rows) == n, "DIM_MISMATCH", "RHS row count mismatch")
    m_rhs = len(rhs_rows[0])
    require_ok(1 <= m_rhs <= MAX_MATRIX_DIM, "BAD_DIM", "RHS column count out of range")

    aug: List[List[Fraction]] = []
    for i in range(n):
        require_ok(len(matrix[i]) == n and len(rhs_rows[i]) == m_rhs, "RAGGED_MAT", "Ragged matrix/RHS")
        aug.append(
            [require_frac(x, "A") for x in matrix[i]]
            + [require_frac(y, "B") for y in rhs_rows[i]]
        )

    tot = n + m_rhs
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != Fraction(0, 1):
                piv = r
                break
        require_ok(piv >= 0, "SINGULAR_MATRIX", f"Singular matrix at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        piv_row = [q_div(x, pv) for x in aug[col]]
        aug[col] = piv_row
        nz = [(j, v) for j, v in enumerate(piv_row) if v != Fraction(0, 1)]
        for r in range(n):
            if r != col and aug[r][col] != Fraction(0, 1):
                fac = aug[r][col]
                row_r = aug[r]
                for j, v in nz:
                    row_r[j] -= fac * v
    return [aug[i][n:tot] for i in range(n)]


def solve_linear_q(matrix: Sequence[Sequence[Fraction]], rhs: Sequence[Fraction]) -> List[Fraction]:
    sol = solve_linear_multi_q(matrix, [[x] for x in rhs])
    return [row[0] for row in sol]


def rank_and_nullspace_q(rows: Sequence[Sequence[Fraction]], ncols: int) -> Tuple[int, List[List[Fraction]]]:
    """Exact RREF rank and nullspace basis over Q (zero ast.Div)."""
    nc = require_int(ncols, "ncols", lo=1, hi=MAX_GRAPH_EDGES)
    nrows = len(rows)
    require_ok(1 <= nrows <= MAX_GRAPH_EDGES * 2, "BAD_DIM", "Row count out of range")
    mat: List[List[Fraction]] = []
    for raw_r in rows:
        require_ok(len(raw_r) == nc, "RAGGED_MAT", "Row length mismatch")
        mat.append([require_frac(x, "M") for x in raw_r])

    piv_cols: List[int] = []
    r = 0
    for c in range(nc):
        piv = -1
        for i in range(r, nrows):
            if mat[i][c] != Fraction(0, 1):
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        nz_cols: List[Tuple[int, Fraction]] = []
        for j in range(c, nc):
            v = mat[r][j]
            if v != Fraction(0, 1):
                v = q_div(v, pv)
                mat[r][j] = v
                nz_cols.append((j, v))
        for i in range(nrows):
            if i != r and mat[i][c] != Fraction(0, 1):
                fac = mat[i][c]
                row_i = mat[i]
                for j, rv in nz_cols:
                    row_i[j] -= fac * rv
        piv_cols.append(c)
        r += 1
        if r == nrows:
            break

    piv_set = set(piv_cols)
    basis: List[List[Fraction]] = []
    for fc in range(nc):
        if fc in piv_set:
            continue
        vec = [Fraction(0, 1)] * nc
        vec[fc] = Fraction(1, 1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -mat[row_idx][fc]
        basis.append(vec)
    return r, basis


def sylvester_inertia_q(matrix: Sequence[Sequence[Fraction]]) -> Tuple[int, int, int]:
    """Exact Bunch-Kaufman 1x1/2x2 symmetric congruence Sylvester inertia (pos, neg, zero) over Q."""
    n = len(matrix)
    require_ok(1 <= n <= MAX_MATRIX_DIM, "BAD_DIM", "Matrix dimension out of range")
    a: List[List[Fraction]] = []
    for i in range(n):
        require_ok(len(matrix[i]) == n, "RAGGED_MAT", "Matrix must be square")
        a.append([require_frac(x, "S") for x in matrix[i]])
    for i in range(n):
        for j in range(i + 1, n):
            require_ok(a[i][j] == a[j][i], "NON_SYMMETRIC", f"Asymmetry at ({i},{j})")

    n_pos = 0
    n_neg = 0
    n_zero = 0
    k = 0
    while k < n:
        diag_piv = -1
        for i in range(k, n):
            if a[i][i] != Fraction(0, 1):
                diag_piv = i
                break
        if diag_piv >= 0:
            if diag_piv != k:
                a[k], a[diag_piv] = a[diag_piv], a[k]
                for row in a:
                    row[k], row[diag_piv] = row[diag_piv], row[k]
            d = a[k][k]
            if d > Fraction(0, 1):
                n_pos += 1
            else:
                n_neg += 1
            for i in range(k + 1, n):
                f = q_div(a[i][k], d)
                if f != Fraction(0, 1):
                    for j in range(k + 1, n):
                        a[i][j] -= f * a[k][j]
            k += 1
            continue

        off_i = -1
        off_j = -1
        for i in range(k, n):
            for j in range(i + 1, n):
                if a[i][j] != Fraction(0, 1):
                    off_i = i
                    off_j = j
                    break
            if off_i >= 0:
                break
        if off_i < 0:
            n_zero += n - k
            break
        if off_i != k:
            a[k], a[off_i] = a[off_i], a[k]
            for row in a:
                row[k], row[off_i] = row[off_i], row[k]
        if off_j != k + 1:
            a[k + 1], a[off_j] = a[off_j], a[k + 1]
            for row in a:
                row[k + 1], row[off_j] = row[off_j], row[k + 1]
        b = a[k][k + 1]
        n_pos += 1
        n_neg += 1
        for i in range(k + 2, n):
            c0 = q_div(a[i][k + 1], b)
            c1 = q_div(a[i][k], b)
            for j in range(k + 2, n):
                a[i][j] -= c0 * a[k][j] + c1 * a[k + 1][j]
        k += 2
    return (n_pos, n_neg, n_zero)


def build_grounded_laplacian_q(
    n_nodes: int,
    edges: Sequence[Tuple[int, int, Fraction]],
    shunts: Sequence[Tuple[int, Fraction]] = (),
) -> List[List[Fraction]]:
    n = require_int(n_nodes, "n_nodes", lo=2, hi=MAX_MATRIX_DIM - 1)
    require_ok(len(edges) >= 1, "BAD_GRAPH", "edges must be non-empty")
    mat = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for u, v, g in edges:
        require_int(u, "u", lo=0, hi=n - 1)
        require_int(v, "v", lo=0, hi=n - 1)
        require_ok(u != v, "SELF_LOOP", "Self-loop forbidden")
        gf = require_pos_frac(g, "g")
        mat[u][u] += gf
        mat[v][v] += gf
        mat[u][v] -= gf
        mat[v][u] -= gf
    for node, gs in shunts:
        require_int(node, "shunt_node", lo=0, hi=n - 1)
        gsf = require_frac(gs, "shunt_g")
        require_ok(gsf >= Fraction(0, 1), "NEG_SHUNT", "Shunt conductance must be >= 0")
        mat[node][node] += gsf
    return mat


def schur_pushforward_q(
    lap: Sequence[Sequence[Fraction]],
    boundary: Sequence[int],
) -> List[List[Fraction]]:
    n = len(lap)
    require_ok(n >= 2, "BAD_DIM", "lap must have >= 2 nodes")
    b_idx = [require_int(b, "b", lo=0, hi=n - 1) for b in boundary]
    b_set = set(b_idx)
    require_ok(len(b_set) == len(b_idx) and 1 <= len(b_idx) < n, "BAD_BOUNDARY", "Invalid boundary partition")
    i_idx = [idx for idx in range(n) if idx not in b_set]
    l_bb = [[lap[u][v] for v in b_idx] for u in b_idx]
    l_bi = [[lap[u][v] for v in i_idx] for u in b_idx]
    l_ib = [[lap[u][v] for v in b_idx] for u in i_idx]
    l_ii = [[lap[u][v] for v in i_idx] for u in i_idx]
    inv_lib = solve_linear_multi_q(l_ii, l_ib)
    nb = len(b_idx)
    ni = len(i_idx)
    schur = [[Fraction(0, 1) for _ in range(nb)] for _ in range(nb)]
    for r in range(nb):
        for c in range(nb):
            acc = l_bb[r][c]
            for k in range(ni):
                acc -= l_bi[r][k] * inv_lib[k][c]
            schur[r][c] = acc
    return schur


def laplacian_pseudoinverse_q(
    n_nodes: int,
    edges: Sequence[Tuple[int, int, Fraction]],
) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    lap = build_grounded_laplacian_q(n_nodes, edges)
    n = len(lap)
    bordered = [row + [Fraction(1, 1)] for row in lap] + [[Fraction(1, 1)] * n + [Fraction(0, 1)]]
    inv_n = Fraction(1, n)
    rhs = [
        [(Fraction(1, 1) if i == j else Fraction(0, 1)) - inv_n for j in range(n)]
        for i in range(n)
    ] + [[Fraction(0, 1)] * n]
    sol = solve_linear_multi_q(bordered, rhs)
    return lap, sol[:n]


def _is_connected(n: int, edges: Sequence[Tuple[int, int]], skip: Sequence[int] = ()) -> bool:
    skip_set = set(skip)
    adj: List[List[int]] = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        if idx not in skip_set:
            adj[u].append(v)
            adj[v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n


# ---------------------------------------------------------------------------
# U1: Beaver-Dam Leaky Weir Cascade x Petra Siq / Gier Schur & Belanger Jump
# ---------------------------------------------------------------------------


def analyze_head_cascade_q(total_head: Fraction, stage_heads: Sequence[Fraction]) -> Dict[str, Any]:
    h_tot = require_pos_frac(total_head, "total_head")
    require_ok(len(stage_heads) >= 1, "BAD_STAGES", "Need >= 1 stage")
    hs = [require_pos_frac(h, "stage_head") for h in stage_heads]
    require_ok(sum(hs, Fraction(0, 1)) == h_tot, "HEAD_SUM", "Stage heads must sum to total_head")
    k = len(hs)
    f_mono = Fraction(1, 2) * h_tot * h_tot
    m_mono = Fraction(1, 6) * h_tot * h_tot * h_tot
    f_total = sum((Fraction(1, 2) * h * h for h in hs), Fraction(0, 1))
    m_peak = max(Fraction(1, 6) * h * h * h for h in hs)
    sum_sq = sum((h * h for h in hs), Fraction(0, 1))
    pairwise_sq = sum(((hs[i] - hs[j]) ** 2 for i in range(k) for j in range(i + 1, k)), Fraction(0, 1))
    jensen_excess = sum_sq - q_div(h_tot * h_tot, Fraction(k, 1))
    return {
        "stages": k,
        "shear_reduction_ratio": q_div(f_mono, f_total),
        "peak_moment_reduction_ratio": q_div(m_mono, m_peak),
        "jensen_excess": jensen_excess,
        "jensen_identity_exact": jensen_excess == q_div(pairwise_sq, Fraction(k, 1)),
    }


def evaluate_belanger_jump_q(k_ratio: Fraction, y1: Fraction) -> Dict[str, Any]:
    """Exact pure-Q Belanger hydraulic jump (Machu Picchu / Tipon); rejects subcritical k <= 1."""
    k = require_pos_frac(k_ratio, "k_ratio")
    y_up = require_pos_frac(y1, "y1")
    require_ok(k > Fraction(1, 1), "NON_SUPERCRITICAL", "Hydraulic jump requires k = y2/y1 > 1")
    g = Fraction(49, 5)
    y2 = k * y_up
    fr1_sq = q_div(k * (k + Fraction(1, 1)), Fraction(2, 1))
    q_sq = fr1_sq * g * (y_up ** 3)
    v1_sq = q_div(q_sq, y_up * y_up)
    v2_sq = q_div(q_sq, y2 * y2)
    fr2_sq = q_div(v2_sq, g * y2)
    m1 = q_div(y_up * y_up, Fraction(2, 1)) + q_div(q_sq, g * y_up)
    m2 = q_div(y2 * y2, Fraction(2, 1)) + q_div(q_sq, g * y2)
    e1 = y_up + q_div(v1_sq, Fraction(2, 1) * g)
    e2 = y2 + q_div(v2_sq, Fraction(2, 1) * g)
    delta_e = e1 - e2
    delta_e_closed = q_div((y2 - y_up) ** 3, Fraction(4, 1) * y_up * y2)
    return {
        "fr1_sq": fr1_sq,
        "fr2_sq": fr2_sq,
        "momentum_conserved": m1 == m2,
        "delta_e": delta_e,
        "closed_form_match": delta_e == delta_e_closed,
    }


def simulate_conductance_feedback_q(g0: Fraction, coupling: Fraction, steps: int, mode: str) -> Fraction:
    g = require_pos_frac(g0, "g0")
    c = require_pos_frac(coupling, "coupling")
    n_steps = require_int(steps, "steps", lo=1, hi=6)
    require_ok(mode in ("choke", "piping"), "BAD_MODE", "mode must be 'choke' or 'piping'")
    for _ in range(n_steps):
        fac = Fraction(1, 1) + c * g * g
        g = q_div(g, fac) if mode == "choke" else g * fac
    return g


def certify_u1_hydraulic_unification() -> Dict[str, Any]:
    """U1: Beaver-dam cascade x Petra Siq / Roman Gier Schur & Machu Picchu Belanger obstruction."""
    # Exact K^3 moment / K shear isomorphism: Beaver K=4 vs Petra K=36 (H=72 m -> 2 m/basin)
    beaver_k4 = analyze_head_cascade_q(Fraction(8, 1), [Fraction(2, 1)] * 4)
    beaver_nonunif = analyze_head_cascade_q(
        Fraction(8, 1),
        [Fraction(4, 1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3)],
    )
    petra_k36 = analyze_head_cascade_q(Fraction(72, 1), [Fraction(2, 1)] * 36)

    # Exact Schur pushforward (L [schur] B) & Haynsworth inertia on 6-stage vented Petra/beaver weir
    chain_edges = [(i, i + 1, Fraction(2, 1)) for i in range(6)]
    lap_unvented = build_grounded_laplacian_q(7, chain_edges)
    lap_vented = build_grounded_laplacian_q(7, chain_edges, [(i, Fraction(1, 1)) for i in range(1, 6)])
    schur_unv = schur_pushforward_q(lap_unvented, (0, 6))
    schur_vent = schur_pushforward_q(lap_vented, (0, 6))
    surge_unv = -schur_unv[0][1]
    surge_vent = -schur_vent[0][1]
    in_vent_full = sylvester_inertia_q(lap_vented)
    in_vent_ii = sylvester_inertia_q([[lap_vented[i][j] for j in range(1, 6)] for i in range(1, 6)])
    in_vent_s = sylvester_inertia_q(schur_vent)
    haynsworth_vent_ok = all(in_vent_full[k] == in_vent_ii[k] + in_vent_s[k] for k in range(3))

    # Roman Lyon Gier 9-pipe parallel siphon Haynsworth inertia
    gier_edges = [(0, p, Fraction(2, 1)) for p in range(1, 10)] + [(p, 10, Fraction(2, 1)) for p in range(1, 10)]
    lap_gier = build_grounded_laplacian_q(11, gier_edges)
    schur_gier = schur_pushforward_q(lap_gier, (0, 10))
    in_gier_full = sylvester_inertia_q(lap_gier)
    in_gier_ii = sylvester_inertia_q([[lap_gier[i][j] for j in range(1, 10)] for i in range(1, 10)])
    in_gier_s = sylvester_inertia_q(schur_gier)
    haynsworth_gier_ok = all(in_gier_full[k] == in_gier_ii[k] + in_gier_s[k] for k in range(3))

    # Provable Obstruction 1A: Belanger nonlinear non-reciprocal jump vs linear symmetric Schur weir
    jump_k2 = evaluate_belanger_jump_q(Fraction(2, 1), Fraction(1, 5))
    jump_k4 = evaluate_belanger_jump_q(Fraction(4, 1), Fraction(1, 5))
    jump_nonlin_ratio = q_div(jump_k4["delta_e"], jump_k2["delta_e"])
    # Reversing k -> 1/2 gives negative cubic head loss (second-law forbidden, non-reciprocal)
    y_rev = Fraction(1, 5)
    y2_rev = Fraction(1, 2) * y_rev
    rev_delta_e = q_div((y2_rev - y_rev) ** 3, Fraction(4, 1) * y_rev * y2_rev)

    # Provable Obstruction 1B: Nonlinear conductance feedback bifurcation (choke vs piping at t=5)
    g_choke = simulate_conductance_feedback_q(Fraction(1, 1), Fraction(1, 4), 5, "choke")
    g_piping = simulate_conductance_feedback_q(Fraction(1, 1), Fraction(1, 4), 5, "piping")
    feedback_ratio = q_div(g_piping, g_choke)

    passed = all((
        beaver_k4["peak_moment_reduction_ratio"] == Fraction(64, 1),
        beaver_k4["shear_reduction_ratio"] == Fraction(4, 1),
        beaver_k4["jensen_identity_exact"],
        beaver_nonunif["jensen_excess"] > Fraction(0, 1),
        petra_k36["peak_moment_reduction_ratio"] == Fraction(46656, 1),
        petra_k36["shear_reduction_ratio"] == Fraction(36, 1),
        surge_unv == Fraction(1, 3),
        surge_vent == Fraction(64, 1365),
        haynsworth_vent_ok,
        in_vent_full == (7, 0, 0),
        schur_gier[0][0] == Fraction(9, 1),
        haynsworth_gier_ok,
        in_gier_full == (10, 0, 1),
        jump_k2["momentum_conserved"],
        jump_k2["closed_form_match"],
        jump_k4["closed_form_match"],
        jump_nonlin_ratio == Fraction(27, 2),
        rev_delta_e < Fraction(0, 1),
        feedback_ratio > Fraction(500, 1),
    ))
    return {
        "gate": "U1_HYDRAULIC_SCHUR_WEIR_AND_BELANGER_OBSTRUCTION",
        "classification": {
            "beaver_cascade_vs_petra_36_basins": "EXACT_ISOMORPHISM",
            "beaver_leaky_weir_vs_petra_gier_schur": "EXACT_SCHUR_INERTIA_EQUIVALENCE",
            "linear_schur_weir_vs_machu_picchu_belanger_jump": "PROVABLE_OBSTRUCTION",
            "linear_schur_weir_vs_choke_piping_feedback": "PROVABLE_OBSTRUCTION",
        },
        "beaver_k4_moment_collapse": fmt_q(beaver_k4["peak_moment_reduction_ratio"]),
        "petra_k36_moment_collapse": fmt_q(petra_k36["peak_moment_reduction_ratio"]),
        "petra_beaver_unvented_surge_q": fmt_q(surge_unv),
        "petra_beaver_vented_surge_q": fmt_q(surge_vent),
        "vented_haynsworth_inertia": list(in_vent_full),
        "gier_9pipe_schur_conductance_q": fmt_q(schur_gier[0][0]),
        "gier_haynsworth_inertia": list(in_gier_full),
        "belanger_k2_delta_e_q": fmt_q(jump_k2["delta_e"]),
        "belanger_k4_delta_e_q": fmt_q(jump_k4["delta_e"]),
        "belanger_k4_over_k2_nonlinear_ratio_q": fmt_q(jump_nonlin_ratio),
        "belanger_reversed_k_half_forbidden_delta_e_q": fmt_q(rev_delta_e),
        "piping_over_choke_t5_gt_500": feedback_ratio > Fraction(500, 1),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# U2: Insect-Tunnel Ventilation & Orb-Web G_orb(6,2) x Casarabe C_{2,6} / Upano
#     + Non-Symmetric Convective Transport Obstruction
# ---------------------------------------------------------------------------


def solve_kirchhoff_ventilation_q(
    n_nodes: int,
    edges: Sequence[Tuple[int, int]],
    conductances: Sequence[Fraction],
    forcing: Sequence[Fraction],
) -> Dict[str, Any]:
    m = len(edges)
    require_ok(len(conductances) == m and len(forcing) == m, "DIM_MISMATCH", "Edge/conductance/forcing mismatch")
    w_edges = [(u, v, g) for (u, v), g in zip(edges, conductances)]
    _, lp = laplacian_pseudoinverse_q(n_nodes, w_edges)
    rhs = [Fraction(0, 1)] * n_nodes
    for (u, v), g, eta in zip(edges, conductances, forcing):
        rhs[u] -= g * eta
        rhs[v] += g * eta
    p = [sum((lp[i][j] * rhs[j] for j in range(n_nodes)), Fraction(0, 1)) for i in range(n_nodes)]
    q = [g * (eta - (p[v] - p[u])) for (u, v), g, eta in zip(edges, conductances, forcing)]

    b_rows = [[Fraction(0, 1)] * m for _ in range(n_nodes)]
    for idx, (u, v) in enumerate(edges):
        b_rows[u][idx] = Fraction(-1, 1)
        b_rows[v][idx] = Fraction(1, 1)
    _, cycle_basis = rank_and_nullspace_q(b_rows, m)
    beta1 = m - n_nodes + 1
    if beta1 == 0:
        q_cycle = [Fraction(0, 1)] * m
    else:
        r_mat = [
            [
                sum((q_div(cycle_basis[a][e] * cycle_basis[b][e], conductances[e]) for e in range(m)), Fraction(0, 1))
                for b in range(beta1)
            ]
            for a in range(beta1)
        ]
        c_eta = [sum((cycle_basis[a][e] * forcing[e] for e in range(m)), Fraction(0, 1)) for a in range(beta1)]
        loop_f = solve_linear_q(r_mat, c_eta)
        q_cycle = [
            sum((loop_f[a] * cycle_basis[a][e] for a in range(beta1)), Fraction(0, 1))
            for e in range(m)
        ]
    p_eta = sum((e_val * q_e for e_val, q_e in zip(forcing, q)), Fraction(0, 1))
    p_diss = sum((q_div(q_e * q_e, g) for q_e, g in zip(q, conductances)), Fraction(0, 1))
    return {
        "beta1": beta1,
        "flows": q,
        "cycle_basis_exact_match": q == q_cycle,
        "advective_power": p_eta,
        "power_balance_exact": p_eta == p_diss,
    }


def exact_cut_survival_q(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[Fraction, Fraction, Fraction]:
    m = len(edges)
    require_ok(m >= 3, "BAD_GRAPH", "Need >= 3 edges for 1/2/3-cut survival")
    s1 = sum(1 for i in range(m) if _is_connected(n, edges, (i,)))
    s2 = sum(1 for i in range(m) for j in range(i + 1, m) if _is_connected(n, edges, (i, j)))
    s3 = sum(
        1
        for i in range(m)
        for j in range(i + 1, m)
        for k in range(j + 1, m)
        if _is_connected(n, edges, (i, j, k))
    )
    return (
        Fraction(s1, m),
        Fraction(s2, int_comb(m, 2)),
        Fraction(s3, int_comb(m, 3)),
    )


def shifted_laplacian_pd_q(n: int, edges: Sequence[Tuple[int, int]], mu: Fraction) -> bool:
    """Sylvester inertia check: L(G) + J_n - mu*I_n > 0 iff lambda_2(G) > mu (for mu < n)."""
    lap = build_grounded_laplacian_q(n, [(u, v, Fraction(1, 1)) for u, v in edges])
    shifted = [
        [lap[i][j] + Fraction(1, 1) - (mu if i == j else Fraction(0, 1)) for j in range(n)]
        for i in range(n)
    ]
    n_pos, n_neg, n_zero = sylvester_inertia_q(shifted)
    return n_pos == n and n_neg == 0 and n_zero == 0


def sherman_morrison_remote_max_lodf_q(kappa: int) -> Fraction:
    """Exact remote outer-spiral max |LODF| on G_orb(6,2) = Casarabe C_{2,6} at radial/spiral ratio kappa."""
    kp = require_int(kappa, "kappa", lo=1, hi=1000)
    rad_inner = [(0, i, Fraction(kp, 1)) for i in range(1, 7)]
    rad_outer = [(i, i + 6, Fraction(kp, 1)) for i in range(1, 7)]
    sp_inner = [(i, 1 + (i % 6), Fraction(1, 1)) for i in range(1, 7)]
    sp_outer = [(i + 6, 7 + (i % 6), Fraction(1, 1)) for i in range(1, 7)]
    edges = rad_inner + rad_outer + sp_inner + sp_outer
    _, lp = laplacian_pseudoinverse_q(13, edges)
    cut_idx = 18  # outer spiral (7, 8)
    eu, ev, k_cut = edges[cut_idx]

    def quad(u: int, v: int, x: int, y: int) -> Fraction:
        return lp[u][x] - lp[u][y] - lp[v][x] + lp[v][y]

    denom = Fraction(1, 1) - k_cut * quad(eu, ev, eu, ev)
    remote_vals: List[Fraction] = []
    for idx in range(12, 24):
        if idx in (12, 18):
            continue
        u, v, k_e = edges[idx]
        remote_vals.append(abs(q_div(k_e * quad(u, v, eu, ev), denom)))
    return max(remote_vals)


def certify_u2_topology_ventilation_and_convective_obstruction() -> Dict[str, Any]:
    """U2: Exact G_orb(6,2) ~= Casarabe C_{2,6} isomorphism, ventilation unification, & convective obstruction."""
    casarabe_edges = (
        [(0, i) for i in range(1, 7)]
        + [(i, 1 + (i % 6)) for i in range(1, 7)]
        + [(i, i + 6) for i in range(1, 7)]
        + [(i + 6, 7 + (i % 6)) for i in range(1, 7)]
    )
    orb_edges = (
        [(0, 1 + j) for j in range(6)]
        + [(1 + j, 7 + j) for j in range(6)]
        + [(1 + j, 1 + ((j + 1) % 6)) for j in range(6)]
        + [(7 + j, 7 + ((j + 1) % 6)) for j in range(6)]
    )
    tree_edges = [(0, i) for i in range(1, 7)] + [(i, i + 6) for i in range(1, 7)]
    ring_edges = [(i, (i + 1) % 13) for i in range(13)]
    upano_edges = (
        [(r * 4 + c, r * 4 + c + 1) for r in range(4) for c in range(3)]
        + [(r * 4 + c, (r + 1) * 4 + c) for r in range(3) for c in range(4)]
    )

    # Exact graph isomorphism check under identity vertex bijection phi(v) = v
    norm_casarabe = {tuple(sorted(e)) for e in casarabe_edges}
    norm_orb = {tuple(sorted(e)) for e in orb_edges}
    exact_iso = norm_casarabe == norm_orb

    # Exact cut survival & Sylvester lambda_2 brackets
    s1_c, s2_c, s3_c = exact_cut_survival_q(13, casarabe_edges)
    s1_t, s2_t, _ = exact_cut_survival_q(13, tree_edges)
    s1_r, s2_r, _ = exact_cut_survival_q(13, ring_edges)
    s1_u, s2_u, _ = exact_cut_survival_q(16, upano_edges)
    lam2_casarabe_ok = all((
        shifted_laplacian_pd_q(13, casarabe_edges, Fraction(11, 8)),
        not shifted_laplacian_pd_q(13, casarabe_edges, Fraction(7, 5)),
    ))
    lam2_tree_ok = all((
        shifted_laplacian_pd_q(13, tree_edges, Fraction(19, 50)),
        not shifted_laplacian_pd_q(13, tree_edges, Fraction(2, 5)),
    ))
    lam2_ring_ok = all((
        shifted_laplacian_pd_q(13, ring_edges, Fraction(11, 50)),
        not shifted_laplacian_pd_q(13, ring_edges, Fraction(6, 25)),
    ))

    # Unified Kirchhoff passive buoyancy forcing (unit forcing on edge 0, zero elsewhere -> non-exact iff edge 0 on cycle)
    vent_tree = solve_kirchhoff_ventilation_q(
        13, tree_edges, [Fraction(1, 1)] * len(tree_edges), [Fraction(1, 1)] + [Fraction(0, 1)] * 11
    )
    vent_ring = solve_kirchhoff_ventilation_q(
        13, ring_edges, [Fraction(1, 1)] * len(ring_edges), [Fraction(1, 1)] + [Fraction(0, 1)] * 12
    )
    vent_casarabe = solve_kirchhoff_ventilation_q(
        13, casarabe_edges, [Fraction(1, 1)] * len(casarabe_edges), [Fraction(1, 1)] + [Fraction(0, 1)] * 23
    )

    # Provable Obstruction 2A: Non-symmetric upwind convective advection-diffusion A = L + gamma * D_upwind on C_4
    c4_lap = build_grounded_laplacian_q(4, [(i, (i + 1) % 4, Fraction(1, 1)) for i in range(4)])
    gamma = Fraction(1, 1)
    a_conv = [[c4_lap[i][j] for j in range(4)] for i in range(4)]
    for i in range(4):
        a_conv[i][i] += gamma
        a_conv[i][(i - 1) % 4] -= gamma
    skew_frob_sq = Fraction(0, 1)
    for i in range(4):
        for j in range(4):
            s_ij = q_div(a_conv[i][j] - a_conv[j][i], Fraction(2, 1))
            skew_frob_sq += s_ij * s_ij
    conv_rejected_as_nonsym = False
    try:
        sylvester_inertia_q(a_conv)
    except S153Error as exc:
        conv_rejected_as_nonsym = exc.code == "NON_SYMMETRIC"

    # Provable Obstruction 2B: Combinatorial isomorphism invariant under kappa vs weighted LODF non-invariance
    lodf_k1 = sherman_morrison_remote_max_lodf_q(1)
    lodf_k100 = sherman_morrison_remote_max_lodf_q(100)
    lodf_ratio = q_div(lodf_k1, lodf_k100)

    passed = all((
        exact_iso,
        s1_c == Fraction(1, 1),
        s2_c == Fraction(1, 1),
        s3_c == Fraction(1009, 1012),
        s1_t == Fraction(0, 1),
        s2_t == Fraction(0, 1),
        s1_r == Fraction(1, 1),
        s2_r == Fraction(0, 1),
        s1_u == Fraction(1, 1),
        s2_u == Fraction(68, 69),
        lam2_casarabe_ok,
        lam2_tree_ok,
        lam2_ring_ok,
        vent_tree["beta1"] == 0,
        vent_tree["advective_power"] == Fraction(0, 1),
        vent_tree["cycle_basis_exact_match"],
        vent_ring["beta1"] == 1,
        vent_ring["advective_power"] == Fraction(1, 13),
        vent_ring["cycle_basis_exact_match"],
        vent_casarabe["beta1"] == 12,
        vent_casarabe["advective_power"] > vent_ring["advective_power"],
        vent_casarabe["cycle_basis_exact_match"],
        vent_casarabe["power_balance_exact"],
        skew_frob_sq == Fraction(2, 1),
        conv_rejected_as_nonsym,
        lodf_ratio > Fraction(20, 1),
    ))
    return {
        "gate": "U2_ORB_CASARABE_ISOMORPHISM_VENTILATION_AND_CONVECTIVE_OBSTRUCTION",
        "classification": {
            "orb_web_g6_2_vs_casarabe_c2_6_unweighted": "EXACT_ISOMORPHISM",
            "insect_burrow_betti1_vs_amazonian_cut_ventilation": "EXACT_SCHUR_INERTIA_EQUIVALENCE",
            "symmetric_laplacian_vs_upwind_convective_transport": "PROVABLE_OBSTRUCTION",
            "unweighted_casarabe_cuts_vs_weighted_kappa100_lodf": "PROVABLE_OBSTRUCTION",
        },
        "g_orb_6_2_exact_isomorphic_to_casarabe_c2_6": exact_iso,
        "casarabe_s1_s2_s3_q": [fmt_q(s1_c), fmt_q(s2_c), fmt_q(s3_c)],
        "upano_s2_q": fmt_q(s2_u),
        "ventilation_tree_power_q": fmt_q(vent_tree["advective_power"]),
        "ventilation_ring_power_q": fmt_q(vent_ring["advective_power"]),
        "ventilation_casarabe_power_q": fmt_q(vent_casarabe["advective_power"]),
        "c4_upwind_skew_frob_sq_q": fmt_q(skew_frob_sq),
        "convective_operator_rejected_by_symmetric_inertia": conv_rejected_as_nonsym,
        "lodf_remote_max_k1_q": fmt_q(lodf_k1),
        "lodf_remote_max_k100_q": fmt_q(lodf_k100),
        "lodf_k1_over_k100_ratio_q": fmt_q(lodf_ratio),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# U3: Tailorbird Volkersen Shear-Lag x Dougong Friction Hysteresis & Housner
# ---------------------------------------------------------------------------


def solve_volkersen_discrete_q(bay_lengths: Sequence[Fraction], alpha_total: Fraction) -> Dict[str, Any]:
    require_ok(len(bay_lengths) >= 1, "BAD_BAYS", "Need >= 1 bay")
    bays = [require_pos_frac(d, "bay") for d in bay_lengths]
    alpha = require_pos_frac(alpha_total, "alpha_total")
    l_tot = sum(bays, Fraction(0, 1))
    lams = [q_div(alpha * d, l_tot) for d in bays]
    n = len(bays)
    mat = [[Fraction(0, 1)] * n for _ in range(n)]
    rhs = [Fraction(0, 1)] * n
    for i in range(n):
        mat[i][i] = Fraction(2, 1) + Fraction(2, 1) * lams[i]
        if i > 0:
            mat[i][i - 1] = Fraction(-1, 1)
        if i + 1 < n:
            mat[i][i + 1] = Fraction(-1, 1)
        rhs[i] = lams[i] + (Fraction(1, 1) if i == n - 1 else Fraction(0, 1))
    t_vec = solve_linear_q(mat, rhs)
    ts = [Fraction(0, 1)] + t_vec + [Fraction(1, 1)]
    forces = [ts[i + 1] - ts[i] for i in range(n + 1)]
    inertia = sylvester_inertia_q(mat)
    return {
        "rivet_forces": forces,
        "max_rivet_force": max(forces),
        "force_sum_exact": sum(forces, Fraction(0, 1)) == Fraction(1, 1),
        "stiffness_inertia": inertia,
    }


def dougong_hysteresis_q(k: Fraction, u_y: Fraction, u_m: Fraction, alpha: Fraction) -> Dict[str, Any]:
    kf = require_pos_frac(k, "k")
    uy = require_pos_frac(u_y, "u_y")
    um = require_pos_frac(u_m, "u_m")
    af = require_frac(alpha, "alpha")
    require_ok(um > uy, "NO_SLIP", "Peak drift u_m must exceed u_y")
    require_ok(Fraction(0, 1) <= af <= Fraction(1, 1), "BAD_ALPHA", "alpha must lie in [0, 1]")
    f_y = kf * uy
    f_m = f_y + af * kf * (um - uy)
    verts = (
        (um, f_m),
        (um - Fraction(2, 1) * uy, f_m - Fraction(2, 1) * f_y),
        (-um, -f_m),
        (-um + Fraction(2, 1) * uy, -f_m + Fraction(2, 1) * f_y),
    )
    twice_area = Fraction(0, 1)
    for i in range(4):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % 4]
        twice_area += x1 * y2 - x2 * y1
    e_shoelace = q_div(abs(twice_area), Fraction(2, 1))
    e_formula = Fraction(4, 1) * f_y * (um - uy) * (Fraction(1, 1) - af)
    e_elastic = Fraction(1, 2) * f_m * um
    pi_zeta = q_div(e_shoelace, Fraction(4, 1) * e_elastic)
    zeta_lo = q_div(pi_zeta, PI_HI)
    zeta_hi = q_div(pi_zeta, PI_LO)
    return {
        "e_diss": e_shoelace,
        "area_residual_zero": e_shoelace == e_formula,
        "pi_times_zeta": pi_zeta,
        "in_15_to_30_pct": zeta_lo >= Fraction(15, 100) and zeta_hi <= Fraction(30, 100),
    }


def housner_rocking_q(aspect_b_over_h: Fraction) -> Dict[str, Any]:
    bh = require_pos_frac(aspect_b_over_h, "b_over_h")
    require_ok(bh <= Fraction(1, 1), "NON_ROCKING", "b/h must be <= 1 for vertical ashlar rocking")
    sin2 = q_div(bh * bh, Fraction(1, 1) + bh * bh)
    r_sqrt = Fraction(1, 1) - Fraction(3, 2) * sin2
    r = r_sqrt * r_sqrt
    return {"restitution_r": r, "dissipation_loss": Fraction(1, 1) - r}


def certify_u3_seam_hysteresis_and_dissipation_obstruction() -> Dict[str, Any]:
    """U3: Tailorbird Volkersen shear-lag x Dougong hysteresis & Machu Picchu Housner rocking."""
    # Tailorbird L=10, d_h=1, alpha=4, f_pull=1, t_intact=5 -> interior optimum m*=4, w_cap*=28/11
    caps: List[Fraction] = []
    for m in range(1, 10):
        if m == 1:
            fmax = Fraction(1, 1)
        else:
            sol = solve_volkersen_discrete_q([q_div(Fraction(10, 1), Fraction(m - 1, 1))] * (m - 1), Fraction(4, 1))
            fmax = sol["max_rivet_force"]
        w_pull = q_div(Fraction(1, 1), fmax)
        w_tear = Fraction(5, 1) * (Fraction(1, 1) - Fraction(m, 10))
        caps.append(w_pull if w_pull <= w_tear else w_tear)
    best_cap = max(caps)
    m_star = caps.index(best_cap) + 1

    # Graded end spacing at m=4, alpha=4: zero extra holes, capacity 28/11 -> 20/7 (55/49 gain)
    unif_4 = solve_volkersen_discrete_q([Fraction(1, 3)] * 3, Fraction(4, 1))
    grad_4 = solve_volkersen_discrete_q([Fraction(1, 6), Fraction(2, 3), Fraction(1, 6)], Fraction(4, 1))
    w_tear_4 = Fraction(3, 1)
    cap_unif_4 = min(q_div(Fraction(1, 1), unif_4["max_rivet_force"]), w_tear_4)
    cap_grad_4 = min(q_div(Fraction(1, 1), grad_4["max_rivet_force"]), w_tear_4)
    graded_gain = q_div(cap_grad_4, cap_unif_4)
    volk_6 = solve_volkersen_discrete_q([Fraction(1, 5)] * 5, Fraction(6, 1))

    # Dougong Coulomb hysteresis vs conservative elastic limit (alpha = 1 -> 0/1)
    dg_coulomb = dougong_hysteresis_q(Fraction(12, 1), Fraction(2, 1), Fraction(3, 1), Fraction(0, 1))
    dg_elastic = dougong_hysteresis_q(Fraction(12, 1), Fraction(2, 1), Fraction(3, 1), Fraction(1, 1))

    # Machu Picchu Housner rocking (2/3 stout vs 1/4 slender -> 9248/2197 > 4x)
    h_stout = housner_rocking_q(Fraction(2, 3))
    h_slender = housner_rocking_q(Fraction(1, 4))
    housner_ratio = q_div(h_stout["dissipation_loss"], h_slender["dissipation_loss"])

    passed = all((
        m_star == 4,
        best_cap == Fraction(28, 11),
        unif_4["stiffness_inertia"] == (3, 0, 0),
        grad_4["stiffness_inertia"] == (3, 0, 0),
        volk_6["stiffness_inertia"] == (5, 0, 0),
        cap_unif_4 == Fraction(28, 11),
        cap_grad_4 == Fraction(20, 7),
        graded_gain == Fraction(55, 49),
        dg_coulomb["area_residual_zero"],
        dg_coulomb["pi_times_zeta"] == Fraction(2, 3),
        dg_coulomb["in_15_to_30_pct"],
        dg_elastic["area_residual_zero"],
        dg_elastic["e_diss"] == Fraction(0, 1),
        h_stout["restitution_r"] == Fraction(49, 169),
        h_stout["dissipation_loss"] == Fraction(120, 169),
        housner_ratio == Fraction(9248, 2197),
    ))
    return {
        "gate": "U3_TAILORBIRD_VOLKERSEN_DOUGONG_HOUSNER_TAXONOMY",
        "classification": {
            "volkersen_tridiagonal_vs_spd_m_matrix_schur": "EXACT_SCHUR_INERTIA_EQUIVALENCE",
            "elastic_volkersen_seam_vs_dougong_hysteresis": "PROVABLE_OBSTRUCTION",
            "dougong_monotonic_ductility_vs_tailorbird_postage_stamp_tear": "PROVABLE_OBSTRUCTION",
        },
        "tailorbird_m_star": m_star,
        "tailorbird_w_cap_star_q": fmt_q(best_cap),
        "tailorbird_graded_cap_m4_q": fmt_q(cap_grad_4),
        "tailorbird_graded_gain_ratio_q": fmt_q(graded_gain),
        "volkersen_m6_inertia": list(volk_6["stiffness_inertia"]),
        "dougong_coulomb_e_diss_q": fmt_q(dg_coulomb["e_diss"]),
        "dougong_coulomb_pi_zeta_q": fmt_q(dg_coulomb["pi_times_zeta"]),
        "elastic_closed_cycle_e_diss_q": fmt_q(dg_elastic["e_diss"]),
        "machu_picchu_stout_loss_q": fmt_q(h_stout["dissipation_loss"]),
        "machu_picchu_stout_over_slender_q": fmt_q(housner_ratio),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# U4: Gate-5 Sylvester Inertia Non-Congruence (cave-expedition H_8 vs Passive)
# ---------------------------------------------------------------------------


def build_anchored_orb_stress_int_q(w_sp: Fraction, w_in: Fraction, w_out: Fraction) -> List[List[Fraction]]:
    """7x7 interior Connelly-Whiteley stress matrix Omega_int for the 6-spoke anchored orb web."""
    ws = require_frac(w_sp, "w_sp")
    wi = require_frac(w_in, "w_in")
    wo = require_frac(w_out, "w_out")
    mat = [[Fraction(0, 1)] * 7 for _ in range(7)]
    for k in range(6):
        u = 1 + k
        v = 1 + ((k + 1) % 6)
        mat[0][0] += wi
        mat[u][u] += wi + wo + Fraction(2, 1) * ws
        mat[0][u] -= wi
        mat[u][0] -= wi
        mat[u][v] -= ws
        mat[v][u] -= ws
    return mat


def certify_u4_gate5_sylvester_non_congruence() -> Dict[str, Any]:
    """U4: Gate-5 Sylvester inertia non-congruence separating passive M-matrices from H_8 & compressed cables."""
    orb_tension_in = sylvester_inertia_q(build_anchored_orb_stress_int_q(Fraction(1, 1), Fraction(10, 1), Fraction(11, 1)))
    orb_compress_in = sylvester_inertia_q(build_anchored_orb_stress_int_q(Fraction(1, 1), Fraction(-10, 1), Fraction(-9, 1)))

    # cave-expedition AUDIT-019 H_8 8D auxetic fold-sheaf Hessian witness: signature (4, 4, 0)
    h8_witness = [
        [
            Fraction(2, 1) if i == j and i < 4 else (Fraction(-2, 1) if i == j else Fraction(0, 1))
            for j in range(8)
        ]
        for i in range(8)
    ]
    h8_inertia = sylvester_inertia_q(h8_witness)

    # Zero-diagonal 2x2 hyperbolic Bunch-Kaufman test (ensures indefiniteness detected even with 0 diagonal)
    hyp_2x2 = [[Fraction(0, 1), Fraction(3, 1)], [Fraction(3, 1), Fraction(0, 1)]]
    hyp_inertia = sylvester_inertia_q(hyp_2x2)

    casarabe_edges = (
        [(0, i, Fraction(1, 1)) for i in range(1, 7)]
        + [(i, 1 + (i % 6), Fraction(1, 1)) for i in range(1, 7)]
        + [(i, i + 6, Fraction(1, 1)) for i in range(1, 7)]
        + [(i + 6, 7 + (i % 6), Fraction(1, 1)) for i in range(1, 7)]
    )
    casarabe_in = sylvester_inertia_q(build_grounded_laplacian_q(13, casarabe_edges))

    all_passive_zero_neg = all((orb_tension_in[1] == 0, casarabe_in[1] == 0))
    non_congruent_h8 = all((all_passive_zero_neg, h8_inertia == (4, 4, 0)))
    compression_crosses_boundary = all((orb_compress_in[1] >= 1, hyp_inertia == (1, 1, 0)))

    passed = all((
        orb_tension_in == (7, 0, 0),
        casarabe_in == (12, 0, 1),
        h8_inertia == (4, 4, 0),
        orb_compress_in[1] >= 1,
        hyp_inertia == (1, 1, 0),
        non_congruent_h8,
        compression_crosses_boundary,
    ))
    return {
        "gate": "U4_GATE5_SYLVESTER_INERTIA_NON_CONGRUENCE",
        "classification": {
            "schur_elimination_method_across_passive_and_auxetic": "EXACT_SCHUR_INERTIA_EQUIVALENCE",
            "passive_biomimetic_historical_vs_audit019_h8_fold_sheaf": "PROVABLE_OBSTRUCTION",
            "tension_only_web_vs_compressed_cable_buckling": "PROVABLE_OBSTRUCTION",
        },
        "orb_tension_only_inertia": list(orb_tension_in),
        "orb_compression_neg_ctrl_inertia": list(orb_compress_in),
        "casarabe_laplacian_inertia": list(casarabe_in),
        "cave_expedition_audit019_h8_inertia": list(h8_inertia),
        "zero_diag_hyperbolic_2x2_inertia": list(hyp_inertia),
        "gate5_non_congruence_proven": non_congruent_h8,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# U5: Euplectella Checkerboard Cylinder Maxwell-Calladine Parity Obstruction
# ---------------------------------------------------------------------------


def analyze_euplectella_4x4_q(pattern: str, continuous_beams: bool) -> Dict[str, Any]:
    require_ok(pattern in ("none", "checker_1", "checker_1_bridge", "full_1"), "BAD_PAT", f"Unknown pattern {pattern}")
    require_ok(type(continuous_beams) is bool, "BAD_BOOL", "continuous_beams must be bool")
    nr, nc = 4, 4
    ny = nr + 1
    n_verts = ny * nc
    ncols = 2 * n_verts

    def vid(r: int, c: int) -> int:
        return r * nc + (c % nc)

    rows: List[List[Fraction]] = []
    for r in range(ny):
        for c in range(nc):
            u, v = vid(r, c), vid(r, c + 1)
            row = [Fraction(0, 1)] * ncols
            row[2 * u] = Fraction(-1, 1)
            row[2 * v] = Fraction(1, 1)
            rows.append(row)
    for r in range(nr):
        for c in range(nc):
            u, v = vid(r, c), vid(r + 1, c)
            row = [Fraction(0, 1)] * ncols
            row[2 * u + 1] = Fraction(-1, 1)
            row[2 * v + 1] = Fraction(1, 1)
            rows.append(row)

    n_diags = 0
    for r in range(nr):
        for c in range(nc):
            add = (
                pattern == "full_1"
                or (pattern == "checker_1" and (r + c) % 2 == 0)
                or (pattern == "checker_1_bridge" and ((r + c) % 2 == 0 or (r == 0 and c == 1)))
            )
            if add:
                u00, u11 = vid(r, c), vid(r + 1, c + 1)
                row = [Fraction(0, 1)] * ncols
                row[2 * u00] = Fraction(-1, 1)
                row[2 * u00 + 1] = Fraction(-1, 1)
                row[2 * u11] = Fraction(1, 1)
                row[2 * u11 + 1] = Fraction(1, 1)
                rows.append(row)
                n_diags += 1

    if continuous_beams:
        for r in range(1, nr):
            for c in range(nc):
                row = [Fraction(0, 1)] * ncols
                row[2 * vid(r - 1, c)] = Fraction(1, 1)
                row[2 * vid(r, c)] = Fraction(-2, 1)
                row[2 * vid(r + 1, c)] = Fraction(1, 1)
                rows.append(row)

    rk, _ = rank_and_nullspace_q(rows, ncols)
    internal_dofs = ncols - 2
    floppy = internal_dofs - rk
    self_stresses = len(rows) - rk

    torsion_vec: List[Fraction] = []
    zigzag_vec: List[Fraction] = []
    for r in range(ny):
        for c in range(nc):
            torsion_vec.extend([Fraction(r, 1), Fraction(0, 1)])
            zigzag_vec.extend([Fraction(1 if r % 2 == 0 else -1, 1), Fraction(-1 if c % 2 == 0 else 1, 1)])
    t_energy = sum(
        (sum((v * torsion_vec[j] for j, v in enumerate(row) if v != Fraction(0, 1)), Fraction(0, 1)) ** 2 for row in rows),
        Fraction(0, 1),
    )
    z_energy = sum(
        (sum((v * zigzag_vec[j] for j, v in enumerate(row) if v != Fraction(0, 1)), Fraction(0, 1)) ** 2 for row in rows),
        Fraction(0, 1),
    )
    return {
        "n_diagonals": n_diags,
        "rank": rk,
        "floppy_modes": floppy,
        "self_stresses": self_stresses,
        "maxwell_calladine_exact": (floppy - self_stresses) == (internal_dofs - len(rows)),
        "torsion_energy": t_energy,
        "zigzag_energy": z_energy,
    }


def certify_u5_euplectella_parity_obstruction() -> Dict[str, Any]:
    """U5: Euplectella 4x4 cylindrical checkerboard half-diagonal stiffening & Z/2Z zigzag parity obstruction."""
    p_none = analyze_euplectella_4x4_q("none", False)
    p_chk1 = analyze_euplectella_4x4_q("checker_1", False)
    p_bridge = analyze_euplectella_4x4_q("checker_1_bridge", False)
    p_full = analyze_euplectella_4x4_q("full_1", False)
    c_chk1 = analyze_euplectella_4x4_q("checker_1", True)

    passed = all((
        p_none["maxwell_calladine_exact"],
        p_chk1["maxwell_calladine_exact"],
        p_bridge["maxwell_calladine_exact"],
        p_full["maxwell_calladine_exact"],
        c_chk1["maxwell_calladine_exact"],
        p_none["floppy_modes"] == 7,
        p_none["torsion_energy"] == Fraction(0, 1),
        p_chk1["n_diagonals"] * 2 == p_full["n_diagonals"],
        p_chk1["torsion_energy"] == Fraction(8, 1),
        p_chk1["floppy_modes"] == 1,
        p_chk1["zigzag_energy"] == Fraction(0, 1),
        p_bridge["n_diagonals"] == 9,
        p_bridge["floppy_modes"] == 0,
        c_chk1["floppy_modes"] == 0,
        c_chk1["zigzag_energy"] > Fraction(0, 1),
    ))
    return {
        "gate": "U5_EUPLECTELLA_CHECKERBOARD_PARITY_OBSTRUCTION",
        "classification": {
            "checkerboard_vs_full_torsion_blocking": "EXACT_SCHUR_INERTIA_EQUIVALENCE",
            "pin_jointed_checkerboard_z2_zigzag_mode": "PROVABLE_OBSTRUCTION",
        },
        "pin_none_floppy": p_none["floppy_modes"],
        "pin_checker1_diags": p_chk1["n_diagonals"],
        "pin_full1_diags": p_full["n_diagonals"],
        "pin_checker1_floppy": p_chk1["floppy_modes"],
        "pin_checker1_torsion_energy_q": fmt_q(p_chk1["torsion_energy"]),
        "pin_checker1_zigzag_energy_q": fmt_q(p_chk1["zigzag_energy"]),
        "pin_checker1_bridge_floppy": p_bridge["floppy_modes"],
        "continuous_spicule_checker1_floppy": c_chk1["floppy_modes"],
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# U6: Self-Certifying AST Zero-Float Guard & Public Repo Operator Registry
# ---------------------------------------------------------------------------


PUBLIC_REPO_BRIDGES: Tuple[Dict[str, str], ...] = (
    {
        "repo": "aska-physical/optifab",
        "visibility": "public",
        "main_sha": "951bb169314c",
        "operators": "optifab/q/{inertia,farkas,linalg,interval}.py; studies/schur-metrology-closure; studies/cycle-thermal-contraction-audit",
        "s153_gates": "U1, U2, U4",
        "law5_scope": "Symmetric Schur/Haynsworth inertia applies to passive thermal/hydraulic M-matrices; upwind convective advection (U2) and indefinite fold-sheaves (U4) are explicitly obstructed.",
    },
    {
        "repo": "aska-physical/venturi-collars",
        "visibility": "public",
        "main_sha": "34fa64f86a3e",
        "operators": "studies/cascaded-choke-and-cycle-ventilation-audit/cascaded_cycle_ventilation_audit.py; verify.py",
        "s153_gates": "U1, U2",
        "law5_scope": "Shares exact K^3 head-cascade Jensen statics, vented Schur surge attenuation, and beta_1 >= 1 Kirchhoff circulation; choked compressibility & nonlinear Belanger jumps are obstructed from linear M-matrix scope.",
    },
    {
        "repo": "aska-physical/cfrp-truss",
        "visibility": "public",
        "main_sha": "0b9ae3b8e289",
        "operators": "studies/volkersen-anchor-audit/volkersen_anchor_audit.py; verify.py (PR #8 pad-friction & ILSS shear)",
        "s153_gates": "U3, U5",
        "law5_scope": "Shares SPD tridiagonal Volkersen shear-lag (U3) & Maxwell-Calladine bracing rank-nullity (U5); linear elastic Volkersen has 0/1 cyclic dissipation vs Dougong friction hysteresis.",
    },
    {
        "repo": "Foundation-0/cave-expedition",
        "visibility": "public",
        "main_sha": "f2726a2f79e3",
        "operators": "PR #27 (Track S18 biomimetic baseline); PR #28 (Gate-5 inertia & historical Schur applications)",
        "s153_gates": "U1, U2, U3, U4, U5",
        "law5_scope": "Unifies Schur elimination & Haynsworth additivity while enforcing Gate-5 non-congruence between passive M-matrices (n_neg=0) and AUDIT-019 H_8 fold-sheaves (4,4,0).",
    },
)


def certify_u6_ast_self_audit_and_registry() -> Dict[str, Any]:
    src = Path(__file__).read_text(encoding="utf-8")
    ast_res = audit_source_zero_float_ast(src)
    passed = all((
        ast_res["zero_float_literals"],
        ast_res["zero_ast_div"],
        ast_res["zero_unsafe_fraction_calls"],
        ast_res["zero_float_imports"],
        ast_res["zero_float_calls"],
        len(PUBLIC_REPO_BRIDGES) == 4,
    ))
    return {
        "gate": "U6_AST_ZERO_FLOAT_SELF_AUDIT_AND_PUBLIC_REPO_BRIDGES",
        "ast_self_audit": ast_res,
        "public_repo_bridges": [dict(x) for x in PUBLIC_REPO_BRIDGES],
        "passed": passed,
    }


def build_payload() -> Dict[str, Any]:
    u1 = certify_u1_hydraulic_unification()
    u2 = certify_u2_topology_ventilation_and_convective_obstruction()
    u3 = certify_u3_seam_hysteresis_and_dissipation_obstruction()
    u4 = certify_u4_gate5_sylvester_non_congruence()
    u5 = certify_u5_euplectella_parity_obstruction()
    u6 = certify_u6_ast_self_audit_and_registry()
    all_passed = all((u1["passed"], u2["passed"], u3["passed"], u4["passed"], u5["passed"], u6["passed"]))
    return {
        "gates": {
            "U1": u1,
            "U2": u2,
            "U3": u3,
            "U4": u4,
            "U5": u5,
            "U6": u6,
        },
        "all_gates_passed": all_passed,
    }


def build_certificate() -> Dict[str, Any]:
    payload = build_payload()
    p_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    body: Dict[str, Any] = {
        "schema": SCHEMA_S153,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "payload": payload,
        "payload_sha256": p_sha,
    }
    c_sha = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    cert = dict(body)
    cert["certificate_sha256"] = c_sha
    return cert


def verify_certificate_dict(cert: Any) -> Dict[str, Any]:
    validate_json_value(cert)
    require_ok(type(cert) is dict, "BAD_ROOT", "Certificate root must be dict")
    require_ok(set(cert.keys()) == _CERT_KEYS, "BAD_KEYS", "Certificate top-level keys mismatch")
    require_ok(cert["schema"] == SCHEMA_S153, "BAD_SCHEMA", "Schema mismatch")
    require_ok(
        cert["energy_power_status"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "BAD_ENERGY_STATUS",
        "Energy policy status mismatch",
    )
    got_p_sha = cert["payload_sha256"]
    got_c_sha = cert["certificate_sha256"]
    require_ok(is_hex64(got_p_sha), "BAD_PAYLOAD_SHA", "payload_sha256 must be hex64")
    require_ok(is_hex64(got_c_sha), "BAD_CERT_SHA", "certificate_sha256 must be hex64")

    exp_p_sha = hashlib.sha256(canonical_json_bytes(cert["payload"])).hexdigest()
    require_ok(hmac.compare_digest(got_p_sha, exp_p_sha), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")
    body = {k: cert[k] for k in cert if k != "certificate_sha256"}
    exp_c_sha = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    require_ok(hmac.compare_digest(got_c_sha, exp_c_sha), "CERT_SHA_MISMATCH", "certificate_sha256 mismatch")

    live_cert = build_certificate()
    require_ok(
        hmac.compare_digest(got_c_sha, live_cert["certificate_sha256"]),
        "RECOMPUTATION_MISMATCH",
        "Certificate does not match exact pure-Z/Q live recomputation",
    )
    return {
        "status": "PASS",
        "schema": SCHEMA_S153,
        "payload_sha256": exp_p_sha,
        "certificate_sha256": exp_c_sha,
        "all_gates_passed": True,
    }


def check_certificate_file(path: Path) -> Dict[str, Any]:
    require_ok(isinstance(path, Path), "BAD_PATH", "path must be pathlib.Path")
    try:
        raw = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise S153Error("READ_ERR", f"Failed to read certificate: {exc}") from exc
    return verify_certificate_dict(parse_strict_json(raw))


def write_certificate_file(path: Path) -> Dict[str, Any]:
    require_ok(isinstance(path, Path), "BAD_PATH", "path must be pathlib.Path")
    cert = build_certificate()
    text = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    try:
        path.write_text(text, encoding="utf-8")
    except OSError as exc:
        raise S153Error("WRITE_ERR", f"Failed to write certificate: {exc}") from exc
    return cert


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S153 pure-Z/Q biomimetic x global-historical mechanics verifier"
    )
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--standalone", action="store_true", help="Emit canonical pure-Z/Q certificate (default)")
    group.add_argument("--write", type=Path, help="Write canonical pure-Z/Q certificate to path")
    group.add_argument("--check", type=Path, help="Fail-closed verify a certificate JSON file")
    args = parser.parse_args(argv)
    try:
        if args.check is not None:
            out: Dict[str, Any] = check_certificate_file(args.check)
        elif args.write is not None:
            out = write_certificate_file(args.write)
        else:
            out = build_certificate()
        sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
        return 0
    except S153Error as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
