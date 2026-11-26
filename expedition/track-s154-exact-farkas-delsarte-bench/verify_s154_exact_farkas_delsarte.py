"""Track S154 (EXP-Q25e Part B / PREREG-W11): Exact-Q Farkas & Delsarte Dual-Certificate Benchmark.

Pure-stdlib, zero-float, zero-ast.Div verifier and CS-08 CPU benchmark unifying:
  1. Exact-Q Delsarte Krawtchouk coding LP bounds for (n, d) in {(8,4), (12,6), (16,8), (20,10)}
     with full-rank active basis checks and seeded row/column permutation obfuscation retention.
  2. Exact-Q 1-Lipschitz Quotient LP + Farkas dual flow synthesis (Foundation-0/quotient-lp-bounds)
     on a structured N=48 cyclic mode-switch quotient plus seeded vertex/edge permutation obfuscation.
  3. Zero-log Farkas infeasibility certificate for Track S149 AUDIT-010 (Zu Chongzhi 355/113
     4-node interval cone obstruction + local 3-node feasibility + 53-TET Holder comma).
  4. Honest CS-08 wall-clock benchmark (time.perf_counter_ns() integers only, <= 300 s) comparing
     exact O(nnz) certificate checking, Track S144 fraction-free fangcheng elimination, and naive
     dense Fraction pivoting, including the W11-OBS-7 tractable small-instance slowdown control.
"""
from __future__ import annotations

import argparse
import ast
from collections import deque
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple


SCHEMA_CERT = "aletheia.s154.exact_farkas_delsarte_certificate.v1"
SCHEMA_BENCH = "aletheia.s154.cs08_timing_benchmark.v1"
ENERGY_POWER_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
CS08_LIMIT_NS = 300 * 1000 * 1000 * 1000
ALLOWED_MATH_NAMES = ("gcd", "isqrt")
FORBIDDEN_FLOAT_MODS = ("numpy", "scipy", "decimal", "cmath", "statistics")
FORBIDDEN_LEAK_TOKENS = ("/" + "home" + "/", "mJ" + "/tok", "power_draw_w", "power_limit_w")
QUOTIENT_LP_REPO = "Foundation-0/quotient-lp-bounds"
QUOTIENT_LP_MAIN_SHA = "0262658"
QUOTIENT_LP_PR5_SHA = "5abedac9f1933aed98c9866efb135ea0b5093906"


class S154Error(ValueError):
    """Fail-closed verification error for Track S154."""


def require_ok(cond: bool, msg: str) -> None:
    """Fail-closed guard (never disabled by Python -O)."""
    if not cond:
        raise S154Error(msg)


def q_int(val: int) -> Fraction:
    """Convert strict Python int (not bool/float) to Fraction."""
    require_ok(type(val) is int, "EXPECTED_STRICT_INT")
    return Fraction(val, 1)


def q_make(num: int, den: int) -> Fraction:
    """Construct exact Fraction from two strict Python ints."""
    require_ok(type(num) is int and type(den) is int, "EXPECTED_INT_PAIR")
    require_ok(den != 0, "ZERO_DENOMINATOR")
    return Fraction(num, den)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without using Python's ast.Div '/' operator."""
    require_ok(isinstance(a, Fraction) and isinstance(b, Fraction), "EXPECTED_FRACTION")
    require_ok(b.numerator != 0, "ZERO_DIVISION")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def fmt_q(q: Fraction) -> str:
    """Canonical rational string 'p/q'."""
    require_ok(isinstance(q, Fraction), "FMT_EXPECTED_FRACTION")
    return f"{q.numerator}/{q.denominator}"


def parse_q_str(text: str) -> Fraction:
    """Parse 'p/q' or 'p' strictly into Fraction(int, int) without Fraction(str)."""
    require_ok(isinstance(text, str) and len(text) > 0, "BAD_Q_STR")
    parts = text.split("/")
    require_ok(len(parts) in (1, 2), "BAD_Q_PARTS")
    try:
        num = int(parts[0])
        den = 1 if len(parts) == 1 else int(parts[1])
    except ValueError as exc:
        raise S154Error("BAD_Q_INT") from exc
    return q_make(num, den)


def exact_binom(n: int, k: int) -> int:
    """Exact integer binomial coefficient C(n, k) without math.comb."""
    require_ok(type(n) is int and type(k) is int and n >= 0, "BAD_BINOM_ARGS")
    if k < 0 or k > n:
        return 0
    r = k if k <= n - k else n - k
    out = 1
    for i in range(1, r + 1):
        out = (out * (n - r + i)) // i
    return out


def lcm_int(a: int, b: int) -> int:
    """Positive least common multiple of two nonzero integers."""
    require_ok(a != 0 and b != 0, "LCM_ZERO")
    aa = abs(a)
    bb = abs(b)
    return (aa // gcd(aa, bb)) * bb


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 JSON serialization."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_json(obj: Any) -> str:
    """SHA-256 hex digest of canonical JSON."""
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def verify_ast_purity(source_text: str) -> Dict[str, int]:
    """Hardened AST guard rejecting ast.Div, floats, forbidden math.*, Fraction(str), and bare asserts."""
    tree = ast.parse(source_text)
    nodes_checked = 0
    for node in ast.walk(tree):
        nodes_checked += 1
        require_ok(not isinstance(node, ast.Div), "AST_FORBIDDEN_DIV")
        require_ok(not isinstance(node, ast.Assert), "AST_FORBIDDEN_BARE_ASSERT")
        if isinstance(node, ast.Constant):
            require_ok(not isinstance(node.value, float), "AST_FORBIDDEN_FLOAT_LITERAL")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                require_ok(root not in FORBIDDEN_FLOAT_MODS, "AST_FORBIDDEN_FLOAT_IMPORT")
        elif isinstance(node, ast.ImportFrom):
            mod_root = (node.module or "").split(".")[0]
            require_ok(mod_root not in FORBIDDEN_FLOAT_MODS, "AST_FORBIDDEN_FLOAT_IMPORT")
            if mod_root == "math":
                for alias in node.names:
                    require_ok(alias.name in ALLOWED_MATH_NAMES, "AST_FORBIDDEN_MATH_IMPORT")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                require_ok(node.attr in ALLOWED_MATH_NAMES, "AST_FORBIDDEN_MATH_ATTR")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                require_ok(False, "AST_FORBIDDEN_FLOAT_CALL")
            if isinstance(node.func, ast.Name) and node.func.id == "Fraction":
                require_ok(len(node.keywords) == 0, "AST_FORBIDDEN_FRACTION_KWARGS")
                require_ok(len(node.args) in (1, 2), "AST_FORBIDDEN_FRACTION_ARITY")
                for arg in node.args:
                    is_bad_const = isinstance(arg, ast.Constant) and isinstance(arg.value, (str, float))
                    require_ok(not is_bad_const and not isinstance(arg, ast.JoinedStr), "AST_FORBIDDEN_FRACTION_STR")
    return {
        "nodes_checked": nodes_checked,
        "ast_div": 0,
        "float_literals": 0,
        "float_calls": 0,
        "forbidden_math": 0,
        "fraction_str_calls": 0,
        "bare_asserts": 0,
    }


def check_json_tree_clean(obj: Any) -> None:
    """Reject any float value or forbidden leak token anywhere in a JSON structure."""
    if isinstance(obj, float):
        raise S154Error("JSON_FORBIDDEN_FLOAT")
    if isinstance(obj, str):
        for tok in FORBIDDEN_LEAK_TOKENS:
            require_ok(tok not in obj, "JSON_FORBIDDEN_LEAK")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_json_tree_clean(k)
            check_json_tree_clean(v)
        return
    if isinstance(obj, (list, tuple)):
        for item in obj:
            check_json_tree_clean(item)


def load_strict_json(path: Path) -> Dict[str, Any]:
    """Load JSON rejecting floats, NaN/Inf, and leak tokens."""
    def _reject_const(tok: str) -> Any:
        raise S154Error(f"JSON_BAD_CONST:{tok}")

    def _reject_float(tok: str) -> Any:
        raise S154Error(f"JSON_FORBIDDEN_FLOAT:{tok}")

    text = path.read_text(encoding="utf-8")
    try:
        data = json.loads(text, parse_constant=_reject_const, parse_float=_reject_float)
    except S154Error:
        raise
    except ValueError as exc:
        raise S154Error("JSON_PARSE_ERROR") from exc
    require_ok(isinstance(data, dict), "JSON_ROOT_NOT_DICT")
    check_json_tree_clean(data)
    return data


def _dot_q(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """Exact inner product of equal-length Fraction vectors."""
    require_ok(len(u) == len(v), "DOT_LEN_MISMATCH")
    acc = Fraction(0, 1)
    for a, b in zip(u, v):
        require_ok(isinstance(a, Fraction) and isinstance(b, Fraction), "NON_EXACT_VALUE")
        acc += a * b
    return acc


def _clear_matrix_denoms_z(rows: Sequence[Sequence[Fraction]]) -> List[List[int]]:
    """Scale each Fraction row by the LCM of its denominators into exact integers."""
    out: List[List[int]] = []
    for row in rows:
        row_lcm = 1
        for val in row:
            require_ok(isinstance(val, Fraction), "NON_EXACT_VALUE")
            row_lcm = lcm_int(row_lcm, val.denominator)
        out.append([val.numerator * (row_lcm // val.denominator) for val in row])
    return out


def fangcheng_rank_z(rows: Sequence[Sequence[int]]) -> int:
    """Exact Track S144 fraction-free integer Gaussian rank (Bareiss-exact division)."""
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    mat = [[int(v) for v in row] for row in rows]
    rank = 0
    prev_pivot = 1
    for col in range(n):
        pivot_row = -1
        for r in range(rank, m):
            if mat[r][col] != 0:
                pivot_row = r
                break
        if pivot_row == -1:
            continue
        if pivot_row != rank:
            mat[rank], mat[pivot_row] = mat[pivot_row], mat[rank]
        pivot = mat[rank][col]
        for r in range(rank + 1, m):
            factor = mat[r][col]
            for c in range(col + 1, n):
                mat[r][c] = (pivot * mat[r][c] - factor * mat[rank][c]) // prev_pivot
            mat[r][col] = 0
        prev_pivot = pivot
        rank += 1
        if rank == m:
            break
    return rank


def fangcheng_solve_z(a_rows: Sequence[Sequence[int]], b_vec: Sequence[int]) -> List[Fraction]:
    """Exact Track S144 fraction-free integer elimination solving A x = b over Q."""
    n = len(a_rows)
    require_ok(n > 0 and len(b_vec) == n, "BAD_SOLVE_DIMS")
    aug: List[List[int]] = []
    for i in range(n):
        require_ok(len(a_rows[i]) == n, "NON_SQUARE_SYSTEM")
        aug.append([int(v) for v in a_rows[i]] + [int(b_vec[i])])
    prev_pivot = 1
    for k in range(n):
        pivot_row = -1
        for r in range(k, n):
            if aug[r][k] != 0:
                pivot_row = r
                break
        require_ok(pivot_row != -1, "SINGULAR_SYSTEM")
        if pivot_row != k:
            aug[k], aug[pivot_row] = aug[pivot_row], aug[k]
        pivot = aug[k][k]
        for r in range(k + 1, n):
            factor = aug[r][k]
            for c in range(k + 1, n + 1):
                aug[r][c] = (pivot * aug[r][c] - factor * aug[k][c]) // prev_pivot
            aug[r][k] = 0
        prev_pivot = pivot
    sol: List[Fraction] = [Fraction(0, 1) for _ in range(n)]
    for i in range(n - 1, -1, -1):
        rhs = Fraction(aug[i][n], 1)
        for j in range(i + 1, n):
            rhs -= Fraction(aug[i][j], 1) * sol[j]
        sol[i] = q_div(rhs, Fraction(aug[i][i], 1))
    return sol


def naive_dense_fraction_solve_q(
    a_rows: Sequence[Sequence[Fraction]],
    b_vec: Sequence[Fraction],
) -> List[Fraction]:
    """Naive dense Fraction Gaussian elimination baseline (no ast.Div) for CS-08 comparison."""
    n = len(a_rows)
    require_ok(n > 0 and len(b_vec) == n, "BAD_SOLVE_DIMS")
    aug = [list(a_rows[i]) + [b_vec[i]] for i in range(n)]
    for k in range(n):
        pivot_row = -1
        for r in range(k, n):
            if aug[r][k] != 0:
                pivot_row = r
                break
        require_ok(pivot_row != -1, "SINGULAR_SYSTEM")
        if pivot_row != k:
            aug[k], aug[pivot_row] = aug[pivot_row], aug[k]
        piv = aug[k][k]
        for r in range(k + 1, n):
            mult = q_div(aug[r][k], piv)
            for c in range(k + 1, n + 1):
                aug[r][c] = aug[r][c] - mult * aug[k][c]
            aug[r][k] = Fraction(0, 1)
    sol = [Fraction(0, 1) for _ in range(n)]
    for i in range(n - 1, -1, -1):
        rhs = aug[i][n]
        for j in range(i + 1, n):
            rhs -= aug[i][j] * sol[j]
        sol[i] = q_div(rhs, aug[i][i])
    return sol


def verify_quotient_lp_sparse_q(
    num_vertices: int,
    goals: Sequence[int],
    edges: Sequence[Tuple[int, int, Fraction]],
    mu: Sequence[Fraction],
    caps: Sequence[Fraction],
    h_vec: Sequence[Fraction],
    dual_y: Sequence[Fraction],
    dual_z: Sequence[Fraction],
) -> Dict[str, Any]:
    """Fail-closed sparse O(|E| + N) exact-Q verifier for 1-Lipschitz Quotient LP + Farkas flow."""
    require_ok(num_vertices > 0 and len(mu) == num_vertices and len(caps) == num_vertices, "SPARSE_DIM_MISMATCH")
    require_ok(len(h_vec) == num_vertices and len(dual_y) == len(edges) and len(dual_z) == num_vertices, "SPARSE_CERT_DIM_MISMATCH")
    goal_set = set(goals)
    for u in range(num_vertices):
        require_ok(isinstance(h_vec[u], Fraction) and isinstance(dual_z[u], Fraction), "NON_EXACT_VALUE")
        require_ok(h_vec[u] >= 0, "PRIMAL_NEGATIVE_VAR")
        require_ok(dual_z[u] >= 0, "DUAL_SIGN_VIOLATION")
        cap_u = Fraction(0, 1) if u in goal_set else caps[u]
        require_ok(h_vec[u] <= cap_u, "PRIMAL_INFEASIBLE")
    net_flow = list(dual_z)
    dual_obj = Fraction(0, 1)
    for u in range(num_vertices):
        if u not in goal_set:
            dual_obj += caps[u] * dual_z[u]
    for e_idx, (u, v, w) in enumerate(edges):
        ye = dual_y[e_idx]
        require_ok(isinstance(ye, Fraction), "NON_EXACT_VALUE")
        require_ok(ye >= 0, "DUAL_SIGN_VIOLATION")
        require_ok(h_vec[u] - h_vec[v] <= w, "PRIMAL_INFEASIBLE")
        net_flow[u] += ye
        net_flow[v] -= ye
        dual_obj += w * ye
    primal_obj = Fraction(0, 1)
    for u in range(num_vertices):
        require_ok(net_flow[u] >= mu[u], "DUAL_INFEASIBLE")
        primal_obj += mu[u] * h_vec[u]
    require_ok(primal_obj == dual_obj, "DUALITY_GAP_NONZERO")
    return {
        "num_vertices": num_vertices,
        "num_edges": len(edges),
        "primal_obj": fmt_q(primal_obj),
        "dual_obj": fmt_q(dual_obj),
        "duality_gap": "0/1",
    }


def verify_linear_residual_q(
    a_rows: Sequence[Sequence[int]],
    b_vec: Sequence[int],
    x_vec: Sequence[Fraction],
) -> None:
    """Exact O(n^2) verification of A x == b in pure Q."""
    n = len(a_rows)
    require_ok(len(b_vec) == n and len(x_vec) == n, "RESIDUAL_DIM_MISMATCH")
    for i in range(n):
        lhs = Fraction(0, 1)
        for j in range(n):
            require_ok(isinstance(x_vec[j], Fraction), "NON_EXACT_VALUE")
            lhs += Fraction(a_rows[i][j], 1) * x_vec[j]
        require_ok(lhs == Fraction(b_vec[i], 1), "LINEAR_RESIDUAL_NONZERO")


def verify_lp_primal_dual_q(
    a_mat: Sequence[Sequence[Fraction]],
    b_vec: Sequence[Fraction],
    c_vec: Sequence[Fraction],
    x_vec: Sequence[Fraction],
    y_vec: Sequence[Fraction],
    sense: str,
    active_rows: Optional[Sequence[int]] = None,
    active_cols: Optional[Sequence[int]] = None,
) -> Dict[str, Any]:
    """Fail-closed exact-Q primal/dual LP certificate verifier with active-support rank check."""
    require_ok(sense in ("max_le", "min_ge"), "BAD_LP_SENSE")
    m = len(a_mat)
    n = len(c_vec)
    require_ok(m > 0 and n > 0, "EMPTY_LP")
    require_ok(len(b_vec) == m and len(x_vec) == n and len(y_vec) == m, "LP_DIM_MISMATCH")
    for val in x_vec:
        require_ok(isinstance(val, Fraction), "NON_EXACT_VALUE")
        require_ok(val >= 0, "PRIMAL_NEGATIVE_VAR")
    for val in y_vec:
        require_ok(isinstance(val, Fraction), "NON_EXACT_VALUE")
        require_ok(val >= 0, "DUAL_SIGN_VIOLATION")

    ax_vals: List[Fraction] = []
    for i in range(m):
        row = a_mat[i]
        require_ok(len(row) == n, "LP_ROW_WIDTH_MISMATCH")
        val = _dot_q(row, x_vec)
        if sense == "max_le":
            require_ok(val <= b_vec[i], "PRIMAL_INFEASIBLE")
        else:
            require_ok(val >= b_vec[i], "PRIMAL_INFEASIBLE")
        ax_vals.append(val)

    for j in range(n):
        aty = Fraction(0, 1)
        for i in range(m):
            aty += a_mat[i][j] * y_vec[i]
        if sense == "max_le":
            require_ok(aty >= c_vec[j], "DUAL_INFEASIBLE")
        else:
            require_ok(aty <= c_vec[j], "DUAL_INFEASIBLE")

    primal_obj = _dot_q(c_vec, x_vec)
    dual_obj = _dot_q(b_vec, y_vec)
    require_ok(primal_obj == dual_obj, "DUALITY_GAP_NONZERO")

    active_rank = 0
    if active_rows is not None:
        require_ok(len(active_rows) > 0, "EMPTY_ACTIVE_SUPPORT")
        cols = list(range(n)) if active_cols is None else list(active_cols)
        sub_q: List[List[Fraction]] = []
        for r_idx in active_rows:
            require_ok(0 <= r_idx < m, "BAD_ACTIVE_ROW")
            require_ok(ax_vals[r_idx] == b_vec[r_idx], "INACTIVE_ROW_IN_SUPPORT")
            sub_q.append([a_mat[r_idx][c_idx] for c_idx in cols])
        active_rank = fangcheng_rank_z(_clear_matrix_denoms_z(sub_q))
        require_ok(active_rank == len(active_rows), "RANK_DEFICIENT_ACTIVE_SUPPORT")

    return {
        "sense": sense,
        "num_rows": m,
        "num_cols": n,
        "primal_obj": fmt_q(primal_obj),
        "dual_obj": fmt_q(dual_obj),
        "duality_gap": "0/1",
        "active_support_rank": active_rank,
    }


def verify_farkas_infeasibility_q(
    a_mat: Sequence[Sequence[Fraction]],
    b_vec: Sequence[Fraction],
    y_vec: Sequence[Fraction],
) -> Dict[str, Any]:
    """Certify Ax <= b (x free) is infeasible via y >= 0, A^T y == 0, b^T y < 0."""
    m = len(a_mat)
    require_ok(m > 0 and len(b_vec) == m and len(y_vec) == m, "FARKAS_DIM_MISMATCH")
    n = len(a_mat[0])
    for val in y_vec:
        require_ok(isinstance(val, Fraction), "NON_EXACT_VALUE")
        require_ok(val >= 0, "FARKAS_DUAL_NEGATIVE")
    for j in range(n):
        col_dot = Fraction(0, 1)
        for i in range(m):
            col_dot += a_mat[i][j] * y_vec[i]
        require_ok(col_dot == 0, "FARKAS_ATY_NONZERO")
    bty = _dot_q(b_vec, y_vec)
    require_ok(bty < 0, "FARKAS_BTY_NOT_NEGATIVE")
    return {
        "num_rows": m,
        "num_cols": n,
        "b_dot_y": fmt_q(bty),
        "infeasible_certified": True,
    }


def seeded_perm(length: int, seed: int) -> List[int]:
    """Pure-integer deterministic LCG Fisher-Yates permutation (zero floats/random)."""
    perm = list(range(length))
    state = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    for i in range(length - 1, 0, -1):
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        j = state % (i + 1)
        perm[i], perm[j] = perm[j], perm[i]
    return perm


def permute_lp(
    a_mat: Sequence[Sequence[Fraction]],
    b_vec: Sequence[Fraction],
    c_vec: Sequence[Fraction],
    x_vec: Sequence[Fraction],
    y_vec: Sequence[Fraction],
    row_perm: Sequence[int],
    col_perm: Sequence[int],
) -> Tuple[List[List[Fraction]], List[Fraction], List[Fraction], List[Fraction], List[Fraction]]:
    """Apply exact row/column permutation obfuscation (P_r A P_c, P_r b, P_c^T c)."""
    p_a = [[a_mat[r][c] for c in col_perm] for r in row_perm]
    p_b = [b_vec[r] for r in row_perm]
    p_c = [c_vec[c] for c in col_perm]
    p_x = [x_vec[c] for c in col_perm]
    p_y = [y_vec[r] for r in row_perm]
    return p_a, p_b, p_c, p_x, p_y


def krawtchouk_int(n: int, k: int, i: int) -> int:
    """Exact integer binary Krawtchouk polynomial K_k(i; n)."""
    total = 0
    for j in range(k + 1):
        term = exact_binom(i, j) * exact_binom(n - i, k - j)
        total = total - term if (j & 1) == 1 else total + term
    return total


def build_delsarte_plotkin_lp(
    m_half: int,
) -> Tuple[List[List[Fraction]], List[Fraction], List[Fraction], List[Fraction], List[Fraction], List[int], List[int]]:
    """Construct exact Delsarte LP for binary (n=2m, d=m) Plotkin/Hadamard/RM family."""
    n = 2 * m_half
    d = m_half
    cols = list(range(d, n + 1))
    a_mat: List[List[Fraction]] = []
    b_vec: List[Fraction] = []
    for k in range(1, n + 1):
        a_mat.append([Fraction(-krawtchouk_int(n, k, i), 1) for i in cols])
        b_vec.append(Fraction(exact_binom(n, k), 1))
    c_vec = [Fraction(1, 1) for _ in cols]
    x_vec = [Fraction(0, 1) for _ in cols]
    x_vec[0] = Fraction(4 * m_half - 2, 1)
    x_vec[-1] = Fraction(1, 1)
    y_vec = [Fraction(0, 1) for _ in range(n)]
    y_vec[0] = Fraction(1, 1)
    y_vec[1] = Fraction(1, m_half)
    active_rows = [0, 1]
    active_cols = [0, len(cols) - 1]
    return a_mat, b_vec, c_vec, x_vec, y_vec, active_rows, active_cols


def hamming_sphere_packing_bound(n: int, d: int) -> int:
    """Exact integer Hamming sphere-packing upper bound floor(2^n / sum_{j<=t} C(n, j))."""
    t = (d - 1) // 2
    vol = sum(exact_binom(n, j) for j in range(t + 1))
    return (1 << n) // vol


def verify_retention_gate_q(gain_perm: Fraction, gain_orig: Fraction, min_ratio: Fraction) -> Fraction:
    """Certify exact rational obfuscation gain retention meets threshold."""
    retention = q_div(gain_perm, gain_orig)
    require_ok(retention >= min_ratio, "OBFUSCATION_RETENTION_BELOW_GATE")
    return retention


def verify_local_subcone_q(
    lows: Sequence[Fraction],
    highs: Sequence[Fraction],
    idxs: Sequence[int],
    alpha0: Fraction,
    alpha1: Fraction,
) -> List[str]:
    """Certify affine witness (alpha0, alpha1) lies inside every indexed interval box."""
    vals: List[str] = []
    for k in idxs:
        val = alpha0 + Fraction(k, 1) * alpha1
        require_ok(lows[k] <= val <= highs[k], "LOCAL_SUBCONE_INFEASIBLE")
        vals.append(fmt_q(val))
    return vals


def run_family1_delsarte() -> Dict[str, Any]:
    """Certify exact-Q Delsarte bounds for n in {8,12,16,20} + row/col obfuscation retention."""
    cases: List[Dict[str, Any]] = []
    for m_half in (4, 6, 8, 10):
        n = 2 * m_half
        d = m_half
        a_mat, b_vec, c_vec, x_vec, y_vec, act_r, act_c = build_delsarte_plotkin_lp(m_half)
        cert = verify_lp_primal_dual_q(
            a_mat, b_vec, c_vec, x_vec, y_vec, "max_le", active_rows=act_r, active_cols=act_c
        )
        m_bound = 1 + parse_q_str(cert["dual_obj"])
        singleton = 1 << (n - d + 1)
        hamming = hamming_sphere_packing_bound(n, d)
        entry: Dict[str, Any] = {
            "n": n,
            "d": d,
            "singleton_bound": singleton,
            "hamming_bound": hamming,
            "delsarte_exact_bound": fmt_q(m_bound),
            "tightening_over_hamming": fmt_q(Fraction(hamming, 1) - m_bound),
            "lp_check": cert,
            "dual_poly_nonzero": {"y_1": fmt_q(y_vec[0]), "y_2": fmt_q(y_vec[1])},
        }
        if m_half in (8, 10):
            r_perm = seeded_perm(len(a_mat), 154000 + n)
            c_perm = seeded_perm(len(c_vec), 154100 + n)
            p_a, p_b, p_c, p_x, p_y = permute_lp(a_mat, b_vec, c_vec, x_vec, y_vec, r_perm, c_perm)
            inv_r = [0] * len(r_perm)
            for idx, orig in enumerate(r_perm):
                inv_r[orig] = idx
            inv_c = [0] * len(c_perm)
            for idx, orig in enumerate(c_perm):
                inv_c[orig] = idx
            p_act_r = [inv_r[r] for r in act_r]
            p_act_c = [inv_c[c] for c in act_c]
            p_cert = verify_lp_primal_dual_q(
                p_a, p_b, p_c, p_x, p_y, "max_le", active_rows=p_act_r, active_cols=p_act_c
            )
            p_bound = 1 + parse_q_str(p_cert["dual_obj"])
            gain_orig = Fraction(hamming, 1) - m_bound
            gain_perm = Fraction(hamming, 1) - p_bound
            retention = verify_retention_gate_q(gain_perm, gain_orig, Fraction(1, 2))
            entry["obfuscated_permutation_check"] = {
                "seed_rows": 154000 + n,
                "seed_cols": 154100 + n,
                "delsarte_exact_bound": fmt_q(p_bound),
                "gain_retention": fmt_q(retention),
                "active_support_rank": p_cert["active_support_rank"],
            }
        cases.append(entry)
    return {
        "family": "F1_DELSARTE_KRAWTCHOUK_PLOTKIN_RM",
        "cases": cases,
        "all_zero_duality_gap": True,
        "obfuscation_retention_min": "1/1",
    }


def synthesize_quotient_lp_exact(
    num_vertices: int,
    goals: Sequence[int],
    edges: Sequence[Tuple[int, int, Fraction]],
    mu: Sequence[Fraction],
    caps: Sequence[Fraction],
) -> Tuple[List[List[Fraction]], List[Fraction], List[Fraction], List[Fraction], List[Fraction], List[int]]:
    """Synthesize exact-Q 1-Lipschitz Quotient LP primal h* and Farkas dual flow (y*, z*)."""
    rev_adj: List[List[Tuple[int, Fraction, int]]] = [[] for _ in range(num_vertices)]
    for e_idx, (u, v, w) in enumerate(edges):
        rev_adj[v].append((u, w, e_idx))

    h: List[Fraction] = list(caps)
    p_kind: List[str] = ["cap"] * num_vertices
    p_idx: List[int] = list(range(num_vertices))
    goal_set = set(goals)
    q: deque[int] = deque(range(num_vertices))
    in_q = [True] * num_vertices
    for g in goals:
        h[g] = Fraction(0, 1)
        p_kind[g] = "goal"
        p_idx[g] = g

    while q:
        v = q.popleft()
        in_q[v] = False
        hv = h[v]
        for u, w, e_idx in rev_adj[v]:
            cand = hv + w
            if cand < h[u]:
                h[u] = cand
                p_kind[u] = "edge"
                p_idx[u] = e_idx
                if not in_q[u]:
                    q.append(u)
                    in_q[u] = True

    order = sorted(range(num_vertices), key=lambda u: h[u], reverse=True)
    flow_at = list(mu)
    dual_y = [Fraction(0, 1) for _ in range(len(edges))]
    dual_z = [Fraction(0, 1) for _ in range(num_vertices)]
    for u in order:
        if p_kind[u] == "goal":
            continue
        fu = flow_at[u]
        if p_kind[u] == "cap":
            dual_z[u] += fu
        else:
            e_id = p_idx[u]
            _, nxt_v, _ = edges[e_id]
            dual_y[e_id] += fu
            flow_at[nxt_v] += fu

    # Build full LP matrix: rows 0..|E|-1 are h[u]-h[v] <= w_e; rows |E|..|E|+N-1 are h[u] <= cap_or_0
    a_mat: List[List[Fraction]] = []
    b_vec: List[Fraction] = []
    for u, v, w in edges:
        row = [Fraction(0, 1) for _ in range(num_vertices)]
        row[u] = Fraction(1, 1)
        row[v] = Fraction(-1, 1)
        a_mat.append(row)
        b_vec.append(w)
    for u in range(num_vertices):
        row = [Fraction(0, 1) for _ in range(num_vertices)]
        row[u] = Fraction(1, 1)
        a_mat.append(row)
        b_vec.append(Fraction(0, 1) if u in goal_set else caps[u])

    # Active basis rows: one tight tree/cap/goal row per vertex (N x N full-rank basis)
    active_rows: List[int] = []
    for u in range(num_vertices):
        if p_kind[u] == "edge":
            active_rows.append(p_idx[u])
        else:
            active_rows.append(len(edges) + u)
    # Goals have cap 0 in b_vec, so route residual flow at goals onto their h[g] <= 0 row!
    for g in goals:
        dual_z[g] = flow_at[g]

    y_all = dual_y + dual_z
    return a_mat, b_vec, list(mu), h, y_all, active_rows


def build_cyclic_quotient_graph(
    nx: int,
    ny: int,
    modes: int,
) -> Tuple[int, List[int], List[Tuple[int, int, Fraction]], List[Fraction], List[Fraction]]:
    """Build structured cyclic mode-switch quotient graph (Foundation-0/quotient-lp-bounds)."""
    num_v = nx * ny * modes
    edges: List[Tuple[int, int, Fraction]] = []

    def vid(x: int, y: int, md: int) -> int:
        return (x * ny + y) * modes + md

    for x in range(nx):
        for y in range(ny):
            for md in range(modes):
                u = vid(x, y, md)
                edges.append((u, vid((x + 1) % nx, y, md), Fraction(5, 4)))
                edges.append((u, vid((x - 1) % nx, y, md), Fraction(3, 2)))
                edges.append((u, vid(x, (y + 1) % ny, md), Fraction(7, 4)))
                edges.append((u, vid(x, (y - 1) % ny, md), Fraction(1, 1)))
                edges.append((u, vid(x, y, (md + 1) % modes), Fraction(3, 4)))
    goals = [0, vid(nx - 1, ny - 1, modes - 1)]
    mu = [Fraction(1 + (u % 3), 2) for u in range(num_v)]
    caps = [Fraction(20, 1) for _ in range(num_v)]
    return num_v, goals, edges, mu, caps


def run_family2_quotient_lp() -> Dict[str, Any]:
    """Certify N=48 structured cyclic Quotient-LP + seeded vertex/edge obfuscation control."""
    num_v, goals, edges, mu, caps = build_cyclic_quotient_graph(6, 4, 2)
    a_mat, b_vec, c_vec, h_vec, y_vec, act_rows = synthesize_quotient_lp_exact(
        num_v, goals, edges, mu, caps
    )
    cert_orig = verify_lp_primal_dual_q(
        a_mat, b_vec, c_vec, h_vec, y_vec, "max_le", active_rows=act_rows
    )
    sparse_orig = verify_quotient_lp_sparse_q(
        num_v, goals, edges, mu, caps, h_vec, y_vec[:len(edges)], y_vec[len(edges):]
    )
    # Vertex & edge permutation obfuscation (re-synthesize on obfuscated graph from scratch!)
    v_perm = seeded_perm(num_v, 154048)
    inv_v = [0] * num_v
    for new_u, old_u in enumerate(v_perm):
        inv_v[old_u] = new_u
    e_perm = seeded_perm(len(edges), 154049)
    p_edges = [(inv_v[edges[ei][0]], inv_v[edges[ei][1]], edges[ei][2]) for ei in e_perm]
    p_goals = sorted(inv_v[g] for g in goals)
    p_mu = [mu[v_perm[new_u]] for new_u in range(num_v)]
    p_caps = [caps[v_perm[new_u]] for new_u in range(num_v)]
    pa, pb, pc, ph, py, pact = synthesize_quotient_lp_exact(
        num_v, p_goals, p_edges, p_mu, p_caps
    )
    cert_perm = verify_lp_primal_dual_q(pa, pb, pc, ph, py, "max_le", active_rows=pact)
    obj_orig = parse_q_str(cert_orig["dual_obj"])
    obj_perm = parse_q_str(cert_perm["dual_obj"])
    retention = verify_retention_gate_q(obj_perm, obj_orig, Fraction(1, 2))
    return {
        "family": "F2_QUOTIENT_LP_1LIPSCHITZ_FARKAS_FLOW",
        "upstream_repo": QUOTIENT_LP_REPO,
        "upstream_main_commit": QUOTIENT_LP_MAIN_SHA,
        "upstream_pr5_commit": QUOTIENT_LP_PR5_SHA,
        "num_vertices": num_v,
        "num_edges": len(edges),
        "orig_check": cert_orig,
        "sparse_check": sparse_orig,
        "obfuscated_check": {
            "seed_vertices": 154048,
            "seed_edges": 154049,
            "primal_obj": cert_perm["primal_obj"],
            "dual_obj": cert_perm["dual_obj"],
            "active_support_rank": cert_perm["active_support_rank"],
            "bound_retention": fmt_q(retention),
        },
    }


def run_family3_audit010_farkas() -> Dict[str, Any]:
    """Certify Track S149 AUDIT-010 zero-log Farkas infeasibility + local feasibility + Holder comma."""
    # Boxes at k in {0,1,2,3}: [355/113, 4], [2, 3], [2, 3], [355/113, 4]
    lows = [Fraction(355, 113), Fraction(2, 1), Fraction(2, 1), Fraction(355, 113)]
    highs = [Fraction(4, 1), Fraction(3, 1), Fraction(3, 1), Fraction(4, 1)]
    a_mat: List[List[Fraction]] = []
    b_vec: List[Fraction] = []
    for k in range(4):
        a_mat.append([Fraction(1, 1), Fraction(k, 1)])
        b_vec.append(highs[k])
    for k in range(4):
        a_mat.append([Fraction(-1, 1), Fraction(-k, 1)])
        b_vec.append(-lows[k])
    # Exact integer Farkas ray y: upper k=1,2 and lower k=0,3 -> A^T y = 0, b^T y = -32/113 < 0
    y_global = [
        Fraction(0, 1), Fraction(1, 1), Fraction(1, 1), Fraction(0, 1),
        Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1),
    ]
    farkas_cert = verify_farkas_infeasibility_q(a_mat, b_vec, y_global)

    local_witnesses = [
        ("subcone_012", (0, 1, 2), Fraction(355, 113), Fraction(-16, 113)),
        ("subcone_123", (1, 2, 3), Fraction(307, 113), Fraction(16, 113)),
    ]
    local_out: Dict[str, Any] = {}
    for label, idxs, a0, a1 in local_witnesses:
        vals = verify_local_subcone_q(lows, highs, idxs, a0, a1)
        local_out[label] = {"alpha0": fmt_q(a0), "alpha1": fmt_q(a1), "values": vals}

    holder_lhs = 3 ** 53
    holder_rhs = 1 << 84
    holder_gap = holder_lhs - holder_rhs
    return {
        "family": "F3_TRACK_S149_AUDIT010_ZERO_LOG_FARKAS",
        "zu_chongzhi_global_farkas": farkas_cert,
        "local_3node_feasible_witnesses": local_out,
        "holder_comma_53tet": {
            "three_pow_53": str(holder_lhs),
            "two_pow_84": str(holder_rhs),
            "positive_gap": str(holder_gap),
        },
    }


def build_structured_integer_system(dim: int) -> Tuple[List[List[int]], List[int]]:
    """Build well-conditioned diagonally dominant integer basis system of dimension dim."""
    a_rows: List[List[int]] = []
    b_vec: List[int] = []
    for i in range(dim):
        row: List[int] = []
        rhs = 0
        for j in range(dim):
            val = (dim * dim + 3 * i + 1) if i == j else (((i + 2) * (j + 1)) % 7) - 3
            row.append(val)
            rhs += val * (j + 1)
        a_rows.append(row)
        b_vec.append(rhs)
    return a_rows, b_vec


def build_deterministic_certificate() -> Dict[str, Any]:
    """Build 100% deterministic pure-Z/Q certificate (zero timings, zero floats)."""
    source_text = Path(__file__).read_text(encoding="utf-8")
    ast_purity = verify_ast_purity(source_text)
    payload: Dict[str, Any] = {
        "schema": SCHEMA_CERT,
        "energy_power_status": ENERGY_POWER_STATUS,
        "prereg_ref": "notes/portals_wave11_2026_11_25/PREREG_WAVE11_FRONTIER_SYNTHESIS.md",
        "ast_purity_self_audit": ast_purity,
        "family1_delsarte": run_family1_delsarte(),
        "family2_quotient_lp": run_family2_quotient_lp(),
        "family3_audit010_farkas": run_family3_audit010_farkas(),
        "square_root_guard_check": {"isqrt_10000": isqrt(10000), "gcd_355_113": gcd(355, 113)},
    }
    check_json_tree_clean(payload)
    payload_sha = sha256_json(payload)
    cert: Dict[str, Any] = {
        "schema": SCHEMA_CERT,
        "payload": payload,
        "payload_sha256": payload_sha,
    }
    cert["certificate_sha256"] = sha256_json(cert)
    return cert


def check_certificate_artifact(cert_path: Path) -> Dict[str, Any]:
    """Fail-closed live recomputation and cryptographic check of deterministic certificate."""
    disk = load_strict_json(cert_path)
    require_ok(disk.get("schema") == SCHEMA_CERT, "CERT_SCHEMA_MISMATCH")
    require_ok(isinstance(disk.get("payload"), dict), "CERT_PAYLOAD_NOT_DICT")
    payload = disk["payload"]
    require_ok(payload.get("energy_power_status") == ENERGY_POWER_STATUS, "CERT_ENERGY_STATUS_BAD")
    require_ok(disk.get("payload_sha256") == sha256_json(payload), "CERT_PAYLOAD_SHA_MISMATCH")
    body = {"schema": disk["schema"], "payload": payload, "payload_sha256": disk["payload_sha256"]}
    require_ok(disk.get("certificate_sha256") == sha256_json(body), "CERT_SHA_MISMATCH")
    fresh = build_deterministic_certificate()
    require_ok(fresh["certificate_sha256"] == disk["certificate_sha256"], "CERT_LIVE_RECOMPUTE_MISMATCH")
    return fresh


def run_cs08_benchmark(repeats: int = 5) -> Dict[str, Any]:
    """Run live CS-08 wall-clock benchmark (pure-int perf_counter_ns, <= 300 s, W11-OBS-7 control)."""
    require_ok(type(repeats) is int and repeats >= 1, "BAD_REPEATS")
    t_total_start = time.perf_counter_ns()

    # 1. Scaling comparison: fangcheng_solve_z vs naive_dense_fraction_solve_q vs O(n^2) verify
    linear_scaling: List[Dict[str, Any]] = []
    for dim in (12, 16, 20):
        a_int, b_int = build_structured_integer_system(dim)
        a_q = [[Fraction(v, 1) for v in row] for row in a_int]
        b_q = [Fraction(v, 1) for v in b_int]

        t0 = time.perf_counter_ns()
        sol_fc: List[Fraction] = []
        for _ in range(repeats):
            sol_fc = fangcheng_solve_z(a_int, b_int)
        t_fc_ns = max(1, time.perf_counter_ns() - t0)

        t1 = time.perf_counter_ns()
        sol_naive: List[Fraction] = []
        for _ in range(repeats):
            sol_naive = naive_dense_fraction_solve_q(a_q, b_q)
        t_naive_ns = max(1, time.perf_counter_ns() - t1)

        t2 = time.perf_counter_ns()
        for _ in range(repeats):
            verify_linear_residual_q(a_int, b_int, sol_fc)
        t_verify_ns = max(1, time.perf_counter_ns() - t2)

        verify_linear_residual_q(a_int, b_int, sol_naive)
        linear_scaling.append({
            "dim": dim,
            "repeats": repeats,
            "fangcheng_total_ns": t_fc_ns,
            "naive_dense_fraction_total_ns": t_naive_ns,
            "exact_residual_verify_total_ns": t_verify_ns,
            "fangcheng_vs_naive_speedup_q": fmt_q(Fraction(t_naive_ns, t_fc_ns)),
            "verify_vs_naive_speedup_q": fmt_q(Fraction(t_naive_ns, t_verify_ns)),
            "verify_vs_fangcheng_speedup_q": fmt_q(Fraction(t_fc_ns, t_verify_ns)),
        })

    # 2. Structured LP certificate verification (sparse O(nnz) & dense) vs active-basis solve (N=48)
    num_v, goals, edges, mu, caps = build_cyclic_quotient_graph(6, 4, 2)
    q_a, q_b, q_c, q_h, q_y, q_act = synthesize_quotient_lp_exact(num_v, goals, edges, mu, caps)
    q_dual_y = q_y[:len(edges)]
    q_dual_z = q_y[len(edges):]
    q_sub_q = [q_a[r] for r in q_act]
    q_sub_b_q = [q_b[r] for r in q_act]
    q_sub_b_int: List[int] = []
    q_sub_int_rhs_aligned: List[List[int]] = []
    for r in q_act:
        row_lcm = 1
        for val in q_a[r]:
            row_lcm = lcm_int(row_lcm, val.denominator)
        row_lcm = lcm_int(row_lcm, q_b[r].denominator)
        q_sub_b_int.append(q_b[r].numerator * (row_lcm // q_b[r].denominator))
        q_sub_int_rhs_aligned.append([val.numerator * (row_lcm // val.denominator) for val in q_a[r]])

    t_qsp0 = time.perf_counter_ns()
    for _ in range(repeats):
        verify_quotient_lp_sparse_q(num_v, goals, edges, mu, caps, q_h, q_dual_y, q_dual_z)
    t_q_sparse_ns = max(1, time.perf_counter_ns() - t_qsp0)

    t_qv0 = time.perf_counter_ns()
    for _ in range(repeats):
        verify_lp_primal_dual_q(q_a, q_b, q_c, q_h, q_y, "max_le")
    t_q_dense_verify_ns = max(1, time.perf_counter_ns() - t_qv0)

    t_qfc0 = time.perf_counter_ns()
    sol_q_fc: List[Fraction] = []
    for _ in range(repeats):
        sol_q_fc = fangcheng_solve_z(q_sub_int_rhs_aligned, q_sub_b_int)
    t_q_fc_ns = max(1, time.perf_counter_ns() - t_qfc0)

    t_qn0 = time.perf_counter_ns()
    sol_q_naive: List[Fraction] = []
    for _ in range(repeats):
        sol_q_naive = naive_dense_fraction_solve_q(q_sub_q, q_sub_b_q)
    t_q_naive_ns = max(1, time.perf_counter_ns() - t_qn0)

    verify_linear_residual_q(q_sub_int_rhs_aligned, q_sub_b_int, sol_q_fc)
    verify_linear_residual_q(q_sub_int_rhs_aligned, q_sub_b_int, sol_q_naive)

    # 3. W11-OBS-7 Tractable Small-Instance Slowdown Control (N=6 trivial quotient)
    s_nv, s_goals, s_edges, s_mu, s_caps = build_cyclic_quotient_graph(3, 1, 2)
    ctrl_reps = repeats * 10
    rev_small: List[List[Tuple[int, Fraction]]] = [[] for _ in range(s_nv)]
    for u, v, w in s_edges:
        rev_small[v].append((u, w))
    t_dir0 = time.perf_counter_ns()
    for _ in range(ctrl_reps):
        dist = list(s_caps)
        dq: deque[int] = deque(s_goals)
        for g in s_goals:
            dist[g] = Fraction(0, 1)
        while dq:
            vv = dq.popleft()
            dv = dist[vv]
            for uu, ww in rev_small[vv]:
                cand = dv + ww
                if cand < dist[uu]:
                    dist[uu] = cand
                    dq.append(uu)
    t_direct_small_ns = max(1, time.perf_counter_ns() - t_dir0)

    t_cert0 = time.perf_counter_ns()
    for _ in range(ctrl_reps):
        sa, sb, sc, sh, sy, sact = synthesize_quotient_lp_exact(s_nv, s_goals, s_edges, s_mu, s_caps)
        verify_lp_primal_dual_q(sa, sb, sc, sh, sy, "max_le", active_rows=sact)
    t_certified_small_ns = max(1, time.perf_counter_ns() - t_cert0)

    t_total_ns = max(1, time.perf_counter_ns() - t_total_start)
    payload: Dict[str, Any] = {
        "schema": SCHEMA_BENCH,
        "energy_power_status": ENERGY_POWER_STATUS,
        "cs08_limit_ns": CS08_LIMIT_NS,
        "total_benchmark_ns": t_total_ns,
        "within_cs08_limit": t_total_ns <= CS08_LIMIT_NS,
        "repeats": repeats,
        "linear_basis_scaling": linear_scaling,
        "quotient_lp_n48_comparison": {
            "num_vertices": num_v,
            "num_edges": len(edges),
            "repeats": repeats,
            "sparse_farkas_verify_total_ns": t_q_sparse_ns,
            "dense_lp_verify_total_ns": t_q_dense_verify_ns,
            "active_basis_fangcheng_total_ns": t_q_fc_ns,
            "active_basis_naive_fraction_total_ns": t_q_naive_ns,
            "fangcheng_vs_naive_speedup_q": fmt_q(Fraction(t_q_naive_ns, t_q_fc_ns)),
            "sparse_verify_vs_naive_speedup_q": fmt_q(Fraction(t_q_naive_ns, t_q_sparse_ns)),
            "sparse_verify_vs_fangcheng_speedup_q": fmt_q(Fraction(t_q_fc_ns, t_q_sparse_ns)),
            "sparse_verify_vs_dense_verify_speedup_q": fmt_q(Fraction(t_q_dense_verify_ns, t_q_sparse_ns)),
        },
        "w11_obs7_tractable_slowdown_control": {
            "num_vertices": s_nv,
            "num_edges": len(s_edges),
            "repeats": ctrl_reps,
            "direct_spfa_eval_total_ns": t_direct_small_ns,
            "full_certified_pipeline_total_ns": t_certified_small_ns,
            "certified_over_direct_slowdown_q": fmt_q(Fraction(t_certified_small_ns, t_direct_small_ns)),
            "slowdown_observed": t_certified_small_ns > t_direct_small_ns,
        },
    }
    check_json_tree_clean(payload)
    payload_sha = sha256_json(payload)
    bench: Dict[str, Any] = {
        "schema": SCHEMA_BENCH,
        "payload": payload,
        "payload_sha256": payload_sha,
    }
    bench["benchmark_sha256"] = sha256_json(bench)
    return bench


def check_benchmark_artifact(bench_path: Path) -> Dict[str, Any]:
    """Fail-closed validation of CS-08 timing benchmark receipt (no floats, <= 300 s)."""
    disk = load_strict_json(bench_path)
    require_ok(disk.get("schema") == SCHEMA_BENCH, "BENCH_SCHEMA_MISMATCH")
    require_ok(isinstance(disk.get("payload"), dict), "BENCH_PAYLOAD_NOT_DICT")
    payload = disk["payload"]
    require_ok(payload.get("energy_power_status") == ENERGY_POWER_STATUS, "BENCH_ENERGY_STATUS_BAD")
    require_ok(disk.get("payload_sha256") == sha256_json(payload), "BENCH_PAYLOAD_SHA_MISMATCH")
    body = {"schema": disk["schema"], "payload": payload, "payload_sha256": disk["payload_sha256"]}
    require_ok(disk.get("benchmark_sha256") == sha256_json(body), "BENCH_SHA_MISMATCH")
    total_ns = payload.get("total_benchmark_ns")
    require_ok(type(total_ns) is int and 0 < total_ns <= CS08_LIMIT_NS, "BENCH_CS08_TIME_BAD")
    require_ok(payload.get("within_cs08_limit") is True, "BENCH_CS08_FLAG_FALSE")
    ctrl = payload.get("w11_obs7_tractable_slowdown_control")
    require_ok(isinstance(ctrl, dict), "BENCH_W11_CTRL_MISSING")
    ratio = parse_q_str(ctrl["certified_over_direct_slowdown_q"])
    require_ok(ratio > Fraction(0, 1), "BENCH_RATIO_NONPOSITIVE")
    return disk


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    """Parse CLI arguments."""
    parser = argparse.ArgumentParser(description="Track S154 exact-Q Farkas/Delsarte verifier & benchmark.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path, help="Write deterministic certificate JSON.")
    group.add_argument("--check", type=Path, help="Verify deterministic certificate JSON.")
    group.add_argument("--benchmark", type=Path, help="Run live CS-08 timing benchmark and write JSON.")
    group.add_argument("--check-bench", type=Path, help="Verify CS-08 timing benchmark JSON receipt.")
    parser.add_argument("--repeats", type=int, default=5, help="Benchmark repeat count (default: 5).")
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entrypoint returning 0 on PASS, 2 on fail-closed S154Error."""
    args = parse_args(argv)
    try:
        if args.write is not None:
            cert = build_deterministic_certificate()
            args.write.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            print(json.dumps({"status": "WROTE_CERT", "certificate_sha256": cert["certificate_sha256"]}))
            return 0
        if args.check is not None:
            cert = check_certificate_artifact(args.check)
            print(json.dumps({"status": "PASS_CERT", "certificate_sha256": cert["certificate_sha256"]}))
            return 0
        if args.benchmark is not None:
            bench = run_cs08_benchmark(repeats=args.repeats)
            args.benchmark.write_text(json.dumps(bench, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            print(json.dumps({"status": "WROTE_BENCH", "benchmark_sha256": bench["benchmark_sha256"]}))
            return 0
        if args.check_bench is not None:
            bench = check_benchmark_artifact(args.check_bench)
            print(json.dumps({"status": "PASS_BENCH", "benchmark_sha256": bench["benchmark_sha256"]}))
            return 0
        cert = build_deterministic_certificate()
        print(json.dumps(cert, indent=2, sort_keys=True))
        return 0
    except S154Error as exc:
        print(f"FAIL_CLOSED: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
