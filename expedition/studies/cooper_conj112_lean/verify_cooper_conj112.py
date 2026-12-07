#!/usr/bin/env python3
"""Independent zero-shared-code exact Python oracle & Lean 4.36.0 verifier for
Shaun Cooper's Conjecture 11.2 (arXiv:2302.00757v2, Section 11.1).

Strictly pure Python standard library (zero floats, zero bare asserts):
  - Exact integer arithmetic & Dedekind psi / projective line / Sturm bounds
  - Exact integer ellipsoid lattice theta function (zero float sqrt) + N=4621
    scaling counterexample verification
  - Independent exact q-series vanishing to >= 2x every Sturm bound:
      G3base = 0 over Z up to q^60  (30x B(2, 11) = 2)
      G3     = 0 mod 9  up to q^240 ( 2x B(30, 33) = 120)
      G5Luc  = 0 mod 5  up to q^120 ( 2x B(10, 55) = 60)
      G5     = 0 mod 25 up to q^800 (>2x B(66, 55) = 396)
  - Exact integer recurrence T_11(0..600), modular parametrization U_1 = T_11(X_1),
    and direct verification of both congruences on all verified indices
  - Hardened Lean 4.36.0 static lexer/AST audit + isolated live build,
    -DwarningAsError=true, VerifyAxioms, FullEnvAudit (Lean.collectAxioms),
    and leanchecker --fresh
  - 12 built-in R5 negative controls & deterministic STAGE1 receipt parity
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

STUDY_ID = "cooper_conj112_lean"
SCHEMA_VERDICT = "cooper_conj112_lean.stage1_verdict.v1"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_PUBLIC_THEOREMS = 274

LEAN_SUBMODULES = (
    "SturmBounds.lean",
    "FormalSeries.lean",
    "KroneckerCert.lean",
    "SeriesDefs.lean",
    "QSeriesVanishing.lean",
    "CooperConj112Bridge.lean",
)

LEAN_ROOT_FILES = (
    "CooperConj112.lean",
    "VerifyAxioms.lean",
)

EXPECTED_LEAN_IMPORTS = (
    "import CooperConj112.SturmBounds",
    "import CooperConj112.FormalSeries",
    "import CooperConj112.KroneckerCert",
    "import CooperConj112.SeriesDefs",
    "import CooperConj112.QSeriesVanishing",
    "import CooperConj112.CooperConj112Bridge",
)

FORBIDDEN_LEAN_IDENT_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "native_decide",
    "grind",
    "bv_decide",
    "set_option",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "ofReduceBool",
    "reduceBool",
    "Classical.choice",
    "Classical.propDecidable",
    "Classical.byContradiction",
)

FORBIDDEN_LEAN_PHRASES = (
    "#eval",
    "#axiom",
    "#print axioms",
    "import Lean",
    "import Mathlib",
)

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
ALLOWED_TOP_LAKEFILE_KEYS = frozenset({"name", "version", "defaultTargets"})
EXPECTED_LAKEFILE_LIBS = ("CooperConj112", "VerifyAxioms")

N3_COEFFS = (0, 1, 2, 1, 1, 0, 1)
P5_COEFFS = (1, 4, 3, 3, 4)
P5P_COEFFS = (4, 1, 4, 1)
R25_COEFFS = (
    0, 0, 0, 3, 0, 1, 2, 1, 2, 4, 3, 0, 4, 4, 1, 4, 1, 1, 4, 4, 2, 2, 4, 2, 1
)

EXPECTED_T11_FIRST25 = (
    1,
    4,
    28,
    268,
    3004,
    36784,
    476476,
    6418192,
    88986172,
    1261473136,
    18200713168,
    266393373712,
    3945664966204,
    59029237351504,
    890697897694192,
    13539585443232688,
    207149418061499452,
    3187355160332835184,
    49290960047575223824,
    765703166164798253392,
    11942954150484810224464,
    186961304703558932109376,
    2936528512235423551089232,
    46262852117767932211617472,
    730862143337324355495771196,
)

PRINT_AXIOMS_NONE_RE = re.compile(
    r"^'CooperConj112\.([A-Za-z0-9_']+)' does not depend on any axioms$"
)
PRINT_AXIOMS_LIST_RE = re.compile(
    r"^'CooperConj112\.([A-Za-z0-9_']+)' depends on axioms: \[([A-Za-z0-9_., ]+)\]$"
)
FULL_ENV_AUDIT_RE = re.compile(
    r"^FullEnvAudit: total=(\d+) pub=(\d+) priv=(\d+) zero=(\d+) "
    r"propext=(\d+) quot=(\d+) choice_leaks=(\d+) bad_other=(\d+)$"
)
PUBLIC_THEOREM_RE = re.compile(r"(?m)^theorem\s+([A-Za-z0-9_']+)")
PRINT_AXIOMS_DIRECTIVE_RE = re.compile(
    r"^#print\s+axioms\s+CooperConj112\.([A-Za-z0-9_']+)\s*$"
)

FULL_ENV_AUDIT_SCRIPT = """import Lean
import CooperConj112

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut total := 0
  let mut pubCount := 0
  let mut privCount := 0
  let mut choiceLeaks : Array Name := #[]
  let mut badOther : Array (Name × List Name) := #[]
  let mut propextOnly : Nat := 0
  let mut quotOnly : Nat := 0
  let mut literalZero : Nat := 0
  for (name, _) in env.constants.map₁.toList do
    let s := name.toString
    if s.startsWith "CooperConj112." || s.startsWith "_private.CooperConj112." then
      total := total + 1
      if s.startsWith "_private." then privCount := privCount + 1 else pubCount := pubCount + 1
      let axs := (← collectAxioms name).toList
      if axs.isEmpty then
        literalZero := literalZero + 1
      else
        if axs.contains ``Classical.choice then
          choiceLeaks := choiceLeaks.push name
        let bad := axs.filter (fun a => a != ``propext && a != ``Quot.sound)
        if !bad.isEmpty then
          badOther := badOther.push (name, bad)
        else if axs.contains ``Quot.sound then
          quotOnly := quotOnly + 1
        else
          propextOnly := propextOnly + 1
  IO.println s!"FullEnvAudit: total={total} pub={pubCount} priv={privCount} zero={literalZero} propext={propextOnly} quot={quotOnly} choice_leaks={choiceLeaks.size} bad_other={badOther.size}"
"""


class GuardError(ValueError):
    """Fail-closed guard exception carrying a stable semantic error code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise GuardError(code, detail)


def require_exact_int(val: Any, code: str, label: str) -> int:
    require(type(val) is int, code, f"{label} must be exact int, got {type(val).__name__}")
    return val


def exact_div(num: int, den: int, code: str, label: str) -> int:
    require(den != 0 and num % den == 0, code, f"{label}: {num} not divisible by {den}")
    return num // den


def read_lf_utf8(path: Path) -> str:
    raw = path.read_bytes()
    require(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte found in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GuardError("INVALID_UTF8", f"{path.name}: {exc}") from exc


def parse_strict_json(text: str) -> Any:
    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for key, value in pairs:
            require(key not in out, "JSON_DUPLICATE_KEY", f"Duplicate JSON key: {key}")
            out[key] = value
        return out

    def _reject_float(token: str) -> Any:
        raise GuardError("JSON_FLOAT_FORBIDDEN", f"Float literal forbidden in JSON: {token}")

    def _reject_const(token: str) -> Any:
        raise GuardError("JSON_NONFINITE", f"Non-finite constant forbidden in JSON: {token}")

    try:
        return json.loads(
            text,
            object_pairs_hook=_no_dup_pairs,
            parse_float=_reject_float,
            parse_constant=_reject_const,
        )
    except GuardError:
        raise
    except json.JSONDecodeError as exc:
        raise GuardError("JSON_SYNTAX_ERROR", str(exc)) from exc


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("utf-8")


# ---------------------------------------------------------------------------
# Section 1: Exact Arithmetic, Dedekind psi, Projective Line, and Sturm Bounds
# ---------------------------------------------------------------------------


def prime_factors_distinct(n: int) -> list[int]:
    require_exact_int(n, "INT_REQUIRED", "n")
    require(n >= 1, "POSITIVE_INT_REQUIRED", f"n must be >= 1, got {n}")
    rem = n
    factors: list[int] = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            factors.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        factors.append(rem)
    return factors


def dedekind_psi(n: int) -> int:
    factors = prime_factors_distinct(n)
    val = n
    for p in factors:
        val = (val // p) * (p + 1)
    return val


def euler_phi(n: int) -> int:
    factors = prime_factors_distinct(n)
    val = n
    for p in factors:
        val = (val // p) * (p - 1)
    return val


def projective_line_card(n: int) -> int:
    """Direct enumeration of |P^1(Z/nZ)| = |{(a,b) in (Z/nZ)^2 : gcd(a,b,n)=1}| / phi(n)."""
    phi = euler_phi(n)
    prim = 0
    for a in range(n):
        ga = math.gcd(a, n)
        for b in range(n):
            if math.gcd(ga, b) == 1:
                prim += 1
    return exact_div(prim, phi, "PROJECTIVE_LINE_NON_INT", f"P1({n})")


def verify_projective_line_eq_psi(n: int, expected_psi: int) -> int:
    p1 = projective_line_card(n)
    require(
        p1 == expected_psi,
        "PROJECTIVE_LINE_MISMATCH",
        f"|P^1(Z/{n}Z)|={p1} != expected psi={expected_psi}",
    )
    return p1


def verify_scaling_counterexample(
    n_cex: int = 4621, j_cex: int = 71, k_cex: int = -12
) -> dict[str, Any]:
    lim_cex = math.isqrt(n_cex + 1) + 3
    q_cex = j_cex * j_cex + j_cex * k_cex + 3 * k_cex * k_cex
    exact_j_cex = math.isqrt((12 * n_cex) // 11)
    exact_k_cex = math.isqrt((4 * n_cex) // 11)
    require(
        q_cex == n_cex and abs(j_cex) > lim_cex and abs(j_cex) <= exact_j_cex and abs(k_cex) <= exact_k_cex,
        "SCALING_CEX_FAIL",
        f"Invalid scaling counterexample (N={n_cex}, j={j_cex}, k={k_cex}, Q={q_cex}, lim={lim_cex})",
    )
    return {
        "N": n_cex,
        "heuristic_lim": lim_cex,
        "missed_point": [j_cex, k_cex],
        "exact_J_bound": exact_j_cex,
        "exact_K_bound": exact_k_cex,
    }


def sturm_bound(weight_k: int, level_n: int) -> int:
    require_exact_int(weight_k, "INT_REQUIRED", "weight_k")
    require(weight_k >= 0, "NONNEG_WEIGHT_REQUIRED", f"weight_k={weight_k}")
    psi = dedekind_psi(level_n)
    return (weight_k * psi) // 12


def verify_sturm_bounds(
    levels: tuple[int, int, int] = (11, 33, 55),
    weights: tuple[int, int, int, int] = (2, 30, 10, 66),
) -> dict[str, Any]:
    l11, l33, l55 = levels
    w_base, w_g3, w_g5luc, w_g5 = weights
    psi11 = dedekind_psi(l11)
    psi33 = dedekind_psi(l33)
    psi55 = dedekind_psi(l55)
    require(psi11 == 12, "STURM_LEVEL_MISMATCH", f"psi({l11})={psi11} != 12")
    require(psi33 == 48, "STURM_LEVEL_MISMATCH", f"psi({l33})={psi33} != 48")
    require(psi55 == 72, "STURM_LEVEL_MISMATCH", f"psi({l55})={psi55} != 72")

    verify_projective_line_eq_psi(l11, psi11)
    verify_projective_line_eq_psi(l33, psi33)
    verify_projective_line_eq_psi(l55, psi55)

    b_g3base = sturm_bound(w_base, l11)
    b_g3 = sturm_bound(w_g3, l33)
    b_g5luc = sturm_bound(w_g5luc, l55)
    b_g5 = sturm_bound(w_g5, l55)
    require(b_g3base == 2, "STURM_BOUND_MISMATCH", f"B({w_base},{l11})={b_g3base} != 2")
    require(b_g3 == 120, "STURM_BOUND_MISMATCH", f"B({w_g3},{l33})={b_g3} != 120")
    require(b_g5luc == 60, "STURM_BOUND_MISMATCH", f"B({w_g5luc},{l55})={b_g5luc} != 60")
    require(b_g5 == 396, "STURM_BOUND_MISMATCH", f"B({w_g5},{l55})={b_g5} != 396")

    cex = verify_scaling_counterexample()

    return {
        "psi": {"11": psi11, "33": psi33, "55": psi55},
        "projective_line_matches_psi": True,
        "bounds": {
            "G3base_M2_Gamma0_11": b_g3base,
            "G3_M30_Gamma0_33": b_g3,
            "G5Luc_M10_Gamma0_55": b_g5luc,
            "G5_M66_Gamma0_55": b_g5,
        },
        "scaling_counterexample_N4621": cex,
    }


# ---------------------------------------------------------------------------
# Section 2: Exact Integer Power Series Arithmetic (Zero Shared Code w/ Lean)
# ---------------------------------------------------------------------------


def poly_add(a: list[int], b: list[int], m: int | None = None) -> list[int]:
    if m is None:
        return [x + y for x, y in zip(a, b)]
    return [(x + y) % m for x, y in zip(a, b)]


def poly_sub(a: list[int], b: list[int], m: int | None = None) -> list[int]:
    if m is None:
        return [x - y for x, y in zip(a, b)]
    return [(x - y) % m for x, y in zip(a, b)]


def poly_scale(c: int, a: list[int], m: int | None = None) -> list[int]:
    if m is None:
        return [c * x for x in a]
    return [(c * x) % m for x in a]


def poly_mul(a: list[int], b: list[int], n_max: int, m: int | None = None) -> list[int]:
    """Direct Cauchy convolution (independent of Lean's Kronecker base-B engine)."""
    out = [0] * (n_max + 1)
    nz_b = [(j, b[j]) for j in range(n_max + 1) if b[j]]
    for i in range(n_max + 1):
        ai = a[i]
        if ai:
            limit = n_max - i
            for j, bj in nz_b:
                if j > limit:
                    break
                out[i + j] += ai * bj
    if m is not None:
        return [x % m for x in out]
    return out


def poly_pow(a: list[int], exp: int, n_max: int, m: int | None = None) -> list[int]:
    res = [0] * (n_max + 1)
    res[0] = 1
    base = list(a)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, n_max, m)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base, n_max, m)
    return res


def poly_stretch(a: list[int], step: int, n_max: int) -> list[int]:
    out = [0] * (n_max + 1)
    for i in range(n_max // step + 1):
        out[step * i] = a[i]
    return out


def poly_inv_unit(u: list[int], n_max: int) -> list[int]:
    """Exact integer inverse of a power series with u[0] == 1."""
    require(u[0] == 1, "NOT_UNIT_SERIES", f"Expected u[0] == 1, got {u[0]}")
    inv = [0] * (n_max + 1)
    inv[0] = 1
    for k in range(1, n_max + 1):
        s = 0
        for i in range(1, k + 1):
            ui = u[i]
            if ui:
                s += ui * inv[k - i]
        inv[k] = -s
    return inv


def theta_f_series(
    n_max: int, j_max: int | None = None, k_max: int | None = None
) -> list[int]:
    """Exact theta series f(q) = sum_{j,k in Z} q^{j^2 + j*k + 3*k^2} using exact integer isqrt."""
    require_exact_int(n_max, "INT_REQUIRED", "n_max")
    require(n_max >= 0, "NONNEG_N_REQUIRED", f"n_max={n_max}")
    j_lim = math.isqrt((12 * n_max) // 11) if j_max is None else require_exact_int(j_max, "INT_REQUIRED", "j_max")
    k_lim = math.isqrt((4 * n_max) // 11) if k_max is None else require_exact_int(k_max, "INT_REQUIRED", "k_max")
    require(
        j_lim >= 0 and k_lim >= 0
        and 11 * (j_lim + 1) * (j_lim + 1) > 12 * n_max
        and 11 * (k_lim + 1) * (k_lim + 1) > 4 * n_max,
        "ELLIPSOID_BOX_INCOMPLETE",
        f"Box ({j_lim}, {k_lim}) fails exact ellipsoid completion at N={n_max}",
    )
    f = [0] * (n_max + 1)
    for j in range(-j_lim, j_lim + 1):
        jj = j * j
        for k in range(-k_lim, k_lim + 1):
            val = jj + j * k + 3 * k * k
            if val <= n_max:
                f[val] += 1
    return f


def euler_phi_series(n_max: int, m: int | None = None) -> list[int]:
    """Exact truncated Euler product prod_{r=1}^{n_max} (1 - q^r) via O(N^2) sparse update."""
    p = [0] * (n_max + 1)
    p[0] = 1
    if m is None:
        for r in range(1, n_max + 1):
            for k in range(n_max, r - 1, -1):
                p[k] -= p[k - r]
    else:
        for r in range(1, n_max + 1):
            for k in range(n_max, r - 1, -1):
                p[k] = (p[k] - p[k - r]) % m
    return p


def compute_u1_v1(n_max: int, m: int | None = None) -> tuple[list[int], list[int]]:
    f = theta_f_series(n_max)
    if m is not None:
        f = [x % m for x in f]
    u1 = poly_mul(f, f, n_max, m)
    e1 = euler_phi_series(n_max, m)
    e1_2 = poly_mul(e1, e1, n_max, m)
    e11 = poly_stretch(e1, 11, n_max)
    e11_2 = poly_mul(e11, e11, n_max, m)
    eprod = poly_mul(e1_2, e11_2, n_max, m)
    v1 = [0] + eprod[:n_max]
    return u1, v1


def e2_11_x5_series(n_max: int) -> list[int]:
    """Exact 5 * E_{2,11}(q) = 5 + 12 * sum_{n>=1} (sigma_1(n) - 11 sigma_1(n/11)) q^n."""
    sigma1 = [0] * (n_max + 1)
    for d in range(1, n_max + 1):
        for mult in range(d, n_max + 1, d):
            sigma1[mult] += d
    out = [0] * (n_max + 1)
    out[0] = 5
    for n in range(1, n_max + 1):
        val = sigma1[n]
        if n % 11 == 0:
            val -= 11 * sigma1[n // 11]
        out[n] = 12 * val
    return out


def eval_homog_poly(
    coeffs: tuple[int, ...],
    deg: int,
    v_series: list[int],
    u_series: list[int],
    n_max: int,
    m: int,
) -> list[int]:
    v_pows = [[0] * (n_max + 1) for _ in range(len(coeffs))]
    v_pows[0][0] = 1
    for i in range(1, len(coeffs)):
        v_pows[i] = poly_mul(v_pows[i - 1], v_series, n_max, m)
    u_pows = [[0] * (n_max + 1) for _ in range(deg + 1)]
    u_pows[0][0] = 1
    for i in range(1, deg + 1):
        u_pows[i] = poly_mul(u_pows[i - 1], u_series, n_max, m)
    acc = [0] * (n_max + 1)
    for i, c in enumerate(coeffs):
        if c:
            term = poly_mul(v_pows[i], u_pows[deg - i], n_max, m)
            if c != 1:
                term = poly_scale(c, term, m)
            acc = poly_add(acc, term, m)
    return acc


def check_u1_sub_v1_mod3(u1: list[int], v1: list[int], n_max: int) -> None:
    for i in range(n_max + 1):
        target = 1 if i == 0 else 0
        require(
            (u1[i] - v1[i] - target) % 3 == 0,
            "U1_SUB_V1_MOD3_FAIL",
            f"(U1 - V1 - 1)[{i}] mod 3 != 0",
        )


def verify_g3base_vanishing(
    n_max: int = 60,
    sturm_b: int = 2,
    tamper: tuple[int, int] | None = None,
) -> dict[str, Any]:
    require(n_max > sturm_b, "HORIZON_BELOW_STURM", f"n_max={n_max} <= sturm_b={sturm_b}")
    u1, v1 = compute_u1_v1(n_max, m=None)
    e2x5 = e2_11_x5_series(n_max)
    g3base = [5 * u1[i] - e2x5[i] - 8 * v1[i] for i in range(n_max + 1)]
    if tamper is not None:
        idx, delta = tamper
        g3base[idx] += delta
    for i in range(n_max + 1):
        require(g3base[i] == 0, "G3BASE_NONZERO_AT_INDEX", f"G3base[{i}] = {g3base[i]} != 0")
    check_u1_sub_v1_mod3(u1, v1, n_max)
    return {"horizon": n_max, "sturm_bound": sturm_b, "exact_zero_over_Z": True}


def verify_rhs3_identity_mod3(
    n3_coeffs: tuple[int, ...] = N3_COEFFS, n_max: int = 60
) -> None:
    rhs3 = [
        (i // 3) % 3 if i % 3 == 0 else (1 if i % 3 == 1 else (-(i // 3)) % 3)
        for i in range(n_max + 1)
    ]
    one_m_x = [0] * (n_max + 1)
    one_m_x[0], one_m_x[1] = 1, 2
    one_m_x3 = [0] * (n_max + 1)
    one_m_x3[0], one_m_x3[3] = 1, 2
    lhs_id = poly_mul(
        one_m_x,
        poly_mul(poly_mul(one_m_x3, one_m_x3, n_max, 3), rhs3, n_max, 3),
        n_max,
        3,
    )
    for i in range(n_max + 1):
        exp_c = n3_coeffs[i] % 3 if i < len(n3_coeffs) else 0
        require(lhs_id[i] == exp_c, "RHS3_ID_MOD3_FAIL", f"RHS3 id mismatch at X^{i}")


def verify_g3_mod9(
    n_max: int = 240,
    sturm_b: int = 120,
    tamper: tuple[int, int] | None = None,
) -> dict[str, Any]:
    require(n_max > sturm_b, "HORIZON_BELOW_STURM", f"n_max={n_max} <= sturm_b={sturm_b}")
    m = 9
    u1, v1 = compute_u1_v1(n_max, m=m)
    u3 = poly_stretch(u1, 3, n_max)
    v3 = poly_stretch(v1, 3, n_max)
    u1_3 = poly_pow(u1, 3, n_max, m)
    v1_3 = poly_pow(v1, 3, n_max, m)
    u1_6 = poly_mul(u1_3, u1_3, n_max, m)
    u1mv1 = poly_sub(u1, v1, m)
    u3mv3 = poly_sub(u3, v3, m)
    u3mv3_2 = poly_mul(u3mv3, u3mv3, n_max, m)
    d1 = poly_sub(u1_3, v1_3, m)
    d1_2 = poly_mul(d1, d1, n_max, m)
    d1_3 = poly_mul(d1_2, d1, n_max, m)
    denom3 = poly_mul(poly_mul(u1_6, d1_2, n_max, m), u3mv3_2, n_max, m)
    t_a = poly_mul(u1mv1, denom3, n_max, m)
    t_b = poly_mul(poly_mul(d1_3, poly_mul(u3, u1_3, n_max, m), n_max, m), u3mv3_2, n_max, m)
    diff3 = poly_sub(poly_mul(v1_3, u3, n_max, m), poly_mul(u1_3, v3, n_max, m), m)
    t_c = poly_mul(poly_mul(d1_3, diff3, n_max, m), poly_mul(u3, u1mv1, n_max, m), n_max, m)
    num_r = eval_homog_poly(N3_COEFFS, 6, v1, u1, n_max, m)
    t_d = poly_scale(
        3,
        poly_mul(poly_mul(num_r, u1mv1, n_max, m), poly_mul(u1_6, u3mv3_2, n_max, m), n_max, m),
        m,
    )
    g3 = poly_sub(poly_sub(poly_sub(t_a, t_b, m), t_c, m), t_d, m)
    if tamper is not None:
        idx, delta = tamper
        g3[idx] = (g3[idx] + delta) % m
    for i in range(n_max + 1):
        require(g3[i] == 0, "G3_MOD9_NONZERO", f"G3[{i}] mod 9 = {g3[i]} != 0")

    verify_rhs3_identity_mod3(N3_COEFFS, 60)
    return {"horizon": n_max, "sturm_bound": sturm_b, "mod9_zero": True}


def verify_g5luc_mod5(
    n_max: int = 120,
    sturm_b: int = 60,
    tamper: tuple[int, int] | None = None,
) -> dict[str, Any]:
    require(n_max > sturm_b, "HORIZON_BELOW_STURM", f"n_max={n_max} <= sturm_b={sturm_b}")
    m = 5
    u1, v1 = compute_u1_v1(n_max, m=m)
    u5 = poly_stretch(u1, 5, n_max)
    u1_5 = poly_pow(u1, 5, n_max, m)
    p5h1 = eval_homog_poly(P5_COEFFS, 4, v1, u1, n_max, m)
    g5luc = poly_sub(u1_5, poly_mul(p5h1, u5, n_max, m), m)
    if tamper is not None:
        idx, delta = tamper
        g5luc[idx] = (g5luc[idx] + delta) % m
    for i in range(n_max + 1):
        require(g5luc[i] == 0, "G5LUC_MOD5_NONZERO", f"G5Luc[{i}] mod 5 = {g5luc[i]} != 0")
    return {"horizon": n_max, "sturm_bound": sturm_b, "mod5_zero": True}


def verify_r25_table(r25: tuple[int, ...] = R25_COEFFS) -> dict[str, int]:
    require(len(r25) == 25, "R25_LEN_INVALID", f"len(R25)={len(r25)} != 25")
    expected = {0: 0, 5: 1, 10: 3, 15: 4, 20: 2}
    actual: dict[str, int] = {}
    for idx, exp_val in expected.items():
        val = r25[idx] % 5
        require(
            val == exp_val,
            "R25_NONZERO_MULTIPLES_FAIL",
            f"R25[{idx}] mod 5 = {val} != {exp_val}",
        )
        actual[str(idx)] = val
    return actual


def verify_g5_mod25(
    n_max: int = 800,
    sturm_b: int = 396,
    tamper: tuple[int, int] | None = None,
) -> dict[str, Any]:
    require(n_max > sturm_b, "HORIZON_BELOW_STURM", f"n_max={n_max} <= sturm_b={sturm_b}")
    r25_table = verify_r25_table(R25_COEFFS)
    m = 25
    u1, v1 = compute_u1_v1(n_max, m=m)
    u5 = poly_stretch(u1, 5, n_max)
    v5 = poly_stretch(v1, 5, n_max)
    u1_5 = poly_pow(u1, 5, n_max, m)
    v1_5 = poly_pow(v1, 5, n_max, m)
    u1_15 = poly_pow(u1_5, 3, n_max, m)
    u1_20 = poly_mul(u1_15, u1_5, n_max, m)
    u1_25 = poly_mul(u1_20, u1_5, n_max, m)
    u5_4 = poly_pow(u5, 4, n_max, m)
    u5_5 = poly_mul(u5_4, u5, n_max, m)
    u5_9 = poly_mul(u5_5, u5_4, n_max, m)
    p5h1 = eval_homog_poly(P5_COEFFS, 4, v1, u1, n_max, m)
    p5h5 = eval_homog_poly(P5_COEFFS, 4, v5, u5, n_max, m)
    p5ph5 = eval_homog_poly(P5P_COEFFS, 3, v5, u5, n_max, m)
    r25h1 = eval_homog_poly(R25_COEFFS, 24, v1, u1, n_max, m)

    lhs5 = poly_mul(poly_mul(u1_25, u5_4, n_max, m), p5h5, n_max, m)
    t1 = poly_mul(poly_mul(p5h1, u1_20, n_max, m), poly_mul(u5_5, p5h5, n_max, m), n_max, m)
    diff5 = poly_sub(poly_mul(v1_5, u5, n_max, m), poly_mul(u1_5, v5, n_max, m), m)
    t2 = poly_mul(
        poly_mul(p5h1, diff5, n_max, m),
        poly_mul(p5ph5, poly_mul(u1_15, u5_5, n_max, m), n_max, m),
        n_max,
        m,
    )
    t3 = poly_scale(5, poly_mul(r25h1, u5_9, n_max, m), m)
    g5 = poly_sub(poly_sub(poly_sub(lhs5, t1, m), t2, m), t3, m)
    if tamper is not None:
        idx, delta = tamper
        g5[idx] = (g5[idx] + delta) % m
    for i in range(n_max + 1):
        require(g5[i] == 0, "G5_MOD25_NONZERO", f"G5[{i}] mod 25 = {g5[i]} != 0")
    return {
        "horizon": n_max,
        "sturm_bound": sturm_b,
        "mod25_zero": True,
        "r25_multiples_of_5_mod5": r25_table,
    }


# ---------------------------------------------------------------------------
# Section 3: Exact T_11 Recurrence, Direct Congruences & Modular Parametrization
# ---------------------------------------------------------------------------


def compute_T11(max_n: int = 600) -> list[int]:
    require_exact_int(max_n, "INT_REQUIRED", "max_n")
    require(max_n >= 24, "MAX_N_TOO_SMALL", f"max_n={max_n} < 24")
    seq = [0] * (max_n + 1)
    seq[0] = 1
    for n in range(max_n):
        t_n = seq[n]
        t_nm1 = seq[n - 1] if n >= 1 else 0
        t_nm2 = seq[n - 2] if n >= 2 else 0
        rhs = (
            2 * (2 * n + 1) * (5 * n * n + 5 * n + 2) * t_n
            - 8 * n * (7 * n * n + 1) * t_nm1
            + 22 * n * (2 * n - 1) * (n - 1) * t_nm2
        )
        denom = (n + 1) ** 3
        seq[n + 1] = exact_div(rhs, denom, "T11_NON_INTEGER", f"T_11 recurrence at n={n}")
    return seq


def verify_T11_congruences(
    seq: list[int],
    max_n_3: int = 200,
    max_n_5: int = 120,
) -> dict[str, Any]:
    require(
        len(seq) > max(24, 3 * max_n_3, 5 * max_n_5),
        "T11_SEQUENCE_TOO_SHORT",
        f"len(seq)={len(seq)} insufficient for max_n_3={max_n_3}, max_n_5={max_n_5}",
    )
    for i, exp_val in enumerate(EXPECTED_T11_FIRST25):
        require(
            seq[i] == exp_val,
            "T11_FIRST25_MISMATCH",
            f"T_11({i}) = {seq[i]} != {exp_val}",
        )
    for n, val in enumerate(seq):
        require(val % 3 == 1, "T11_MOD3_FAIL", f"T_11({n}) mod 3 = {val % 3} != 1")
        require(val % 5 != 0, "T11_MOD5_ZERO", f"T_11({n}) == 0 (mod 5)")
    for n in range(max_n_3 + 1):
        require(
            seq[3 * n] % 9 == (seq[n] + 3 * n) % 9,
            "T11_MOD9_FAIL",
            f"Part(1) failed at n={n}: T(3n)%9={seq[3*n]%9} != {(seq[n]+3*n)%9}",
        )
    div5_count = 0
    nondiv5_count = 0
    for n in range(max_n_5 + 1):
        eq25 = (seq[5 * n] % 25) == (seq[n] % 25)
        div5 = (n % 5) == 0
        require(
            eq25 == div5,
            "T11_MOD25_IFF_FAIL",
            f"Part(2) failed at n={n}: eq25={eq25} != (5|n)={div5}",
        )
        if div5:
            div5_count += 1
        else:
            nondiv5_count += 1
    return {
        "T11_computed_through": len(seq) - 1,
        "first25_exact_match": True,
        "part1_mod9_checked_0_to": max_n_3,
        "part2_mod25_iff_checked_0_to": max_n_5,
        "part2_div5_witnesses": div5_count,
        "part2_nondiv5_witnesses": nondiv5_count,
    }


def verify_modular_parametrization(
    seq: list[int],
    n_max: int = 30,
    u1_v1: tuple[list[int], list[int]] | None = None,
) -> dict[str, Any]:
    """Independently verify Cooper Thm 3.1: U_1(q) = sum T_11(n) (V_1/U_1)^n up to q^{n_max}."""
    require(len(seq) > n_max, "T11_SEQUENCE_TOO_SHORT", f"len(seq)={len(seq)} <= {n_max}")
    u1, v1 = compute_u1_v1(n_max, m=None) if u1_v1 is None else u1_v1
    inv_u1 = poly_inv_unit(u1, n_max)
    x1 = poly_mul(v1, inv_u1, n_max, m=None)
    require(x1[0] == 0 and x1[1] == 1, "X1_VALUATION_FAIL", f"X1[0..1]={x1[:2]}")
    acc = [0] * (n_max + 1)
    xk = [0] * (n_max + 1)
    xk[0] = 1
    for k in range(n_max + 1):
        tk = seq[k]
        for j in range(n_max + 1):
            acc[j] += tk * xk[j]
        if k < n_max:
            xk = poly_mul(xk, x1, n_max, m=None)
    for j in range(n_max + 1):
        require(acc[j] == u1[j], "MOD_PARAM_MISMATCH", f"U1[{j}]={u1[j]} != T(X1)[{j}]={acc[j]}")
    return {"horizon": n_max, "exact_over_Z": True}


# ---------------------------------------------------------------------------
# Section 4: Hardened Lean 4.36.0 Static Lexer/AST Audit & Live Verifier
# ---------------------------------------------------------------------------


def strip_lean_comments_and_strings(src: str) -> str:
    """Character-level Lean 4 lexer stripping line comments, nested block comments,
    double-quoted strings, raw strings r#\"...\"#, s!\"...\", and char literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        # Line comment -- ...
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Nested block comment /- ... -/
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif i + 1 < n and src[i] == "-" and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            require(depth == 0, "LEAN_UNCLOSED_COMMENT", "Unclosed /- block comment")
            out.append(" ")
            continue
        # Raw string r#"..."# (with >= 1 #)
        if ch == "r" and nxt == "#":
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                close_delim = '"' + ("#" * hashes)
                end = src.find(close_delim, j)
                require(end != -1, "LEAN_UNCLOSED_RAW_STRING", "Unclosed raw string literal")
                out.append(" ")
                i = end + len(close_delim)
                continue
        # Interpolated string s!"..."
        if ch == "s" and nxt == "!" and i + 2 < n and src[i + 2] == '"':
            i += 3
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            require(closed, "LEAN_UNCLOSED_INTERP_STRING", "Unclosed s! string literal")
            out.append(" ")
            continue
        # Standard string "..."
        if ch == '"':
            i += 1
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            require(closed, "LEAN_UNCLOSED_STRING", "Unclosed string literal")
            out.append(" ")
            continue
        # Character literal '...' (only when not a prime suffix on an identifier)
        prev = src[i - 1] if i > 0 else " "
        if ch == "'" and not (prev.isalnum() or prev == "_" or prev == "'"):
            if i + 2 < n and src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append(" ")
                i += 4
                continue
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def verify_lakefile_toml(text: str) -> dict[str, Any]:
    section = "root"
    top_keys: dict[str, str] = {}
    libs: list[str] = []
    for raw_line in text.splitlines():
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("["):
            require(
                line == "[[lean_lib]]",
                "LAKEFILE_DISALLOWED_TABLE",
                f"Disallowed lakefile table: {line}",
            )
            section = "lean_lib"
            continue
        require("=" in line, "LAKEFILE_SYNTAX_ERROR", f"Invalid lakefile line: {line}")
        key, val = [part.strip() for part in line.split("=", 1)]
        if section == "root":
            require(
                key in ALLOWED_TOP_LAKEFILE_KEYS,
                "LAKEFILE_DISALLOWED_KEY",
                f"Disallowed top-level lakefile key: {key}",
            )
            top_keys[key] = val
        else:
            require(
                key == "name",
                "LAKEFILE_DISALLOWED_KEY",
                f"Disallowed [[lean_lib]] key: {key}",
            )
            parsed_name = parse_strict_json(val)
            require(isinstance(parsed_name, str), "LAKEFILE_SYNTAX_ERROR", f"Bad lib name: {val}")
            libs.append(parsed_name)
    require(
        top_keys.get("name") == '"CooperConj112"',
        "LAKEFILE_BAD_NAME",
        f"Unexpected lakefile name: {top_keys.get('name')}",
    )
    targets = parse_strict_json(top_keys.get("defaultTargets", "[]"))
    require(
        targets == list(EXPECTED_LAKEFILE_LIBS),
        "LAKEFILE_BAD_TARGETS",
        f"Unexpected defaultTargets: {targets}",
    )
    require(
        tuple(libs) == EXPECTED_LAKEFILE_LIBS,
        "LAKEFILE_BAD_LIBS",
        f"Unexpected [[lean_lib]] list: {libs}",
    )
    return {"name": "CooperConj112", "lean_libs": libs}


def verify_lake_manifest(text: str) -> dict[str, Any]:
    data = parse_strict_json(text)
    require(isinstance(data, dict), "MANIFEST_NOT_OBJECT", "lake-manifest.json must be JSON object")
    pkgs = data.get("packages")
    require(
        isinstance(pkgs, list) and len(pkgs) == 0,
        "MANIFEST_NONEMPTY_PACKAGES",
        f"lake-manifest.json must have packages == [], got {pkgs}",
    )
    return {"packages_count": 0}


def check_lean_source_hygiene(filename: str, src: str, allow_print_axioms: bool = False) -> str:
    stripped = strip_lean_comments_and_strings(src)
    scan_text = stripped
    if allow_print_axioms:
        kept: list[str] = []
        for line in stripped.splitlines():
            if PRINT_AXIOMS_DIRECTIVE_RE.match(line.strip()):
                continue
            kept.append(line)
        scan_text = "\n".join(kept)
    for phrase in FORBIDDEN_LEAN_PHRASES:
        require(
            phrase not in scan_text,
            "LEAN_FORBIDDEN_TOKEN",
            f"Forbidden phrase {phrase!r} in {filename}",
        )
    for tok in FORBIDDEN_LEAN_IDENT_TOKENS:
        pattern = re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(tok) + r"(?![A-Za-z0-9_'])")
        require(
            pattern.search(scan_text) is None,
            "LEAN_FORBIDDEN_TOKEN",
            f"Forbidden token {tok!r} in {filename}",
        )
    return stripped


def verify_static_lean_dir(lean_dir: Path) -> dict[str, Any]:
    require(lean_dir.is_dir(), "LEAN_DIR_MISSING", f"Missing lean directory: {lean_dir}")
    toolchain = read_lf_utf8(lean_dir / "lean-toolchain").strip()
    require(
        toolchain == EXPECTED_TOOLCHAIN,
        "LEAN_TOOLCHAIN_MISMATCH",
        f"Expected {EXPECTED_TOOLCHAIN}, got {toolchain}",
    )
    lake_info = verify_lakefile_toml(read_lf_utf8(lean_dir / "lakefile.toml"))
    manifest_info = verify_lake_manifest(read_lf_utf8(lean_dir / "lake-manifest.json"))

    # Exact .lean file inventory (no stray .lean files allowed)
    found_lean = sorted(
        p.relative_to(lean_dir).as_posix()
        for p in lean_dir.rglob("*.lean")
        if ".lake" not in p.parts
    )
    expected_lean = sorted(
        list(LEAN_ROOT_FILES) + [f"CooperConj112/{m}" for m in LEAN_SUBMODULES]
    )
    require(
        found_lean == expected_lean,
        "LEAN_FILE_SET_MISMATCH",
        f"Expected {expected_lean}, got {found_lean}",
    )

    # Check root CooperConj112.lean
    root_stripped = check_lean_source_hygiene(
        "CooperConj112.lean", read_lf_utf8(lean_dir / "CooperConj112.lean")
    )
    root_lines = tuple(line.strip() for line in root_stripped.splitlines() if line.strip())
    require(
        root_lines == EXPECTED_LEAN_IMPORTS,
        "LEAN_ROOT_IMPORTS_MISMATCH",
        f"Unexpected CooperConj112.lean imports: {root_lines}",
    )

    # Scan all 6 submodules and extract every public theorem
    theorems_by_module: dict[str, list[str]] = {}
    all_theorems: list[str] = []
    seen_thms: set[str] = set()
    for mod in LEAN_SUBMODULES:
        src = read_lf_utf8(lean_dir / "CooperConj112" / mod)
        stripped = check_lean_source_hygiene(f"CooperConj112/{mod}", src)
        thms = PUBLIC_THEOREM_RE.findall(stripped)
        for t in thms:
            require(t not in seen_thms, "LEAN_DUPLICATE_THEOREM", f"Duplicate public theorem: {t}")
            seen_thms.add(t)
        theorems_by_module[mod] = thms
        all_theorems.extend(thms)

    require(
        len(all_theorems) == EXPECTED_PUBLIC_THEOREMS,
        "LEAN_THEOREM_COUNT_MISMATCH",
        f"Expected {EXPECTED_PUBLIC_THEOREMS} public theorems, found {len(all_theorems)}",
    )

    # Scan VerifyAxioms.lean and verify exact 1-to-1 coverage of all public theorems
    va_src = read_lf_utf8(lean_dir / "VerifyAxioms.lean")
    va_stripped = check_lean_source_hygiene(
        "VerifyAxioms.lean", va_src, allow_print_axioms=True
    )
    va_imports: list[str] = []
    va_printed: list[str] = []
    va_seen: set[str] = set()
    for raw_line in va_stripped.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("import "):
            va_imports.append(line)
            continue
        m = PRINT_AXIOMS_DIRECTIVE_RE.match(line)
        require(m is not None, "VERIFY_AXIOMS_BAD_LINE", f"Unexpected line in VerifyAxioms.lean: {line}")
        name = m.group(1)
        require(name not in va_seen, "VERIFY_AXIOMS_DUPLICATE", f"Duplicate #print axioms for {name}")
        va_seen.add(name)
        va_printed.append(name)

    require(
        va_imports == ["import CooperConj112"],
        "VERIFY_AXIOMS_BAD_IMPORT",
        f"VerifyAxioms.lean imports must be ['import CooperConj112'], got {va_imports}",
    )
    require(
        va_seen == seen_thms,
        "VERIFY_AXIOMS_COVERAGE_MISMATCH",
        f"VerifyAxioms theorem set mismatch (diff={sorted(seen_thms ^ va_seen)[:5]})",
    )

    return {
        "toolchain": toolchain,
        "lakefile": lake_info,
        "manifest": manifest_info,
        "lean_files_count": len(found_lean),
        "public_theorem_count": len(all_theorems),
        "theorems_by_module": {k: len(v) for k, v in theorems_by_module.items()},
        "expected_theorems": all_theorems,
    }


def validate_subprocess_result(
    label: str, rc: int, stderr: str, require_empty_stderr: bool = True
) -> None:
    require(rc == 0, f"{label}_NONZERO_RC", f"{label} exited with rc={rc}: {stderr[:200]}")
    if require_empty_stderr:
        require(
            stderr.strip() == "",
            f"{label}_NONEMPTY_STDERR",
            f"{label} produced unexpected stderr: {stderr[:200]}",
        )


def validate_verify_axioms_output(
    stdout: str, stderr: str, rc: int, expected_theorems: set[str]
) -> dict[str, Any]:
    validate_subprocess_result("VERIFY_AXIOMS", rc, stderr, require_empty_stderr=True)
    seen: dict[str, tuple[str, ...]] = {}
    zero_count = 0
    propext_only = 0
    propext_quot = 0
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = PRINT_AXIOMS_NONE_RE.match(line)
        if m_none is not None:
            name = m_none.group(1)
            require(name not in seen, "AXIOM_DUPLICATE_THEOREM", f"Duplicate axiom report for {name}")
            seen[name] = ()
            zero_count += 1
            continue
        m_list = PRINT_AXIOMS_LIST_RE.match(line)
        require(m_list is not None, "AXIOM_UNPARSED_LINE", f"Unparsed axiom line: {line}")
        name = m_list.group(1)
        require(name not in seen, "AXIOM_DUPLICATE_THEOREM", f"Duplicate axiom report for {name}")
        axs = tuple(a.strip() for a in m_list.group(2).split(","))
        for ax in axs:
            require(ax in ALLOWED_AXIOMS, "AXIOM_FORBIDDEN", f"Theorem {name} uses forbidden axiom {ax}")
        seen[name] = axs
        if "Quot.sound" in axs:
            propext_quot += 1
        else:
            propext_only += 1
    require(
        set(seen.keys()) == expected_theorems,
        "AXIOM_THEOREM_SET_MISMATCH",
        f"Printed {len(seen)} theorems vs expected {len(expected_theorems)}",
    )
    return {
        "total_public_theorems": len(seen),
        "zero_axiom_theorems": zero_count,
        "propext_only_theorems": propext_only,
        "propext_quot_theorems": propext_quot,
        "choice_axiom_count": 0,
        "sorry_axiom_count": 0,
        "of_reduce_bool_count": 0,
    }


def validate_full_env_audit_output(stdout: str, stderr: str, rc: int) -> dict[str, int]:
    validate_subprocess_result("FULLENV_AUDIT", rc, stderr, require_empty_stderr=True)
    lines = [line.strip() for line in stdout.splitlines() if line.strip()]
    require(len(lines) == 1, "FULLENV_UNEXPECTED_OUTPUT", f"Expected 1 audit line, got {len(lines)}")
    m = FULL_ENV_AUDIT_RE.match(lines[0])
    require(m is not None, "FULLENV_UNPARSED_LINE", f"Unparsed FullEnvAudit line: {lines[0]}")
    total, pub, priv, zero, propext, quot, choice_leaks, bad_other = (
        int(m.group(i)) for i in range(1, 9)
    )
    require(
        total > 0 and pub > 0 and priv > 0 and pub + priv == total,
        "FULLENV_BAD_COUNTS",
        f"Invalid counts total={total}, pub={pub}, priv={priv}",
    )
    require(
        choice_leaks == 0,
        "FULLENV_CHOICE_LEAK",
        f"FullEnvAudit detected {choice_leaks} Classical.choice leaks",
    )
    require(
        bad_other == 0,
        "FULLENV_BAD_AXIOM",
        f"FullEnvAudit detected {bad_other} forbidden axioms",
    )
    require(
        zero + propext + quot == total,
        "FULLENV_PARTITION_MISMATCH",
        f"zero({zero})+propext({propext})+quot({quot}) != total({total})",
    )
    return {
        "total_constants": total,
        "public_constants": pub,
        "private_constants": priv,
        "zero_axiom_constants": zero,
        "propext_only_constants": propext,
        "quot_constants": quot,
        "choice_leaks": choice_leaks,
        "bad_other": bad_other,
    }


def _run_cmd(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def run_live_lean_verification(lean_dir: Path, expected_theorems: set[str]) -> dict[str, Any]:
    """Build and verify the Lean 4.36.0 project inside an isolated temporary directory."""
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    with tempfile.TemporaryDirectory(prefix="cooper_lean_live_") as tmp_str:
        work_lean = Path(tmp_str) / "lean"
        shutil.copytree(
            lean_dir,
            work_lean,
            ignore=shutil.ignore_patterns(".lake", "__pycache__"),
        )
        # 1. Cold lake build
        rc_build, _, err_build = _run_cmd(
            ["elan", "run", EXPECTED_TOOLCHAIN, "lake", "build"], work_lean, env
        )
        validate_subprocess_result("LAKE_BUILD", rc_build, err_build, require_empty_stderr=False)

        # 2. -DwarningAsError=true on every submodule + root file
        for rel in [f"CooperConj112/{m}" for m in LEAN_SUBMODULES] + ["CooperConj112.lean"]:
            rc_w, _, err_w = _run_cmd(
                [
                    "elan", "run", EXPECTED_TOOLCHAIN, "lake", "env", "lean",
                    "-DwarningAsError=true", rel,
                ],
                work_lean,
                env,
            )
            validate_subprocess_result("LEAN_WARN_AS_ERR", rc_w, err_w, require_empty_stderr=True)

        # 3. VerifyAxioms -DwarningAsError=true
        rc_va, out_va, err_va = _run_cmd(
            [
                "elan", "run", EXPECTED_TOOLCHAIN, "lake", "env", "lean",
                "-DwarningAsError=true", "VerifyAxioms.lean",
            ],
            work_lean,
            env,
        )
        axiom_summary = validate_verify_axioms_output(out_va, err_va, rc_va, expected_theorems)

        # 4. FullEnvAudit via Lean.collectAxioms (outside lean_dir, inside tmp_str)
        audit_file = Path(tmp_str) / "FullEnvAudit.lean"
        audit_file.write_text(FULL_ENV_AUDIT_SCRIPT, encoding="utf-8", newline="\n")
        rc_fe, out_fe, err_fe = _run_cmd(
            ["elan", "run", EXPECTED_TOOLCHAIN, "lake", "env", "lean", str(audit_file)],
            work_lean,
            env,
        )
        full_env_summary = validate_full_env_audit_output(out_fe, err_fe, rc_fe)

        # 5. leanchecker --fresh on CooperConj112 and VerifyAxioms
        rc_lc1, _, err_lc1 = _run_cmd(
            ["elan", "run", EXPECTED_TOOLCHAIN, "lake", "env", "leanchecker", "--fresh", "CooperConj112"],
            work_lean,
            env,
        )
        validate_subprocess_result("LEANCHECKER_LIB", rc_lc1, err_lc1, require_empty_stderr=True)
        rc_lc2, _, err_lc2 = _run_cmd(
            ["elan", "run", EXPECTED_TOOLCHAIN, "lake", "env", "leanchecker", "--fresh", "VerifyAxioms"],
            work_lean,
            env,
        )
        validate_subprocess_result("LEANCHECKER_VERIFY", rc_lc2, err_lc2, require_empty_stderr=True)

    return {
        "executed": True,
        "lake_build_rc": rc_build,
        "warning_as_error_all_files_rc": 0,
        "verify_axioms": axiom_summary,
        "full_env_audit": full_env_summary,
        "leanchecker_fresh_CooperConj112_rc": rc_lc1,
        "leanchecker_fresh_VerifyAxioms_rc": rc_lc2,
    }


# ---------------------------------------------------------------------------
# Section 5: 12 Built-In R5 Negative Controls
# ---------------------------------------------------------------------------


def _expect_guard_error(name: str, expected_code: str, fn: Any) -> dict[str, Any]:
    try:
        fn()
    except GuardError as exc:
        require(
            exc.code == expected_code,
            "R5_WRONG_ERROR_CODE",
            f"{name}: expected {expected_code}, got {exc.code}",
        )
        return {"control": name, "expected_code": expected_code, "caught": True}
    raise GuardError("R5_CONTROL_NOT_CAUGHT", f"{name}: failed to raise {expected_code}")


def run_r5_negative_controls() -> list[dict[str, Any]]:
    seq_short = compute_T11(80)
    results: list[dict[str, Any]] = []
    results.append(
        _expect_guard_error(
            "R5_01_g3base_tamper_at_sturm",
            "G3BASE_NONZERO_AT_INDEX",
            lambda: verify_g3base_vanishing(n_max=10, sturm_b=2, tamper=(2, 1)),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_02_g3_mod9_tamper_at_sturm",
            "G3_MOD9_NONZERO",
            lambda: verify_g3_mod9(n_max=121, sturm_b=120, tamper=(120, 1)),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_03_g5luc_mod5_tamper_at_sturm",
            "G5LUC_MOD5_NONZERO",
            lambda: verify_g5luc_mod5(n_max=61, sturm_b=60, tamper=(60, 1)),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_04_g5_mod25_tamper_at_sturm",
            "G5_MOD25_NONZERO",
            lambda: verify_g5_mod25(n_max=397, sturm_b=396, tamper=(396, 1)),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_05_wrong_level_35_sturm",
            "STURM_LEVEL_MISMATCH",
            lambda: verify_sturm_bounds(levels=(11, 33, 35)),
        )
    )
    tampered_t11_mod9 = list(seq_short)
    tampered_t11_mod9[30] += 3
    results.append(
        _expect_guard_error(
            "R5_06_t11_mod9_tamper",
            "T11_MOD9_FAIL",
            lambda: verify_T11_congruences(tampered_t11_mod9, max_n_3=25, max_n_5=15),
        )
    )
    tampered_r25 = list(R25_COEFFS)
    tampered_r25[15] = 0
    results.append(
        _expect_guard_error(
            "R5_07_r25_multiple5_zero_tamper",
            "R25_NONZERO_MULTIPLES_FAIL",
            lambda: verify_r25_table(tuple(tampered_r25)),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_08_axiom_choice_leak",
            "AXIOM_FORBIDDEN",
            lambda: validate_verify_axioms_output(
                "'CooperConj112.foo' depends on axioms: [propext, Classical.choice]\n",
                "",
                0,
                {"foo"},
            ),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_09_axiom_duplicate_masking",
            "AXIOM_DUPLICATE_THEOREM",
            lambda: validate_verify_axioms_output(
                "'CooperConj112.foo' depends on axioms: [propext]\n"
                "'CooperConj112.foo' does not depend on any axioms\n",
                "",
                0,
                {"foo"},
            ),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_10_fullenv_choice_leak",
            "FULLENV_CHOICE_LEAK",
            lambda: validate_full_env_audit_output(
                "FullEnvAudit: total=10 pub=8 priv=2 zero=5 propext=4 quot=0 choice_leaks=1 bad_other=1\n",
                "",
                0,
            ),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_11_lean_forbidden_opaque_and_exe",
            "LAKEFILE_DISALLOWED_TABLE",
            lambda: verify_lakefile_toml('name = "CooperConj112"\n[[lean_exe]]\nname = "bad"\n'),
        )
    )
    results.append(
        _expect_guard_error(
            "R5_12_json_float_rejected",
            "JSON_FLOAT_FORBIDDEN",
            lambda: parse_strict_json('{"bound": 396.0}'),
        )
    )
    return results


# ---------------------------------------------------------------------------
# Section 6: Verdict Assembly, Report Rendering & Receipt Parity
# ---------------------------------------------------------------------------


def build_verdict(
    lean_dir: Path,
    live_lean: bool = True,
    n_g3base: int = 60,
    n_g3: int = 240,
    n_g5luc: int = 120,
    n_g5: int = 800,
    max_n_t11: int = 600,
) -> dict[str, Any]:
    sturm = verify_sturm_bounds()
    g3base = verify_g3base_vanishing(n_max=n_g3base, sturm_b=2)
    g3 = verify_g3_mod9(n_max=n_g3, sturm_b=120)
    g5luc = verify_g5luc_mod5(n_max=n_g5luc, sturm_b=60)
    g5 = verify_g5_mod25(n_max=n_g5, sturm_b=396)
    t11_seq = compute_T11(max_n=max_n_t11)
    t11_cong = verify_T11_congruences(
        t11_seq, max_n_3=max_n_t11 // 3, max_n_5=max_n_t11 // 5
    )
    mod_param = verify_modular_parametrization(t11_seq, n_max=30)
    static_lean = verify_static_lean_dir(lean_dir)
    expected_thms = set(static_lean["expected_theorems"])
    static_lean_public = {
        k: v for k, v in static_lean.items() if k != "expected_theorems"
    }
    if live_lean:
        live_info = run_live_lean_verification(lean_dir, expected_thms)
    else:
        live_info = {"executed": False}
    r5_controls = run_r5_negative_controls()

    kill_gates = {
        "KG1_sturm_bounds_and_projective_line_exact": (
            bool(sturm["projective_line_matches_psi"])
            and sturm["bounds"] == {
                "G3base_M2_Gamma0_11": 2,
                "G3_M30_Gamma0_33": 120,
                "G5Luc_M10_Gamma0_55": 60,
                "G5_M66_Gamma0_55": 396,
            }
        ),
        "KG2_python_oracle_2x_sturm_vanishing_exact": (
            bool(g3base["exact_zero_over_Z"])
            and bool(g3["mod9_zero"])
            and bool(g5luc["mod5_zero"])
            and bool(g5["mod25_zero"])
            and bool(mod_param["exact_over_Z"])
        ),
        "KG3_t11_recurrence_and_direct_congruences_exact": (
            bool(t11_cong["first25_exact_match"])
            and t11_cong["part1_mod9_checked_0_to"] == max_n_t11 // 3
            and t11_cong["part2_mod25_iff_checked_0_to"] == max_n_t11 // 5
        ),
        "KG4_lean_static_pure_init_hygiene_pass": (
            static_lean["public_theorem_count"] == EXPECTED_PUBLIC_THEOREMS
            and static_lean["manifest"]["packages_count"] == 0
            and static_lean["toolchain"] == EXPECTED_TOOLCHAIN
        ),
        "KG5_lean_live_build_fullenv_leanchecker_pass": (
            bool(live_info["executed"])
            and live_info.get("lake_build_rc") == 0
            and live_info.get("warning_as_error_all_files_rc") == 0
            and live_info.get("leanchecker_fresh_CooperConj112_rc") == 0
            and live_info.get("leanchecker_fresh_VerifyAxioms_rc") == 0
            and live_info.get("full_env_audit", {}).get("choice_leaks") == 0
            and live_info.get("full_env_audit", {}).get("bad_other") == 0
        ),
        "KG6_r5_negative_controls_12_of_12_caught": (
            len(r5_controls) == 12 and all(bool(c["caught"]) for c in r5_controls)
        ),
    }
    all_pass = all(kill_gates.values()) if live_lean else all(
        v for k, v in kill_gates.items() if k != "KG5_lean_live_build_fullenv_leanchecker_pass"
    )

    payload: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "study_id": STUDY_ID,
        "target_conjecture": "Shaun Cooper (arXiv:2302.00757v2), Conjecture 11.2 (T_11 = OEIS A284756)",
        "mode": "live_lean" if live_lean else "static_lean",
        "all_kill_gates_pass": all_pass,
        "kill_gates": kill_gates,
        "sturm_bounds": sturm,
        "q_series_oracle": {
            "G3base": g3base,
            "G3_mod9": g3,
            "G5Luc_mod5": g5luc,
            "G5_mod25": g5,
            "modular_parametrization": mod_param,
        },
        "t11_oracle": t11_cong,
        "lean_certificate_orders": {
            "G3base_mod3": 30,
            "G3_mod9": 130,
            "G5Luc_mod5": 80,
            "G5_mod25": 405,
        },
        "lean_static": static_lean_public,
        "lean_live": live_info,
        "r5_negative_controls": r5_controls,
        "law4_scope_boundary": {
            "kernel_proved_in_pure_init": [
                "Constructive primality of 3, 5, 11; Dedekind psi(11)=12, psi(33)=48, psi(55)=72; independent |P^1(Z/NZ)| = psi(N)",
                "Exact Sturm bounds B(2,11)=2, B(30,33)=120, B(10,55)=60, B(66,55)=396 and homogeneous modular weights",
                "Exact integer ellipsoid lattice bounds and N=4621 scaling counterexample to heuristic sqrt bound",
                "Universal prime-power Sturm lifting theorem (mod p => mod p^e for all e >= 1)",
                "Kernel-checked Kronecker base-2^20 exact q-series vanishing certificates up to q^30, q^130, q^80, q^405 (0 native_decide, 0 Choice)",
                "Complete FPS algebraic bridge proving T(3n) == T(n) + 3n (mod 9) and (T(5n) == T(n) (mod 25) <-> 5 | n) for all n >= 0",
            ],
            "explicit_classical_hypothesis_CooperModularBridgeHyp": [
                "Cooper Theorem 3.1 modular parametrization U_1(q) = T_11(X_1(q)) with U_1 * X_1 = V_1",
                "Modularity and mod-p Sturm theorem (p in {3, 5}) on M_2(Gamma_0(11)), M_30(Gamma_0(33)), M_10(Gamma_0(55)), M_66(Gamma_0(55))",
            ],
            "lean_axioms_declared": 0,
        },
    }
    payload_sha256 = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    verdict = dict(payload)
    verdict["payload_sha256"] = payload_sha256
    return verdict


def render_stage1_report(verdict: dict[str, Any]) -> str:
    sturm = verdict["sturm_bounds"]
    bounds = sturm["bounds"]
    qser = verdict["q_series_oracle"]
    t11 = verdict["t11_oracle"]
    lstat = verdict["lean_static"]
    llive = verdict["lean_live"]
    cert = verdict["lean_certificate_orders"]

    lines = [
        "# Stage 1 Verification Report: Cooper `arXiv:2302.00757v2` Conjecture 11.2 (Pure-`Init` Lean `4.36.0`)",
        "",
        f"- **Study ID:** `{verdict['study_id']}`",
        f"- **Target:** {verdict['target_conjecture']}",
        f"- **Mode:** `{verdict['mode']}`",
        f"- **All Kill Gates Pass:** `{verdict['all_kill_gates_pass']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        "",
        "## 1. Exact Sturm Bounds & Truncation Margins",
        "",
        "| Form | Space | Weight `k` | Level `N` | `psi(N)` | Sturm `B(k,N)` | Lean Cert Order | Python Oracle Order |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
        f"| `G_{{3,base}}` | `M_2(Gamma_0(11))` | 2 | 11 | {sturm['psi']['11']} | {bounds['G3base_M2_Gamma0_11']} | `q^{cert['G3base_mod3']}` (mod 3) | `q^{qser['G3base']['horizon']}` (exact Z) |",
        f"| `G_3` | `M_30(Gamma_0(33))` | 30 | 33 | {sturm['psi']['33']} | {bounds['G3_M30_Gamma0_33']} | `q^{cert['G3_mod9']}` (mod 9) | `q^{qser['G3_mod9']['horizon']}` (mod 9) |",
        f"| `G_{{5,luc}}` | `M_10(Gamma_0(55))` | 10 | 55 | {sturm['psi']['55']} | {bounds['G5Luc_M10_Gamma0_55']} | `q^{cert['G5Luc_mod5']}` (mod 5) | `q^{qser['G5Luc_mod5']['horizon']}` (mod 5) |",
        f"| `G_5` | `M_66(Gamma_0(55))` | 66 | 55 | {sturm['psi']['55']} | {bounds['G5_M66_Gamma0_55']} | `q^{cert['G5_mod25']}` (mod 25) | `q^{qser['G5_mod25']['horizon']}` (mod 25) |",
        "",
        "## 2. Independent Exact Python Oracle (`0` Floats, `0` Bare Asserts)",
        "",
        f"- `T_11(0..{t11['T11_computed_through']})` computed via exact four-term recurrence; `T_11(0..24)` matches Lean `cooperT11_first25_exact`.",
        f"- Direct congruence check: Part (1) mod 9 verified for `0 <= n <= {t11['part1_mod9_checked_0_to']}`; Part (2) mod 25 iff verified for `0 <= n <= {t11['part2_mod25_iff_checked_0_to']}` ({t11['part2_div5_witnesses']} multiples of 5, {t11['part2_nondiv5_witnesses']} non-multiples).",
        f"- Cooper Thm 3.1 parametrization `U_1(q) = sum T_11(n) X_1(q)^n` verified over exact `Z` through `q^{qser['modular_parametrization']['horizon']}`.",
        f"- Scaling edge-case verified at `N = {sturm['scaling_counterexample_N4621']['N']}`: heuristic `floor(sqrt(N+1)) + 3 = {sturm['scaling_counterexample_N4621']['heuristic_lim']}` misses `(j, k) = {tuple(sturm['scaling_counterexample_N4621']['missed_point'])}` (`|j| = 71 > 70`), whereas exact integer ellipsoid bounds give `|j| <= {sturm['scaling_counterexample_N4621']['exact_J_bound']}` and `|k| <= {sturm['scaling_counterexample_N4621']['exact_K_bound']}`.",
        "",
        "## 3. Pure-`Init` Lean `4.36.0` Verification",
        "",
        f"- **Toolchain:** `{lstat['toolchain']}` (`lake-manifest.json` `packages = []`, zero Mathlib).",
        f"- **Public Theorems:** `{lstat['public_theorem_count']}` across `{lstat['lean_files_count']}` `.lean` files.",
    ]
    if llive.get("executed"):
        va = llive["verify_axioms"]
        fe = llive["full_env_audit"]
        lines.extend(
            [
                f"- **Axiom Footprint (`VerifyAxioms.lean`):** `{va['total_public_theorems']}/{va['total_public_theorems']}` checked (`{va['zero_axiom_theorems']}` `[]`, `{va['propext_only_theorems']}` `[propext]`, `{va['propext_quot_theorems']}` `[propext, Quot.sound]`; `Classical.choice = {va['choice_axiom_count']}`, `sorryAx = {va['sorry_axiom_count']}`, `ofReduceBool = {va['of_reduce_bool_count']}`).",
                f"- **`FullEnvAudit` (`Lean.collectAxioms` across all compiled constants):** `total={fe['total_constants']}` (`pub={fe['public_constants']}`, `priv={fe['private_constants']}`, `zero={fe['zero_axiom_constants']}`, `propext={fe['propext_only_constants']}`, `quot={fe['quot_constants']}`, `choice_leaks={fe['choice_leaks']}`, `bad_other={fe['bad_other']}`).",
                f"- **Kernel Checkers:** `lake build RC={llive['lake_build_rc']}`, `-DwarningAsError=true RC={llive['warning_as_error_all_files_rc']}`, `leanchecker --fresh CooperConj112 RC={llive['leanchecker_fresh_CooperConj112_rc']}`, `leanchecker --fresh VerifyAxioms RC={llive['leanchecker_fresh_VerifyAxioms_rc']}`.",
            ]
        )
    else:
        lines.append("- **Live Lean Build:** skipped (`--static-lean` mode).")

    lines.extend(
        [
            "",
            "## 4. R5 Negative Controls & Scope Honesty (Law 4)",
            "",
            f"- **R5 Negative Controls:** `{len(verdict['r5_negative_controls'])}/{len(verdict['r5_negative_controls'])}` tampered cases caught with exact semantic guard codes.",
            "- **Explicit Scope Boundary:** Zero Lean `axiom` declarations are used. All Sturm bounds, prime-power Sturm lifting (`mod p => mod p^e`), Kronecker `q`-series vanishing certificates (`q^30`, `q^130`, `q^80`, `q^405`), and the full formal-power-series algebraic deduction of Cooper Conjecture 11.2 are 100% kernel-proved in Pure-`Init` Lean `4.36.0`. The two classical analytic inputs (Cooper Thm 3.1 modular parametrization and mod-`p` Sturm on `M_2(Gamma_0(11))`, `M_30(Gamma_0(33))`, `M_10(Gamma_0(55))`, `M_66(Gamma_0(55))`) are isolated cleanly as explicit hypothesis fields of `CooperModularBridgeHyp`.",
            "",
        ]
    )
    return "\n".join(lines)


def check_receipt_parity(study_dir: Path, verdict: dict[str, Any]) -> None:
    verdict_path = study_dir / "STAGE1_VERDICT.json"
    report_path = study_dir / "STAGE1_REPORT.md"
    require(verdict_path.is_file(), "MISSING_VERDICT_JSON", "STAGE1_VERDICT.json not found")
    require(report_path.is_file(), "MISSING_REPORT_MD", "STAGE1_REPORT.md not found")
    disk_verdict = parse_strict_json(read_lf_utf8(verdict_path))
    require(
        strict_json_eq(disk_verdict, verdict),
        "VERDICT_PARITY_MISMATCH",
        "On-disk STAGE1_VERDICT.json differs from live recomputed verdict",
    )
    disk_report = read_lf_utf8(report_path)
    expected_report = render_stage1_report(verdict)
    require(
        disk_report == expected_report,
        "REPORT_PARITY_MISMATCH",
        "On-disk STAGE1_REPORT.md differs from deterministically rendered report",
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Cooper Conjecture 11.2 exact math oracle & Pure-Init Lean 4.36.0 certificate."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Run full verification and check bit-exact parity against STAGE1_VERDICT.json & STAGE1_REPORT.md.",
    )
    parser.add_argument(
        "--write-receipts",
        action="store_true",
        help="Run full verification and write STAGE1_VERDICT.json & STAGE1_REPORT.md.",
    )
    parser.add_argument(
        "--static-lean",
        action="store_true",
        help="Skip live Lean compilation/leanchecker (static Lean AST + full math oracle + R5 controls only).",
    )
    parser.add_argument(
        "--r5-only",
        action="store_true",
        help="Run only the 12 R5 negative controls.",
    )
    args = parser.parse_args(argv)
    study_dir = Path(__file__).resolve().parent
    lean_dir = study_dir / "lean"

    if args.r5_only:
        controls = run_r5_negative_controls()
        print(json.dumps({"r5_controls_caught": len(controls), "controls": controls}, indent=2))
        return 0

    verdict = build_verdict(lean_dir=lean_dir, live_lean=not args.static_lean)
    if args.write_receipts:
        verdict_json = json.dumps(verdict, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        (study_dir / "STAGE1_VERDICT.json").write_text(verdict_json, encoding="utf-8", newline="\n")
        (study_dir / "STAGE1_REPORT.md").write_text(
            render_stage1_report(verdict), encoding="utf-8", newline="\n"
        )
    elif args.check:
        check_receipt_parity(study_dir, verdict)

    print(
        json.dumps(
            {
                "study_id": verdict["study_id"],
                "mode": verdict["mode"],
                "all_kill_gates_pass": verdict["all_kill_gates_pass"],
                "payload_sha256": verdict["payload_sha256"],
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
