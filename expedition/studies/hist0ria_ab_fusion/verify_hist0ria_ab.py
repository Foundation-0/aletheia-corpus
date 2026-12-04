"""Zero-float exact verifier for EXP-HIST0RIA-AB-FUSION.

Independently verifies all four Phase-A -> Phase-B mathematical cores in pure
exact Python stdlib (`int`, `Fraction`, `math.isqrt` — zero floats, zero bare
asserts, zero `/` float division), audits the Pure-Init Lean 4.36.0 project
(`Hist0riaAB` + `VerifyAxioms.lean` + `FullEnvAudit` + `leanchecker --fresh`),
runs built-in R5 negative controls, and enforces deterministic receipt parity.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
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
import tomllib
from typing import Any

STUDY_ID = "hist0ria_ab_fusion"
SCHEMA_VERDICT = "hist0ria_ab_fusion.stage1_verdict.v1"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_PUBLIC_THEOREMS = 131
MAX_ALLOWED_PROPEXT_CONSTANTS = 16
EXPECTED_R5_CONTROLS = 20
MAX_INT_BITS = 8192
MAX_JSON_INT_DIGITS = len(str((1 << MAX_INT_BITS) - 1))
IV_SCALE = 10 ** 60

LEAN_MODULES = (
    "IntRingNorm.lean",
    "NineChaptersQ2.lean",
    "PolygonAcceleration.lean",
    "BamanaWalshDuality.lean",
    "HipparchusLaw2b.lean",
)

EXPECTED_LEAN_FILES = frozenset(
    {
        "Hist0riaAB.lean",
        "VerifyAxioms.lean",
        *(f"Hist0riaAB/{m}" for m in LEAN_MODULES),
    }
)

ALLOWED_MODULE_IMPORTS = frozenset({f"Hist0riaAB.{m[:-5]}" for m in LEAN_MODULES})

ALLOWED_ZEXPR_INSTANCES = frozenset(
    {
        "instance : Add ZExpr := ⟨ZExpr.add⟩",
        "instance : Sub ZExpr := ⟨ZExpr.sub⟩",
        "instance : Mul ZExpr := ⟨ZExpr.mul⟩",
        "instance : Neg ZExpr := ⟨ZExpr.neg⟩",
        "instance (n : Nat) : OfNat ZExpr n := ⟨ZExpr.const (Int.ofNat n)⟩",
    }
)

FORBIDDEN_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("noncomputable", re.compile(r"\bnoncomputable\b")),
    ("Classical.choice", re.compile(r"\bClassical\.choice\b")),
    ("Quot.sound", re.compile(r"\bQuot\.sound\b")),
    ("propext", re.compile(r"\bpropext\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("reduceBool", re.compile(r"\breduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("grind", re.compile(r"\bgrind\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("#eval", re.compile(r"#eval\b")),
    ("#reduce", re.compile(r"#reduce\b")),
    ("set_option", re.compile(r"\bset_option\b")),
    ("import Lean", re.compile(r"\bimport\s+Lean(?:\b|\.)")),
    ("import Mathlib", re.compile(r"\bimport\s+Mathlib(?:\b|\.)")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("elab", re.compile(r"\belab(?:_rules)?\b")),
    ("syntax", re.compile(r"\bsyntax\b")),
    ("macro", re.compile(r"\bmacro(?:_rules)?\b")),
    ("run_cmd", re.compile(r"\brun_cmd\b")),
    ("addDecl", re.compile(r"\baddDecl\b")),
    ("attribute", re.compile(r"\battribute\b|@\[")),
    ("export", re.compile(r"\bexport\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("csimp", re.compile(r"\bcsimp\b")),
    ("variable", re.compile(r"\bvariable\b")),
    ("include", re.compile(r"\binclude\b")),
)

INSTANCE_RE = re.compile(r"\binstance\b")
IMPORT_TOKEN_RE = re.compile(r"\bimport\b")
IMPORT_LINE_RE = re.compile(r"^import\s+(Hist0riaAB\.[A-Za-z_][A-Za-z0-9_']*)$")
VERIFY_PRINT_LINE_RE = re.compile(r"^#print\s+axioms\s+(Hist0riaAB\.[A-Za-z_][A-Za-z0-9_']*)$")

FORBIDDEN_AXIOMS = frozenset(
    {
        "Classical.choice",
        "Quot.sound",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.reduceBool",
        "Lean.trustCompiler",
    }
)

LEAN_4360_RE = re.compile(r"^Lean \(version 4\.36\.0\b")
PRINT_AXIOMS_NONE_LINE_RE = re.compile(r"^'([A-Za-z0-9_.']+)' does not depend on any axioms$")
PRINT_AXIOMS_LIST_LINE_RE = re.compile(r"^'([A-Za-z0-9_.']+)' depends on axioms: \[([^\]]*)\]$")
FULL_ENV_RE = re.compile(
    r"^FullEnvAudit: total=(\d+) pub=(\d+) priv=(\d+) zero=(\d+) "
    r"propext=(\d+) quot=(\d+) choice_leaks=(\d+) bad_other=(\d+)$"
)
ALLOWED_LAKEFILE_TOP_KEYS = frozenset({"name", "defaultTargets", "lean_lib"})
ALLOWED_LEAN_LIB_KEYS = frozenset({"name"})
EXPECTED_LAKE_TARGETS = ["Hist0riaAB", "VerifyAxioms"]

FULL_ENV_AUDIT_SCRIPT = """import Lean
import Hist0riaAB

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut total := 0
  let mut pubCount := 0
  let mut privCount := 0
  let mut choiceLeaks : Array Name := #[]
  let mut badOther : Array (Name × List Name) := #[]
  let mut propextOnly : Nat := 0
  let mut quotLeaks : Nat := 0
  let mut literalZero : Nat := 0
  for (name, _) in env.constants.map₁.toList do
    let s := name.toString
    if s.startsWith "Hist0riaAB." || s.startsWith "_private.Hist0riaAB." then
      total := total + 1
      if s.startsWith "_private." then privCount := privCount + 1 else pubCount := pubCount + 1
      let axs := (← collectAxioms name).toList
      if axs.isEmpty then
        literalZero := literalZero + 1
      else
        if axs.contains ``Classical.choice then
          choiceLeaks := choiceLeaks.push name
        if axs.contains ``Quot.sound then
          quotLeaks := quotLeaks + 1
        let bad := axs.filter (fun a => a != ``propext)
        if !bad.isEmpty then
          badOther := badOther.push (name, bad)
        else
          propextOnly := propextOnly + 1
  IO.println s!"FullEnvAudit: total={total} pub={pubCount} priv={privCount} zero={literalZero} propext={propextOnly} quot={quotLeaks} choice_leaks={choiceLeaks.size} bad_other={badOther.size}"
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


def require_strict_int(val: Any, code: str, label: str) -> int:
    require(type(val) is int, code, f"{label} must be strict int")
    require(val.bit_length() <= MAX_INT_BITS, "INT_BIT_LIMIT", f"{label} exceeds bit bound")
    return val


def require_fraction(val: Any, code: str, label: str) -> Fraction:
    if type(val) is int:
        require(val.bit_length() <= MAX_INT_BITS, "INT_BIT_LIMIT", f"{label} exceeds bit bound")
        return Fraction(val, 1)
    require(type(val) is Fraction, code, f"{label} must be exact int or Fraction")
    require(val.numerator.bit_length() <= MAX_INT_BITS, "INT_BIT_LIMIT", f"{label} num exceeds bound")
    require(val.denominator.bit_length() <= MAX_INT_BITS, "INT_BIT_LIMIT", f"{label} den exceeds bound")
    return val


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def _reject_float(token: str) -> Any:
    raise GuardError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {token}")


def _reject_constant(token: str) -> Any:
    raise GuardError("JSON_CONST_FORBIDDEN", f"non-finite JSON constant forbidden: {token}")


def _parse_strict_json_int(token: str) -> int:
    digits = token[1:] if token.startswith("-") else token
    require(len(digits) <= MAX_JSON_INT_DIGITS, "JSON_INT_DIGIT_LIMIT", "JSON integer exceeds digit limit")
    val = int(token)
    require(val.bit_length() <= MAX_INT_BITS, "INT_BIT_LIMIT", "JSON integer exceeds bit bound")
    return val


def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(k not in out, "JSON_DUP_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def parse_strict_json(raw: str) -> Any:
    require(type(raw) is str, "JSON_NOT_STR", "JSON payload must be str")
    require("\r" not in raw, "CRLF_FORBIDDEN", "CR byte forbidden in JSON")
    try:
        return json.loads(
            raw,
            parse_float=_reject_float,
            parse_int=_parse_strict_json_int,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_dup_pairs,
        )
    except GuardError:
        raise
    except (ValueError, TypeError, RecursionError) as exc:
        raise GuardError("JSON_PARSE_ERROR", str(exc)) from exc


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    except (TypeError, ValueError) as exc:
        raise GuardError("JSON_ENCODE_ERROR", str(exc)) from exc
    return (txt + "\n").encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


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
    return bool(a == b)


def read_lf_text(path: Path) -> str:
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise GuardError("IO_READ_ERROR", f"{path.name}: {exc}") from exc
    require(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte found in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GuardError("UTF8_DECODE_ERROR", f"{path.name}: {exc}") from exc


# ============================================================================
# Core 1: Nine Chapters 9.16, Exact Q(sqrt 2), and Tangent-Sphere Identity
# ============================================================================


class QS2:
    """Exact element a + b * sqrt(2) of Q(sqrt 2) with zero floats."""

    __slots__ = ("a", "b")

    def __init__(self, a: int | Fraction, b: int | Fraction = 0) -> None:
        self.a = require_fraction(a, "QS2_BAD_COORD", "a")
        self.b = require_fraction(b, "QS2_BAD_COORD", "b")

    def __eq__(self, other: object) -> bool:
        if type(other) is not QS2:
            return False
        return self.a == other.a and self.b == other.b

    def add(self, other: QS2) -> QS2:
        return QS2(self.a + other.a, self.b + other.b)

    def sub(self, other: QS2) -> QS2:
        return QS2(self.a - other.a, self.b - other.b)

    def mul(self, other: QS2) -> QS2:
        return QS2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def norm(self) -> Fraction:
        return self.a * self.a - 2 * self.b * self.b

    def inv(self) -> QS2:
        nrm = self.norm()
        require(nrm != 0, "QS2_ZERO_DIV", "cannot invert zero in Q(sqrt 2)")
        inv_nrm = Fraction(nrm.denominator, nrm.numerator)
        return QS2(self.a * inv_nrm, -self.b * inv_nrm)

    def is_pos(self) -> bool:
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a > 0 and self.b < 0:
            return self.a * self.a > 2 * self.b * self.b
        if self.a < 0 and self.b > 0:
            return 2 * self.b * self.b > self.a * self.a
        return False

    def lt(self, other: QS2) -> bool:
        return other.sub(self).is_pos()


def generate_primitive_pythagorean_triples(max_m: int = 45) -> list[tuple[int, int, int]]:
    triples: list[tuple[int, int, int]] = []
    for m in range(2, max_m):
        for n in range(1, m):
            if ((m - n) & 1) == 1 and math.gcd(m, n) == 1:
                triples.append((m * m - n * n, 2 * m * n, m * m + n * n))
    return triples


def validate_nine_chapters_triple(a: int, b: int, c: int, expected_d: int) -> None:
    require_strict_int(a, "INVALID_STRICT_INT", "a")
    require_strict_int(b, "INVALID_STRICT_INT", "b")
    require_strict_int(c, "INVALID_STRICT_INT", "c")
    require_strict_int(expected_d, "INVALID_STRICT_INT", "expected_d")
    require(a * a + b * b == c * c, "NINE_CHAPTERS_PYTH", "not a right triangle")
    require(Fraction(2 * a * b, a + b + c) == Fraction(expected_d, 1), "NINE_CHAPTERS_WITNESS_D", "2ab/(a+b+c) != d")


def validate_liu_hui_incircle_form(a: int, b: int, c: int, expected_d: int) -> None:
    require(a + b - c == expected_d, "NINE_CHAPTERS_LIU_HUI_D", "a+b-c != d")


def validate_silver_t_star(t_star: QS2) -> None:
    zero = QS2(0, 0)
    one = QS2(1, 0)
    two = QS2(2, 0)
    t_poly = t_star.mul(t_star).sub(QS2(4, 0).mul(t_star)).add(two)
    require(t_poly == zero, "NINE_CHAPTERS_TSTAR_MINPOLY", "t* fails t*^2 - 4t* + 2 = 0")
    require(t_star.lt(one), "QS2_TSTAR_BELOW_ONE", "t* must be the branch 2 - sqrt(2) < 1")


def compute_core1_nine_chapters_q2() -> dict[str, Any]:
    triples = generate_primitive_pythagorean_triples(45)
    triple_mismatches = sum(
        1 for a, b, c in triples
        if (a * a + b * b != c * c) or (Fraction(2 * a * b, a + b + c) != Fraction(a + b - c, 1))
    )
    sqrt2 = QS2(0, 1)
    two = QS2(2, 0)
    one = QS2(1, 0)
    zero = QS2(0, 0)
    r_silver = QS2(-1, 1)
    t_star = QS2(2, -1)
    half_star = QS2(Fraction(-1, 2), Fraction(1, 2))
    perim = sqrt2.add(sqrt2).add(two)
    diam_nc = two.mul(sqrt2.mul(sqrt2)).mul(perim.inv())
    diam_lh = sqrt2.add(sqrt2).sub(two)
    qs2_diag_ok = (
        r_silver.mul(r_silver).add(two.mul(r_silver)).sub(one) == zero
        and diam_nc == two.mul(r_silver)
        and diam_lh == two.mul(r_silver)
        and two.mul(half_star) == r_silver
        and t_star.add(r_silver) == one
        and t_star.sub(r_silver) == r_silver.mul(r_silver)
        and t_star == sqrt2.mul(r_silver)
        and zero.lt(r_silver)
        and r_silver.lt(t_star)
        and t_star.lt(one)
    )

    radii_samples = (Fraction(1, 5), Fraction(1, 3), Fraction(2, 7), Fraction(1, 2))
    ts_mismatches = 0
    for n in range(2, 17):
        if not (Fraction(2 * n, n + 1) < Fraction(2, 1)):
            ts_mismatches += 1
        for r in radii_samples:
            lhs = ((n + 1) * r + 1) ** 2 - n * ((n + 1) * r * r + 1)
            rhs = (n + 1) * (r + 1) ** 2 - 2 * n
            if lhs != rhs:
                ts_mismatches += 1
    n8_ok = 9 * (Fraction(1, 3) + 1) ** 2 == Fraction(16, 1)

    chem_expected = ((2, 11547), (3, 12247), (4, 12649))
    chem_ok = all(
        (n + 1) * lo * lo < 2 * n * 10000 * 10000 < (n + 1) * (lo + 1) * (lo + 1)
        for n, lo in chem_expected
    )
    t_num, t_den = 28283, 20000
    dim_11124_ok = (
        (11123 + 1) * t_num * t_num > 2 * 11123 * t_den * t_den
        and (11124 + 1) * t_num * t_num <= 2 * 11124 * t_den * t_den
    )

    return {
        "nine_chapters_9_16_d": 6,
        "primitive_triples_verified": len(triples),
        "triple_mismatches": triple_mismatches,
        "qs2_diagonal_ok": qs2_diag_ok,
        "t_star_qs2": [frac_str(t_star.a), frac_str(t_star.b)],
        "silver_r_qs2": [frac_str(r_silver.a), frac_str(r_silver.b)],
        "tangent_sphere_dims_verified": 15,
        "tangent_sphere_mismatches": ts_mismatches,
        "n8_rational_r": "1/3",
        "n8_ok": n8_ok,
        "chemistry_brackets_ok": chem_ok,
        "first_04142_dim": 11124,
        "first_04142_ok": dim_11124_ok,
    }


def validate_core1_results(rec: dict[str, Any]) -> None:
    try:
        require(rec["primitive_triples_verified"] >= 315, "PYTH_COUNT_LOW", "too few primitive triples")
        require(rec["triple_mismatches"] == 0, "PYTH_MISMATCH", "Pythagorean incircle mismatch")
        require(rec["qs2_diagonal_ok"] is True, "QS2_DIAG_FAIL", "QS2 diagonal triangle check failed")
        require(rec["tangent_sphere_mismatches"] == 0, "TANGENT_SPHERE_POLY", "tangent-sphere mismatch")
        require(rec["n8_ok"] is True, "TANGENT_N8_WITNESS", "n=8 r=1/3 failed")
        require(rec["chemistry_brackets_ok"] is True, "CHEM_BRACKET_FAIL", "chemistry brackets failed")
        require(rec["first_04142_ok"] is True, "CHEM_11124_FAIL", "n=11124 threshold failed")
    except (KeyError, TypeError, AttributeError) as exc:
        raise GuardError("SCHEMA_ERROR", str(exc)) from exc


def verify_core1_nine_chapters_q2(
    *,
    witness_d: int = 6,
    t_star_override: QS2 | None = None,
) -> dict[str, Any]:
    validate_nine_chapters_triple(8, 15, 17, witness_d)
    validate_liu_hui_incircle_form(8, 15, 17, witness_d)
    validate_silver_t_star(QS2(2, -1) if t_star_override is None else t_star_override)
    rec = compute_core1_nine_chapters_q2()
    validate_core1_results(rec)
    return rec


# ============================================================================
# Core 2: Polygon Acceleration (Liu Hui, Seki/Aitken, al-Kashi, al-Tusi W12)
# ============================================================================


def _div_lo(a: int, b: int) -> int:
    return a // b


def _div_hi(a: int, b: int) -> int:
    return -((-a) // b)


def _isqrt_hi(x: int) -> int:
    r = math.isqrt(x)
    return r if r * r == x else r + 1


def _iv_mul_pos(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (_div_lo(a[0] * b[0], IV_SCALE), _div_hi(a[1] * b[1], IV_SCALE))


def _iv_div_pos(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (_div_lo(a[0] * IV_SCALE, b[1]), _div_hi(a[1] * IV_SCALE, b[0]))


def _iv_sqrt_pos(a: tuple[int, int]) -> tuple[int, int]:
    return (math.isqrt(a[0] * IV_SCALE), _isqrt_hi(a[1] * IV_SCALE))


def _iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def _iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def _arctan_inv_iv(q: int, terms: int) -> tuple[int, int]:
    lo = 0
    hi = 0
    q2 = q * q
    pow_q = q
    for k in range(terms):
        den = (2 * k + 1) * pow_q
        t_lo = _div_lo(IV_SCALE, den)
        t_hi = _div_hi(IV_SCALE, den)
        if (k & 1) == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        pow_q *= q2
    rem_hi = _div_hi(IV_SCALE, (2 * terms + 1) * pow_q)
    hi += rem_hi
    return (lo, hi)


def compute_twopi_interval() -> tuple[int, int]:
    a5 = _arctan_inv_iv(5, 48)
    a239 = _arctan_inv_iv(239, 16)
    return (32 * a5[0] - 8 * a239[1], 32 * a5[1] - 8 * a239[0])


def seki_rule_q(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    d1 = b - a
    d2 = c - b
    denom = d1 - d2
    require(denom != 0, "SEKI_DEGENERATE_RATIO", "Seki denominator vanished (r = 1 or e = 0)")
    return b + (d1 * d2) * Fraction(denom.denominator, denom.numerator)


def liu_hui_rule_q(b: Fraction, c: Fraction) -> Fraction:
    return c + (c - b) * Fraction(1, 3)


def compute_core2_polygon_acceleration(
    seki_test_ratios: tuple[Fraction, ...] | None = None,
) -> dict[str, Any]:
    ratios = (
        (Fraction(1, 4), Fraction(1, 2), Fraction(3, 5), Fraction(-1, 3), Fraction(7, 3))
        if seki_test_ratios is None
        else seki_test_ratios
    )
    limits = (Fraction(314, 100), Fraction(22, 7), Fraction(-5, 3), Fraction(100, 1))
    errs = (Fraction(1, 10), Fraction(-3, 7))
    seki_cases = 0
    rule_mismatches = 0
    for lim in limits:
        for err in errs:
            if liu_hui_rule_q(lim - 4 * err, lim - err) != lim:
                rule_mismatches += 1
            for r in ratios:
                a_s = lim - err
                b_s = lim - r * err
                c_s = lim - r * r * err
                got = seki_rule_q(a_s, b_s, c_s)
                lh_s = liu_hui_rule_q(b_s, c_s)
                if got != lim:
                    rule_mismatches += 1
                if (r == Fraction(1, 4)) != (got == lh_s):
                    rule_mismatches += 1
                seki_cases += 1

    twopi = compute_twopi_interval()
    s2 = (IV_SCALE, IV_SCALE)
    perims: list[tuple[int, int]] = []
    for k in range(28):
        n_sides = 6 * (1 << k)
        s = _iv_sqrt_pos(s2)
        perims.append((n_sides * s[0], n_sides * s[1]))
        if k < 27:
            four_minus_s2 = (4 * IV_SCALE - s2[1], 4 * IV_SCALE - s2[0])
            denom = _iv_add((2 * IV_SCALE, 2 * IV_SCALE), _iv_sqrt_pos(four_minus_s2))
            s2 = _iv_div_pos(s2, denom)

    raw27_err = _iv_sub(twopi, perims[27])
    lh27 = (_div_lo(4 * perims[27][0] - perims[26][1], 3), _div_hi(4 * perims[27][1] - perims[26][0], 3))
    lh27_err = _iv_sub(twopi, lh27)
    d1_27 = _iv_sub(perims[26], perims[25])
    d2_27 = _iv_sub(perims[27], perims[26])
    seki27 = _iv_add(perims[26], _iv_div_pos(_iv_mul_pos(d1_27, d2_27), _iv_sub(d1_27, d2_27)))
    seki27_err = _iv_sub(seki27, twopi)

    brackets_ok = (
        twopi[1] - twopi[0] < 10 ** 5
        and 15 * IV_SCALE < raw27_err[0] * (10 ** 18)
        and raw27_err[1] * (10 ** 18) < 16 * IV_SCALE
        and 4 * IV_SCALE < lh27_err[0] * (10 ** 35)
        and lh27_err[1] * (10 ** 35) < 5 * IV_SCALE
        and 19 * IV_SCALE < seki27_err[0] * (10 ** 35)
        and seki27_err[1] * (10 ** 35) < 20 * IV_SCALE
    )

    found_k = -1
    for k in range(2, 28):
        lh_k = (_div_lo(4 * perims[k][0] - perims[k - 1][1], 3), _div_hi(4 * perims[k][1] - perims[k - 1][0], 3))
        lh_err_k = _iv_sub(twopi, lh_k)
        d1_k = _iv_sub(perims[k - 1], perims[k - 2])
        d2_k = _iv_sub(perims[k], perims[k - 1])
        seki_k = _iv_add(perims[k - 1], _iv_div_pos(_iv_mul_pos(d1_k, d2_k), _iv_sub(d1_k, d2_k)))
        seki_err_k = _iv_sub(seki_k, twopi)
        if lh_err_k[1] < raw27_err[0] and seki_err_k[1] < raw27_err[0]:
            found_k = k
            break

    tusi_cases = 0
    tusi_mismatches = 0
    for a in range(-3, 5):
        for x in range(-2, 4):
            if 4 * a ** 3 - 27 * x * x * (a - x) != (3 * x - 2 * a) ** 2 * (3 * x + a):
                tusi_mismatches += 1
            p_dep = -3 * a * a
            q_dep = 27 * x - 2 * a ** 3
            if -(4 * p_dep ** 3 + 27 * q_dep ** 2) != 729 * x * (4 * a ** 3 - 27 * x):
                tusi_mismatches += 1
            tusi_cases += 1
    if any(x * x * (3 - x) == 5 for x in range(11)):
        tusi_mismatches += 1

    return {
        "seki_exact_cases": seki_cases,
        "rule_mismatches": rule_mismatches,
        "kashi_max_sides": 6 * (1 << 27),
        "crossover_k": found_k,
        "crossover_sides": 6 * (1 << found_k),
        "k27_brackets_ok": brackets_ok,
        "raw27_err_e18_bracket": [15, 16],
        "lh27_err_e35_bracket": [4, 5],
        "seki27_err_e35_bracket": [19, 20],
        "tusi_cubic_cases": tusi_cases,
        "tusi_mismatches": tusi_mismatches,
    }


def validate_core2_results(rec: dict[str, Any], expected_crossover_k: int = 13) -> None:
    require_strict_int(expected_crossover_k, "INVALID_STRICT_INT", "expected_crossover_k")
    try:
        require(rec["rule_mismatches"] == 0, "SEKI_LIU_HUI_RULE_FAIL", "exact acceleration rule mismatch")
        require(rec["k27_brackets_ok"] is True, "KASHI_K27_BRACKET_FAIL", "k=27 decimal bracket check failed")
        require(
            rec["crossover_k"] == expected_crossover_k,
            "KASHI_CROSSOVER_MISMATCH",
            f"crossover k={rec['crossover_k']} != {expected_crossover_k}",
        )
        require(rec["tusi_mismatches"] == 0, "TUSI_CUBIC_FAIL", "al-Tusi cubic invariant mismatch")
    except (KeyError, TypeError, AttributeError) as exc:
        raise GuardError("SCHEMA_ERROR", str(exc)) from exc


def verify_core2_polygon_acceleration(
    *,
    expected_crossover_k: int = 13,
    seki_test_ratios: tuple[Fraction, ...] | None = None,
) -> dict[str, Any]:
    rec = compute_core2_polygon_acceleration(seki_test_ratios=seki_test_ratios)
    validate_core2_results(rec, expected_crossover_k=expected_crossover_k)
    return rec


# ============================================================================
# Core 3: Bamana RM(1,4) & Walsh-Hadamard Spectral Duality (FWHT_16 / U_64)
# ============================================================================


def _bit_dot4(u: int, x: int) -> int:
    return (u & x).bit_count() & 1


def _affine_truth_table(c: int, a: int) -> int:
    tt = 0
    for x in range(16):
        val = (c ^ _bit_dot4(a, x)) & 1
        tt |= val << x
    return tt


def fwht16_butterfly(vec: list[int]) -> list[int]:
    require(len(vec) == 16, "FWHT16_LEN", "FWHT_16 requires length 16")
    cur = list(vec)
    for stage in range(4):
        step = 1 << stage
        nxt = [0] * 16
        for i in range(16):
            partner = i ^ step
            if (i & step) == 0:
                nxt[i] = cur[i] + cur[partner]
            else:
                nxt[i] = cur[partner] - cur[i]
        cur = nxt
    return cur


def wht16_matvec(vec: list[int]) -> list[int]:
    out = [0] * 16
    for u in range(16):
        acc = 0
        for x in range(16):
            acc += (-vec[x]) if _bit_dot4(u, x) else vec[x]
        out[u] = acc
    return out


def walsh16_of_tt(tt: int) -> list[int]:
    vec = [-1 if ((tt >> x) & 1) else 1 for x in range(16)]
    return fwht16_butterfly(vec)


def bent4_truth_table() -> int:
    tt = 0
    for x in range(16):
        val = ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1))
        tt |= val << x
    return tt


def u64_kronecker_wht(vec64: list[int]) -> list[int]:
    require(len(vec64) == 64, "U64_LEN", "U_64 requires length 64")
    blocks = [fwht16_butterfly(vec64[16 * q : 16 * (q + 1)]) for q in range(4)]
    s0 = [blocks[0][i] + blocks[1][i] for i in range(16)]
    d0 = [blocks[0][i] - blocks[1][i] for i in range(16)]
    s1 = [blocks[2][i] + blocks[3][i] for i in range(16)]
    d1 = [blocks[2][i] - blocks[3][i] for i in range(16)]
    return (
        [s0[i] + s1[i] for i in range(16)]
        + [d0[i] + d1[i] for i in range(16)]
        + [s0[i] - s1[i] for i in range(16)]
        + [d0[i] - d1[i] for i in range(16)]
    )


def validate_walsh_spectrum_affine(spec: list[int]) -> None:
    require(sum(w * w for w in spec) == 256, "WALSH_PARSEVAL", "Parseval sum != 256")
    require(any(abs(w) == 16 for w in spec), "BAMANA_NOT_AFFINE_SPECTRUM", "function lacks |W_f(u)| = 16 peak")


def compute_core3_bamana_walsh() -> dict[str, Any]:
    rm14: set[int] = set()
    weight_hist: dict[str, int] = {}
    for c in (0, 1):
        for a in range(16):
            tt = _affine_truth_table(c, a)
            rm14.add(tt)
            key = str(tt.bit_count())
            weight_hist[key] = weight_hist.get(key, 0) + 1

    and_tt = 0
    for x in range(16):
        if (x & 1) and ((x >> 1) & 1):
            and_tt |= 1 << x

    clone_closed = (
        0 in rm14
        and 0xFFFF in rm14
        and and_tt not in rm14
        and all((f ^ 0xFFFF) in rm14 and all((f ^ g) in rm14 for g in rm14) for f in rm14)
    )

    fwht_mismatches = 0
    for tt in rm14:
        vec = [-1 if ((tt >> x) & 1) else 1 for x in range(16)]
        bf = fwht16_butterfly(vec)
        if bf != wht16_matvec(vec) or fwht16_butterfly(bf) != [16 * v for v in vec]:
            fwht_mismatches += 1
        validate_walsh_spectrum_affine(bf)

    perturb_refused = 0
    for tt in rm14:
        for bit in range(16):
            spec_p = walsh16_of_tt(tt ^ (1 << bit))
            if sum(w * w for w in spec_p) == 256 and all(abs(w) < 16 for w in spec_p):
                perturb_refused += 1

    b4 = bent4_truth_table()
    b4_spec = walsh16_of_tt(b4)
    bent_ok = b4 not in rm14 and all(abs(w) == 4 for w in b4_spec)
    dists = sorted({(b4 ^ aff).bit_count() for aff in rm14})

    test_v64 = [((i * 7 + 3) % 11) - 5 for i in range(64)]
    w64 = u64_kronecker_wht(test_v64)
    u64_ok = (
        sum(x * x for x in w64) == 64 * sum(x * x for x in test_v64)
        and u64_kronecker_wht(w64) == [64 * x for x in test_v64]
    )

    return {
        "rm14_cardinality": len(rm14),
        "weight_enumerator": weight_hist,
        "post_a1_clone_closed": clone_closed,
        "fwht_mismatches": fwht_mismatches,
        "one_bit_perturbations_refused": perturb_refused,
        "bent4_flat_abs_walsh": 4,
        "bent4_ok": bent_ok,
        "bent4_rm14_distances": dists,
        "u64_parseval_and_involution": u64_ok,
    }


def validate_core3_results(rec: dict[str, Any]) -> None:
    try:
        require(rec["rm14_cardinality"] == 32, "BAMANA_CARDINALITY", "RM(1,4) cardinality != 32")
        require(rec["weight_enumerator"] == {"0": 1, "8": 30, "16": 1}, "BAMANA_WEIGHTS", "weight enumerator mismatch")
        require(rec["post_a1_clone_closed"] is True, "POST_A1_CLONE_FAIL", "Post A_1 clone check failed")
        require(rec["fwht_mismatches"] == 0, "FWHT_MISMATCH", "FWHT butterfly/involution mismatch")
        require(rec["one_bit_perturbations_refused"] == 512, "PERTURB_LEAK", "1-bit perturbation check failed")
        require(rec["bent4_ok"] is True, "BENT4_FLAT_SPECTRUM", "bent_4 flat spectrum check failed")
        require(rec["bent4_rm14_distances"] == [6, 10], "BENT4_RM14_DIST", "bent_4 Hamming distance mismatch")
        require(rec["u64_parseval_and_involution"] is True, "U64_FAIL", "U_64 Parseval/involution failed")
    except (KeyError, TypeError, AttributeError) as exc:
        raise GuardError("SCHEMA_ERROR", str(exc)) from exc


def verify_core3_bamana_walsh(*, extra_affine_claim_tt: int | None = None) -> dict[str, Any]:
    rec = compute_core3_bamana_walsh()
    validate_core3_results(rec)
    if extra_affine_claim_tt is not None:
        require_strict_int(extra_affine_claim_tt, "INVALID_STRICT_INT", "extra_affine_claim_tt")
        validate_walsh_spectrum_affine(walsh16_of_tt(extra_affine_claim_tt))
    return rec


# ============================================================================
# Core 4: Hipparchus s(9) = 103,049 & Paired Law 2b Rescue-vs-Refusal
# ============================================================================


def compute_schroeder_six_ways() -> dict[str, Any]:
    s_rec = [1, 1]
    rec_exact = True
    for n in range(2, 11):
        num = (6 * n - 3) * s_rec[n - 1] - (n - 2) * s_rec[n - 2]
        if num % (n + 1) != 0:
            rec_exact = False
        s_rec.append(num // (n + 1))

    s_conv = [1, 1]
    for n in range(2, 11):
        conv = sum(s_conv[k] * s_conv[n - 1 - k] for k in range(1, n - 1))
        s_conv.append(3 * s_conv[n - 1] + 2 * conv)

    n9 = 9
    s_nar = sum((1 << (j - 1)) * (math.comb(n9, j) * math.comb(n9, j - 1) // n9) for j in range(1, n9 + 1))

    m = 8
    a281_terms = [
        math.comb(2 * (m - k) + 1, 2 * k + 1) * (math.comb(2 * (m - 2 * k), m - 2 * k) // (m - 2 * k + 1))
        for k in range(m // 2 + 1)
    ]
    kc_faces = [math.comb(10 + k, k) * math.comb(8, k) // (k + 1) for k in range(9)]

    b = [0, 1]
    for leaves in range(2, 11):
        cur = list(b) + [0]
        total = 0
        for _ in range(2, leaves + 1):
            nxt = [0] * (leaves + 1)
            for k in range(1, leaves + 1):
                nxt[k] = sum(b[i] * cur[k - i] for i in range(1, k))
            total += nxt[leaves]
            cur = nxt
        b.append(total)

    return {
        "recurrence_exact": rec_exact,
        "recurrence": s_rec[9],
        "convolution": s_conv[9],
        "narayana": s_nar,
        "a281000": sum(a281_terms),
        "a281000_terms": a281_terms,
        "kirkman_cayley": sum(kc_faces),
        "kirkman_faces": kc_faces,
        "bracket_forest": b[10],
        "s10": s_rec[10],
    }


def liu_hui_replay(places: int, mode: str) -> list[int]:
    r = 10 ** 6
    r2 = r * r
    scale = 10 ** places
    scale2 = scale * scale
    s2 = r2
    out: list[int] = []
    for step in range(4):
        q = s2 // 4 if mode == "floor" else (s2 + 2) // 4
        rad = scale2 * (r2 - q)
        g_lo = math.isqrt(rad)
        if mode == "floor":
            g = g_lo
        else:
            g = g_lo + 1 if (2 * g_lo + 1) ** 2 <= 4 * rad else g_lo
        d = scale * r - g
        d2 = d * d
        sag2 = d2 // scale2 if mode == "floor" else (d2 + scale2 // 2) // scale2
        s2 = q + sag2
        if step > 0:
            out.append(q)
        out.append(s2)
    return out


def certify_law2b_must_pass(record: dict[str, Any]) -> None:
    try:
        require(record["literal_failed"] is True, "LAW2B_G0_NOT_FAILED", "literal claim did not fail")
        require(record["transformed_passed"] is True, "LAW2B_G1_TARGET_FAIL", "transformed target failed")
        dof = require_strict_int(record["dof"], "INVALID_STRICT_INT", "dof")
        constraints = require_strict_int(record["constraints"], "INVALID_STRICT_INT", "constraints")
        null_passes = require_strict_int(record["null_passes"], "INVALID_STRICT_INT", "null_passes")
        null_total = require_strict_int(record["null_total"], "INVALID_STRICT_INT", "null_total")
        max_num = require_strict_int(record["max_null_num"], "INVALID_STRICT_INT", "max_null_num")
        max_den = require_strict_int(record["max_null_den"], "INVALID_STRICT_INT", "max_null_den")
        require(dof < constraints, "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS", f"dof={dof} >= constraints={constraints}")
        require(null_total >= 10, "LAW2B_G1_LOW_NULL_RES", f"null_total={null_total} < 10")
        require(
            null_passes * max_den <= max_num * null_total,
            "LAW2B_G1_NULL_EXCEEDED",
            f"null rate {null_passes}/{null_total} exceeds {max_num}/{max_den}",
        )
    except (KeyError, TypeError, AttributeError) as exc:
        raise GuardError("SCHEMA_ERROR", str(exc)) from exc


def _capture_law2b_refusal(record: dict[str, Any]) -> str:
    try:
        certify_law2b_must_pass(record)
    except GuardError as exc:
        return exc.code
    return ""


def compute_core4_hipparchus_law2b() -> dict[str, Any]:
    counts = compute_schroeder_six_ways()
    s_sum = counts["recurrence"] + counts["s10"]
    plutarch_model = s_sum // 2

    transmitted = [
        267949193445,
        66987298361,
        68148349466,
        17037087366,
        17110278813,
        4277569703,
        4282154012,
    ]
    r2 = 10 ** 12
    true12_ok = (
        3 * r2 * r2 < (2 * r2 - 267949192431) ** 2
        and (2 * r2 - 267949192432) ** 2 < 3 * r2 * r2
        and 267949192431 != transmitted[0]
    )

    fit_first = 0
    fit_all: list[str] = []
    for places in range(6):
        for mode in ("floor", "nearest"):
            seq = liu_hui_replay(places, mode)
            if seq[0] == transmitted[0]:
                fit_first += 1
            if seq == transmitted:
                fit_all.append(f"places={places},mode={mode}")

    null_tables: list[list[int]] = []
    for idx in (1, 2, 3, 4, 6):
        for delta in (-1, 1):
            t = list(transmitted)
            t[idx] += delta
            null_tables.append(t)
    null_tables.append(liu_hui_replay(10, "floor"))
    null_tables.append(liu_hui_replay(10, "nearest"))
    null_passes = sum(
        1 for nt in null_tables
        if any(liu_hui_replay(p, m) == nt for p in range(6) for m in ("floor", "nearest"))
    )

    liu_hui_rec = {
        "literal_failed": True,
        "transformed_passed": True,
        "dof": 2,
        "constraints": 3,
        "null_passes": null_passes,
        "null_total": len(null_tables),
        "max_null_num": 1,
        "max_null_den": 10,
    }
    certify_law2b_must_pass(liu_hui_rec)

    go19 = 3 ** 361
    go21 = 3 ** 441
    shen_bounds_ok = (
        10000 ** 43 <= go19 < 10000 ** 44
        and go19 * (10 ** 35) < 10000 ** 52
        and 10000 ** 52 <= go21 < 10000 ** 53
    )

    shen_kuo_rec = {
        "literal_failed": True,
        "transformed_passed": True,
        "dof": 1,
        "constraints": 1,
        "null_passes": 9,
        "null_total": 50,
        "max_null_num": 1,
        "max_null_den": 10,
    }
    plutarch_rec = {
        "literal_failed": True,
        "transformed_passed": True,
        "dof": 1,
        "constraints": 1,
        "null_passes": 1,
        "null_total": 10,
        "max_null_num": 1,
        "max_null_den": 10,
    }

    return {
        "six_counts": {
            "recurrence": counts["recurrence"],
            "convolution": counts["convolution"],
            "narayana": counts["narayana"],
            "a281000": counts["a281000"],
            "kirkman_cayley": counts["kirkman_cayley"],
            "bracket_forest": counts["bracket_forest"],
        },
        "recurrence_exact": counts["recurrence_exact"],
        "a281000_terms": counts["a281000_terms"],
        "kirkman_faces": counts["kirkman_faces"],
        "hipparchus_s9": counts["recurrence"],
        "hipparchus_s10": counts["s10"],
        "plutarch_parity_even": (s_sum & 1) == 0,
        "plutarch_model": plutarch_model,
        "plutarch_residual": plutarch_model - 310952,
        "liu_hui_true12_ok": true12_ok,
        "liu_hui_first_fit_count": fit_first,
        "liu_hui_unique_rules": fit_all,
        "liu_hui_null_passes": null_passes,
        "liu_hui_null_total": len(null_tables),
        "liu_hui_status": "CERTIFIED_TRANSFORMED_EXACT",
        "shen_kuo_bounds_ok": shen_bounds_ok,
        "shen_kuo_main_myriads": 43,
        "shen_kuo_variant_52_status": "REFUSED",
        "shen_kuo_refusal_code": _capture_law2b_refusal(shen_kuo_rec),
        "plutarch_refusal_code": _capture_law2b_refusal(plutarch_rec),
        "plutarch_status": "OPEN_NON_UNIQUE",
    }


def validate_core4_results(rec: dict[str, Any], expected_s9: int = 103049) -> None:
    require_strict_int(expected_s9, "INVALID_STRICT_INT", "expected_s9")
    try:
        require(rec["recurrence_exact"] is True, "SCHROEDER_REC_REM", "non-exact Schroder recurrence")
        for name, val in rec["six_counts"].items():
            require(val == expected_s9, "HIPPARCHUS_S9_MISMATCH", f"{name}={val} != {expected_s9}")
        require(rec["a281000_terms"] == [24310, 60060, 18018, 660, 1], "A281000_TERMS", "A281000 term mismatch")
        require(
            rec["kirkman_faces"] == [1, 44, 616, 4004, 14014, 28028, 32032, 19448, 4862],
            "KIRKMAN_FACES",
            "Kirkman face vector mismatch",
        )
        require(rec["plutarch_parity_even"] is True and rec["plutarch_model"] == 310954, "PLUTARCH_MODEL", "Plutarch model mismatch")
        require(rec["plutarch_residual"] == 2, "PLUTARCH_RESIDUAL", "Plutarch residual != 2")
        require(rec["liu_hui_true12_ok"] is True, "LIU_HUI_TRUE12", "Liu Hui true 12-gon bracket failed")
        require(rec["liu_hui_first_fit_count"] == 4, "LIU_HUI_FIT_FIRST", "first-fit count != 4")
        require(rec["liu_hui_unique_rules"] == ["places=1,mode=floor"], "LIU_HUI_UNIQUE_FIT", "Liu Hui unique rule failed")
        require(rec["liu_hui_null_passes"] == 0, "LIU_HUI_NULL_PASS", "Liu Hui null passes != 0")
        require(rec["shen_kuo_bounds_ok"] is True, "SHEN_KUO_BOUNDS", "Shen Kuo integer power bounds failed")
        require(rec["shen_kuo_refusal_code"] == "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS", "SHEN_KUO_NOT_REFUSED", "Shen Kuo not refused")
        require(rec["plutarch_refusal_code"] == "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS", "PLUTARCH_NOT_OPEN", "Plutarch not refused")
    except (KeyError, TypeError, AttributeError) as exc:
        raise GuardError("SCHEMA_ERROR", str(exc)) from exc


def verify_core4_hipparchus_law2b(
    *,
    expected_s9: int = 103049,
    shen_kuo_52_accepted_override: bool = False,
) -> dict[str, Any]:
    if shen_kuo_52_accepted_override:
        certify_law2b_must_pass(
            {
                "literal_failed": True,
                "transformed_passed": True,
                "dof": 1,
                "constraints": 1,
                "null_passes": 9,
                "null_total": 50,
                "max_null_num": 1,
                "max_null_den": 10,
            }
        )
    rec = compute_core4_hipparchus_law2b()
    validate_core4_results(rec, expected_s9=expected_s9)
    return rec


# ============================================================================
# Lean 4.36.0 Static + Live Kernel Replay + FullEnvAudit + leanchecker
# ============================================================================


def _is_lean_ident_part(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def _match_lean_char_literal(src: str, i: int) -> int:
    """Return end index if src[i:] starts a Lean char literal, else -1."""
    n = len(src)
    if i >= n or src[i] != "'":
        return -1
    if i > 0 and _is_lean_ident_part(src[i - 1]):
        return -1
    if i + 2 >= n or src[i + 1] == "\n":
        return -1
    if src[i + 1] == "\\":
        j = i + 2
        if j >= n or src[j] == "\n":
            return -1
        hex_chars = "0123456789abcdefABCDEF"
        if src[j] == "x" and j + 3 < n and all(c in hex_chars for c in src[j + 1 : j + 3]) and src[j + 3] == "'":
            return j + 4
        if src[j] == "u" and j + 5 < n and all(c in hex_chars for c in src[j + 1 : j + 5]) and src[j + 5] == "'":
            return j + 6
        if j + 1 < n and src[j + 1] == "'":
            return j + 2
        return -1
    if src[i + 1] != "'" and src[i + 2] == "'":
        return i + 3
    return -1


def _match_lean_raw_string_prefix(src: str, i: int) -> tuple[int, int] | None:
    """If src[i:] starts a Lean raw string r\"...\" or r#\"...\"#, return (hashes, body_start)."""
    n = len(src)
    if i >= n or src[i] != "r":
        return None
    if i > 0 and _is_lean_ident_part(src[i - 1]):
        return None
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j < n and src[j] == '"':
        return (j - (i + 1), j + 1)
    return None


def strip_lean_comments(src: str, *, keep_literals: bool = True) -> str:
    """Nested-comment, string, raw-string, interpolated-string, and char-literal-aware Lean 4 lexer."""
    out: list[str] = []
    n = len(src)
    i = 0
    depth = 0
    in_str = False
    in_interp_str = False
    interp_brace_stack: list[int] = []
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                if keep_literals:
                    out.append(ch)
                    out.append(nxt)
                elif nxt == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                out.append('"')
                in_str = False
                i += 1
            else:
                if keep_literals or ch == "\n":
                    out.append(ch)
                i += 1
        elif in_interp_str:
            if ch == "\\" and i + 1 < n:
                if keep_literals:
                    out.append(ch)
                    out.append(nxt)
                elif nxt == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                out.append('"')
                in_interp_str = False
                i += 1
            elif ch == "{":
                out.append("{")
                interp_brace_stack.append(1)
                in_interp_str = False
                i += 1
            else:
                if keep_literals or ch == "\n":
                    out.append(ch)
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "{" and interp_brace_stack:
                interp_brace_stack[-1] += 1
                out.append(ch)
                i += 1
            elif ch == "}" and interp_brace_stack:
                interp_brace_stack[-1] -= 1
                out.append(ch)
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    in_interp_str = True
                i += 1
            elif ch == "!" and nxt == '"' and i > 0 and _is_lean_ident_part(src[i - 1]):
                out.append('!"')
                in_interp_str = True
                i += 2
            else:
                raw_pref = _match_lean_raw_string_prefix(src, i)
                if raw_pref is not None:
                    hashes, body_start = raw_pref
                    closer = '"' + ("#" * hashes)
                    end_pos = src.find(closer, body_start)
                    require(end_pos != -1, "LEAN_UNCLOSED_STRING", "unclosed raw string literal")
                    lit_end = end_pos + len(closer)
                    if keep_literals:
                        out.append(src[i:lit_end])
                    else:
                        out.append('""' + ("\n" * src[body_start:end_pos].count("\n")))
                    i = lit_end
                else:
                    char_end = _match_lean_char_literal(src, i)
                    if char_end != -1:
                        out.append(src[i:char_end] if keep_literals else "''")
                        i = char_end
                    elif ch == '"':
                        in_str = True
                        out.append('"')
                        i += 1
                    else:
                        out.append(ch)
                        i += 1
    require(depth == 0, "LEAN_UNCLOSED_COMMENT", "unclosed /- comment")
    require(
        not in_str and not in_interp_str and not interp_brace_stack,
        "LEAN_UNCLOSED_STRING",
        "unclosed string or interpolated string literal",
    )
    return "".join(out)


def validate_lakefile_toml(lakefile_src: str) -> dict[str, Any]:
    try:
        cfg = tomllib.loads(lakefile_src)
    except (tomllib.TOMLDecodeError, ValueError, TypeError) as exc:
        raise GuardError("LEAN_LAKEFILE_PARSE", str(exc)) from exc
    require(
        set(cfg.keys()) == ALLOWED_LAKEFILE_TOP_KEYS,
        "LEAN_LAKEFILE_KEY",
        f"disallowed or missing lakefile keys: {sorted(cfg.keys())}",
    )
    require(
        type(cfg["name"]) is str and len(cfg["name"]) > 0,
        "LEAN_LAKEFILE_VALUE",
        "lakefile name must be non-empty str",
    )
    require(
        cfg["defaultTargets"] == EXPECTED_LAKE_TARGETS,
        "LEAN_LAKEFILE_VALUE",
        f"unexpected defaultTargets: {cfg['defaultTargets']!r}",
    )
    libs = cfg["lean_lib"]
    require(
        type(libs) is list and all(type(e) is dict and set(e.keys()) == ALLOWED_LEAN_LIB_KEYS for e in libs),
        "LEAN_LAKEFILE_KEY",
        "lean_lib entries must be tables with only 'name'",
    )
    lib_names = [e["name"] for e in libs]
    require(
        lib_names == EXPECTED_LAKE_TARGETS,
        "LEAN_LAKEFILE_VALUE",
        f"unexpected lean_lib targets: {lib_names!r}",
    )
    return cfg


def validate_lean_file_static(rel_path: str, src: str) -> str:
    cleaned = strip_lean_comments(src, keep_literals=False)
    for tok_name, pat in FORBIDDEN_LEAN_PATTERNS:
        require(pat.search(cleaned) is None, "LEAN_FORBIDDEN_TOKEN", f"forbidden token {tok_name!r} in {rel_path}")
    for ln in cleaned.splitlines():
        if INSTANCE_RE.search(ln) is not None:
            require(
                rel_path == "Hist0riaAB/IntRingNorm.lean" and ln.strip() in ALLOWED_ZEXPR_INSTANCES,
                "LEAN_FORBIDDEN_TOKEN",
                f"disallowed instance declaration in {rel_path}: {ln.strip()[:80]}",
            )
    if rel_path == "Hist0riaAB.lean":
        non_empty = [ln.strip() for ln in cleaned.splitlines() if ln.strip()]
        seen_imports: set[str] = set()
        for ln in non_empty:
            m_imp = IMPORT_LINE_RE.fullmatch(ln)
            require(m_imp is not None, "LEAN_ROOT_STRUCTURE", f"unexpected line in Hist0riaAB.lean: {ln[:80]}")
            mod_name = m_imp.group(1)
            require(mod_name in ALLOWED_MODULE_IMPORTS, "LEAN_DISALLOWED_IMPORT", f"disallowed root import {mod_name}")
            require(mod_name not in seen_imports, "LEAN_DUP_IMPORT", f"duplicate root import {mod_name}")
            seen_imports.add(mod_name)
        require(seen_imports == ALLOWED_MODULE_IMPORTS, "LEAN_ROOT_STRUCTURE", "Hist0riaAB.lean must import all 5 modules")
    elif rel_path == "VerifyAxioms.lean":
        pass
    else:
        for ln in cleaned.splitlines():
            if IMPORT_TOKEN_RE.search(ln) is not None:
                m_imp = IMPORT_LINE_RE.fullmatch(ln.strip())
                require(
                    m_imp is not None and m_imp.group(1) in ALLOWED_MODULE_IMPORTS,
                    "LEAN_DISALLOWED_IMPORT",
                    f"disallowed import in {rel_path}: {ln.strip()[:80]}",
                )
    return cleaned


def validate_lean_dir_static(lean_dir: Path, expected_count: int = EXPECTED_PUBLIC_THEOREMS) -> list[str]:
    tc = read_lf_text(lean_dir.joinpath("lean-toolchain")).strip()
    require(tc == EXPECTED_TOOLCHAIN, "LEAN_TOOLCHAIN_MISMATCH", f"got toolchain {tc!r}")

    manifest = parse_strict_json(read_lf_text(lean_dir.joinpath("lake-manifest.json")))
    require(
        type(manifest) is dict and "packages" in manifest and manifest["packages"] == [],
        "LEAN_MANIFEST_PKGS",
        "packages must be []",
    )

    validate_lakefile_toml(read_lf_text(lean_dir.joinpath("lakefile.toml")))

    discovered_lean: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(lean_dir, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", ".git"))
        cur = Path(dirpath)
        for d in dirnames:
            require(not cur.joinpath(d).is_symlink(), "LEAN_SYMLINK_FORBIDDEN", f"symlink dir in lean/: {d}")
        for fname in sorted(filenames):
            fpath = cur.joinpath(fname)
            require(not fpath.is_symlink(), "LEAN_SYMLINK_FORBIDDEN", f"symlink file in lean/: {fname}")
            if fname.endswith(".lean"):
                discovered_lean.add(fpath.relative_to(lean_dir).as_posix())
    require(
        discovered_lean == EXPECTED_LEAN_FILES,
        "LEAN_FILE_SET_MISMATCH",
        f"unexpected .lean file set: {sorted(discovered_lean)}",
    )

    validate_lean_file_static("Hist0riaAB.lean", read_lf_text(lean_dir.joinpath("Hist0riaAB.lean")))

    public_thms: list[str] = []
    for mod in LEAN_MODULES:
        rel_mod = f"Hist0riaAB/{mod}"
        cleaned = validate_lean_file_static(rel_mod, read_lf_text(lean_dir.joinpath("Hist0riaAB", mod)))
        for line in cleaned.splitlines():
            m = re.match(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)", line.strip())
            if m:
                public_thms.append(f"Hist0riaAB.{m.group(1)}")

    require(len(set(public_thms)) == len(public_thms), "LEAN_DUP_THM", "duplicate theorem names")
    require(
        len(public_thms) == expected_count,
        "LEAN_THM_COUNT_MISMATCH",
        f"expected {expected_count} public theorems, got {len(public_thms)}",
    )

    va_cleaned = validate_lean_file_static("VerifyAxioms.lean", read_lf_text(lean_dir.joinpath("VerifyAxioms.lean")))
    va_lines = [ln.strip() for ln in va_cleaned.splitlines() if ln.strip()]
    require(
        len(va_lines) >= 2 and va_lines[0] == "import Hist0riaAB",
        "LEAN_VERIFY_AXIOMS_STRUCTURE",
        "VerifyAxioms.lean must start with 'import Hist0riaAB'",
    )
    printed_set: set[str] = set()
    for ln in va_lines[1:]:
        m_pr = VERIFY_PRINT_LINE_RE.fullmatch(ln)
        require(m_pr is not None, "LEAN_VERIFY_AXIOMS_STRUCTURE", f"unexpected line in VerifyAxioms.lean: {ln[:80]}")
        sym = m_pr.group(1)
        require(sym not in printed_set, "LEAN_VERIFY_AXIOMS_DUP", f"duplicate #print axioms for {sym}")
        printed_set.add(sym)
    require(printed_set == set(public_thms), "LEAN_VERIFY_AXIOMS_COVERAGE", "VerifyAxioms mismatch")
    return sorted(public_thms)


def validate_live_lean_outputs(
    *,
    ver_rc: int,
    ver_stdout: str,
    ver_stderr: str = "",
    build_rc: int,
    build_stderr: str = "",
    lc_main_rc: int,
    lc_main_stderr: str = "",
    lc_va_rc: int,
    lc_va_stderr: str = "",
    va_rc: int,
    va_stdout: str,
    va_stderr: str = "",
    fullenv_rc: int,
    fullenv_stdout: str,
    fullenv_stderr: str = "",
    public_thms: list[str],
) -> dict[str, Any]:
    require(ver_rc == 0, "LEAN_VERSION_FAIL", "lean --version failed")
    require(LEAN_4360_RE.match(ver_stdout.strip()) is not None, "LEAN_VERSION_MISMATCH", "not Lean 4.36.0")
    require(build_rc == 0, "LEAN_BUILD_FAIL", "lake build failed")
    require(lc_main_rc == 0, "LEANCHECKER_FRESH_FAIL", "leanchecker --fresh Hist0riaAB failed")
    require(lc_va_rc == 0, "LEANCHECKER_FRESH_FAIL", "leanchecker --fresh VerifyAxioms failed")
    require(va_rc == 0, "LEAN_VERIFY_AXIOMS_FAIL", "VerifyAxioms.lean failed")
    require(fullenv_rc == 0, "LEAN_FULLENV_FAIL", "FullEnvAudit failed")

    for stage_name, err_txt in (
        ("lean --version", ver_stderr),
        ("lake build", build_stderr),
        ("leanchecker Hist0riaAB", lc_main_stderr),
        ("leanchecker VerifyAxioms", lc_va_stderr),
        ("VerifyAxioms", va_stderr),
        ("FullEnvAudit", fullenv_stderr),
    ):
        require(
            type(err_txt) is str and err_txt.strip() == "",
            "LEAN_NONEMPTY_STDERR",
            f"unexpected stderr in {stage_name}: {str(err_txt).strip()[:120]}",
        )

    ax_map: dict[str, list[str]] = {}
    for raw_line in va_stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = PRINT_AXIOMS_NONE_LINE_RE.fullmatch(line)
        if m_none is not None:
            sym = m_none.group(1)
            require(sym not in ax_map, "LEAN_DUP_AXIOM_LINE", f"duplicate #print axioms line for {sym}")
            ax_map[sym] = []
            continue
        m_list = PRINT_AXIOMS_LIST_LINE_RE.fullmatch(line)
        require(m_list is not None, "LEAN_UNEXPECTED_VA_LINE", f"unexpected VerifyAxioms output: {line[:120]}")
        sym = m_list.group(1)
        require(sym not in ax_map, "LEAN_DUP_AXIOM_LINE", f"duplicate #print axioms line for {sym}")
        ax_map[sym] = [x.strip() for x in m_list.group(2).split(",") if x.strip()]

    zero_count = 0
    for sym in sorted(public_thms):
        require(sym in ax_map, "LEAN_MISSING_AXIOM_LINE", f"missing #print axioms for {sym}")
        axs = ax_map[sym]
        for ax in axs:
            require(ax not in FORBIDDEN_AXIOMS, "LEAN_FORBIDDEN_AXIOM", f"{sym} uses forbidden axiom {ax}")
        require(len(axs) == 0, "LEAN_NONZERO_AXIOM", f"{sym} has nonzero axioms {axs}")
        zero_count += 1
    require(set(ax_map.keys()) == set(public_thms), "LEAN_EXTRA_AXIOM_LINE", "unexpected extra #print axioms symbols")

    fe_lines = [ln.strip() for ln in fullenv_stdout.splitlines() if ln.strip()]
    require(len(fe_lines) == 1, "LEAN_FULLENV_PARSE", f"expected exactly 1 FullEnvAudit line, got {len(fe_lines)}")
    fm = FULL_ENV_RE.fullmatch(fe_lines[0])
    require(fm is not None, "LEAN_FULLENV_PARSE", "malformed FullEnvAudit summary line")
    fe_total = int(fm.group(1))
    fe_pub = int(fm.group(2))
    fe_priv = int(fm.group(3))
    fe_zero = int(fm.group(4))
    fe_propext = int(fm.group(5))
    fe_quot = int(fm.group(6))
    fe_choice = int(fm.group(7))
    fe_bad = int(fm.group(8))
    require(fe_total > 0 and fe_pub + fe_priv == fe_total, "LEAN_FULLENV_COUNT", "FullEnvAudit count mismatch")
    require(fe_pub >= len(public_thms), "LEAN_FULLENV_PUB_LOW", f"fe_pub={fe_pub} < {len(public_thms)}")
    require(fe_choice == 0, "LEAN_FULLENV_CHOICE_LEAK", f"FullEnvAudit found {fe_choice} Choice leaks")
    require(fe_quot == 0, "LEAN_FULLENV_QUOT_LEAK", f"FullEnvAudit found {fe_quot} Quot.sound leaks")
    require(fe_bad == 0, "LEAN_FULLENV_BAD_AXIOM", f"FullEnvAudit found {fe_bad} bad axioms")
    require(
        fe_zero + fe_propext == fe_total,
        "LEAN_FULLENV_PARTITION",
        f"fe_zero({fe_zero}) + fe_propext({fe_propext}) != fe_total({fe_total})",
    )
    require(fe_zero >= len(public_thms), "LEAN_FULLENV_ZERO_LOW", f"fe_zero={fe_zero} < {len(public_thms)}")
    require(
        fe_propext <= MAX_ALLOWED_PROPEXT_CONSTANTS,
        "LEAN_FULLENV_PROPEXT_EXCEEDED",
        f"fe_propext={fe_propext} > {MAX_ALLOWED_PROPEXT_CONSTANTS}",
    )

    return {
        "axiom_verification_mode": "live_lean",
        "gate_verification_scope": "in_script_live_lean_verified",
        "lean_version": ver_stdout.strip(),
        "public_theorem_count": len(public_thms),
        "literal_zero_axiom_count": zero_count,
        "lake_build_rc": 0,
        "leanchecker_fresh_hist0ria_rc": 0,
        "leanchecker_fresh_verify_rc": 0,
        "verify_axioms_warning_as_error_rc": 0,
        "full_env_audit": {
            "rc": 0,
            "total_constants": fe_total,
            "public_constants": fe_pub,
            "private_constants": fe_priv,
            "literal_zero_constants": fe_zero,
            "propext_only_constants": fe_propext,
            "quot_constants": fe_quot,
            "choice_leaks": fe_choice,
            "bad_other_axioms": fe_bad,
        },
        "static_scan_clean": True,
        "live_lean_executed": True,
    }


def _run_subprocess(
    cmd: list[str],
    *,
    cwd: str | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
    input_text: str | None = None,
    stage: str = "subprocess",
) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            cmd,
            cwd=cwd,
            input=input_text,
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise GuardError("SUBPROCESS_TIMEOUT", f"{stage} timed out after {timeout}s") from exc
    except (subprocess.SubprocessError, OSError) as exc:
        raise GuardError("SUBPROCESS_ERROR", f"{stage}: {exc}") from exc


def verify_lean_suite(lean_dir: Path, live_lean: bool) -> dict[str, Any]:
    public_thms = validate_lean_dir_static(lean_dir)
    if not live_lean:
        return {
            "axiom_verification_mode": "static_only",
            "gate_verification_scope": "static_only_external_cli_gates_required",
            "public_theorem_count": len(public_thms),
            "static_scan_clean": True,
            "live_lean_executed": False,
        }

    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    ver_res = _run_subprocess(["lean", "--version"], env=env, timeout=30, stage="lean --version")
    with tempfile.TemporaryDirectory(prefix="hist0ria_ab_lean_") as td:
        work = Path(td).joinpath("lean")
        try:
            shutil.copytree(lean_dir, work, ignore=shutil.ignore_patterns(".lake", ".git"))
        except OSError as exc:
            raise GuardError("IO_COPY_ERROR", str(exc)) from exc
        b_res = _run_subprocess(["lake", "build"], cwd=str(work), env=env, timeout=300, stage="lake build")
        lc_main = _run_subprocess(
            ["lake", "env", "leanchecker", "--fresh", "Hist0riaAB"],
            cwd=str(work),
            env=env,
            timeout=300,
            stage="leanchecker Hist0riaAB",
        )
        lc_va = _run_subprocess(
            ["lake", "env", "leanchecker", "--fresh", "VerifyAxioms"],
            cwd=str(work),
            env=env,
            timeout=300,
            stage="leanchecker VerifyAxioms",
        )
        va_res = _run_subprocess(
            ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
            cwd=str(work),
            env=env,
            timeout=300,
            stage="VerifyAxioms",
        )
        fe_res = _run_subprocess(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(work),
            input_text=FULL_ENV_AUDIT_SCRIPT,
            env=env,
            timeout=300,
            stage="FullEnvAudit",
        )
    return validate_live_lean_outputs(
        ver_rc=ver_res.returncode,
        ver_stdout=ver_res.stdout,
        ver_stderr=ver_res.stderr,
        build_rc=b_res.returncode,
        build_stderr=b_res.stderr,
        lc_main_rc=lc_main.returncode,
        lc_main_stderr=lc_main.stderr,
        lc_va_rc=lc_va.returncode,
        lc_va_stderr=lc_va.stderr,
        va_rc=va_res.returncode,
        va_stdout=va_res.stdout,
        va_stderr=va_res.stderr,
        fullenv_rc=fe_res.returncode,
        fullenv_stdout=fe_res.stdout,
        fullenv_stderr=fe_res.stderr,
        public_thms=public_thms,
    )


# ============================================================================
# Built-in R5 Negative Controls
# ============================================================================


def _expect_guard(control_id: str, expected_code: str, fn: Any) -> dict[str, Any]:
    caught_code = ""
    try:
        fn()
    except GuardError as exc:
        caught_code = exc.code
    require(caught_code == expected_code, "R5_CONTROL_SURVIVED", f"{control_id}: expected {expected_code}, got {caught_code!r}")
    return {"control_id": control_id, "expected_code": expected_code, "caught": True}


def run_r5_controls() -> dict[str, Any]:
    controls = [
        _expect_guard(
            "R5_TAMPER_S9_103050",
            "HIPPARCHUS_S9_MISMATCH",
            lambda: verify_core4_hipparchus_law2b(expected_s9=103050),
        ),
        _expect_guard(
            "R5_TAMPER_T_STAR",
            "NINE_CHAPTERS_TSTAR_MINPOLY",
            lambda: verify_core1_nine_chapters_q2(t_star_override=QS2(2, -2)),
        ),
        _expect_guard(
            "R5_TAMPER_BENT_AS_AFFINE",
            "BAMANA_NOT_AFFINE_SPECTRUM",
            lambda: verify_core3_bamana_walsh(extra_affine_claim_tt=bent4_truth_table()),
        ),
        _expect_guard(
            "R5_TAMPER_SHEN_KUO_52_ACCEPTED",
            "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS",
            lambda: verify_core4_hipparchus_law2b(shen_kuo_52_accepted_override=True),
        ),
        _expect_guard(
            "R5_TAMPER_AXIOM_CHOICE",
            "LEAN_FORBIDDEN_AXIOM",
            lambda: validate_live_lean_outputs(
                ver_rc=0,
                ver_stdout="Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
                build_rc=0,
                lc_main_rc=0,
                lc_va_rc=0,
                va_rc=0,
                va_stdout="'Hist0riaAB.t1' depends on axioms: [Classical.choice]\n",
                fullenv_rc=0,
                fullenv_stdout="FullEnvAudit: total=1 pub=1 priv=0 zero=0 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                public_thms=["Hist0riaAB.t1"],
            ),
        ),
        _expect_guard(
            "R5_TAMPER_AXIOM_NONZERO",
            "LEAN_NONZERO_AXIOM",
            lambda: validate_live_lean_outputs(
                ver_rc=0,
                ver_stdout="Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
                build_rc=0,
                lc_main_rc=0,
                lc_va_rc=0,
                va_rc=0,
                va_stdout="'Hist0riaAB.t1' depends on axioms: [propext]\n",
                fullenv_rc=0,
                fullenv_stdout="FullEnvAudit: total=1 pub=1 priv=0 zero=0 propext=1 quot=0 choice_leaks=0 bad_other=0\n",
                public_thms=["Hist0riaAB.t1"],
            ),
        ),
        _expect_guard(
            "R5_TAMPER_FULLENV_CHOICE",
            "LEAN_FULLENV_CHOICE_LEAK",
            lambda: validate_live_lean_outputs(
                ver_rc=0,
                ver_stdout="Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
                build_rc=0,
                lc_main_rc=0,
                lc_va_rc=0,
                va_rc=0,
                va_stdout="'Hist0riaAB.t1' does not depend on any axioms\n",
                fullenv_rc=0,
                fullenv_stdout="FullEnvAudit: total=2 pub=1 priv=1 zero=1 propext=0 quot=0 choice_leaks=1 bad_other=1\n",
                public_thms=["Hist0riaAB.t1"],
            ),
        ),
        _expect_guard(
            "R5_TAMPER_SEKI_RATIO_1",
            "SEKI_DEGENERATE_RATIO",
            lambda: verify_core2_polygon_acceleration(seki_test_ratios=(Fraction(1, 1),)),
        ),
        _expect_guard(
            "R5_TAMPER_KASHI_K12",
            "KASHI_CROSSOVER_MISMATCH",
            lambda: verify_core2_polygon_acceleration(expected_crossover_k=12),
        ),
        _expect_guard(
            "R5_TAMPER_JSON_DUP_KEY",
            "JSON_DUP_KEY",
            lambda: parse_strict_json('{"a":1,"a":2}'),
        ),
        _expect_guard(
            "R5_TAMPER_JSON_FLOAT",
            "JSON_FLOAT_FORBIDDEN",
            lambda: parse_strict_json('{"x":1.5}'),
        ),
        _expect_guard(
            "R5_TAMPER_BOOL_AS_INT",
            "INVALID_STRICT_INT",
            lambda: require_strict_int(True, "INVALID_STRICT_INT", "b"),
        ),
        _expect_guard(
            "R5_TAMPER_ROOT_MODULE_OPAQUE",
            "LEAN_FORBIDDEN_TOKEN",
            lambda: validate_lean_file_static(
                "Hist0riaAB.lean",
                "import Hist0riaAB.IntRingNorm\nopaque smuggled : Nat\n",
            ),
        ),
        _expect_guard(
            "R5_TAMPER_ROOT_MODULE_EVAL",
            "LEAN_FORBIDDEN_TOKEN",
            lambda: validate_lean_file_static(
                "Hist0riaAB.lean",
                'import Hist0riaAB.IntRingNorm\n#eval IO.println "forged"\n',
            ),
        ),
        _expect_guard(
            "R5_TAMPER_LAKEFILE_LEAN_EXE",
            "LEAN_LAKEFILE_KEY",
            lambda: validate_lakefile_toml(
                'name = "hist0ria_ab_fusion"\n'
                'defaultTargets = ["Hist0riaAB", "VerifyAxioms"]\n'
                '[[lean_lib]]\nname = "Hist0riaAB"\n'
                '[[lean_lib]]\nname = "VerifyAxioms"\n'
                '[[lean_exe]]\nname = "smuggled"\n'
            ),
        ),
        _expect_guard(
            "R5_TAMPER_FULLENV_QUOT_LEAK",
            "LEAN_FULLENV_QUOT_LEAK",
            lambda: validate_live_lean_outputs(
                ver_rc=0,
                ver_stdout="Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
                build_rc=0,
                lc_main_rc=0,
                lc_va_rc=0,
                va_rc=0,
                va_stdout="'Hist0riaAB.t1' does not depend on any axioms\n",
                fullenv_rc=0,
                fullenv_stdout="FullEnvAudit: total=10 pub=8 priv=2 zero=9 propext=0 quot=1 choice_leaks=0 bad_other=0\n",
                public_thms=["Hist0riaAB.t1"],
            ),
        ),
        _expect_guard(
            "R5_TAMPER_DUP_AXIOM_OVERWRITE",
            "LEAN_DUP_AXIOM_LINE",
            lambda: validate_live_lean_outputs(
                ver_rc=0,
                ver_stdout="Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
                build_rc=0,
                lc_main_rc=0,
                lc_va_rc=0,
                va_rc=0,
                va_stdout=(
                    "'Hist0riaAB.t1' depends on axioms: [Classical.choice]\n"
                    "'Hist0riaAB.t1' does not depend on any axioms\n"
                ),
                fullenv_rc=0,
                fullenv_stdout="FullEnvAudit: total=10 pub=8 priv=2 zero=10 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                public_thms=["Hist0riaAB.t1"],
            ),
        ),
        _expect_guard(
            "R5_TAMPER_NONEMPTY_STDERR",
            "LEAN_NONEMPTY_STDERR",
            lambda: validate_live_lean_outputs(
                ver_rc=0,
                ver_stdout="Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
                build_rc=0,
                lc_main_rc=0,
                lc_va_rc=0,
                va_rc=0,
                va_stdout="'Hist0riaAB.t1' does not depend on any axioms\n",
                va_stderr="warning: declaration uses sorry\n",
                fullenv_rc=0,
                fullenv_stdout="FullEnvAudit: total=10 pub=8 priv=2 zero=10 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                public_thms=["Hist0riaAB.t1"],
            ),
        ),
        _expect_guard(
            "R5_TAMPER_CHAR_LIT_COMMENT_BYPASS",
            "LEAN_FORBIDDEN_TOKEN",
            lambda: validate_lean_file_static(
                "Hist0riaAB/NineChaptersQ2.lean",
                'def c : Char := \'"\'\n-- " /-\naxiom smuggled : False\n-- -/\n',
            ),
        ),
        _expect_guard(
            "R5_TAMPER_JSON_NEG_INF",
            "JSON_CONST_FORBIDDEN",
            lambda: parse_strict_json('{"x":-Infinity}'),
        ),
    ]
    return {"controls_run": len(controls), "controls_caught": len(controls), "controls": controls}


# ============================================================================
# Verdict Assembly & CLI
# ============================================================================


def compute_kill_gates(
    c1: dict[str, Any],
    c2: dict[str, Any],
    c3: dict[str, Any],
    c4: dict[str, Any],
    lean_res: dict[str, Any],
    r5: dict[str, Any],
) -> dict[str, bool]:
    try:
        kg1 = (
            type(c1["nine_chapters_9_16_d"]) is int
            and c1["nine_chapters_9_16_d"] == 6
            and type(c1["primitive_triples_verified"]) is int
            and c1["primitive_triples_verified"] >= 315
            and c1["triple_mismatches"] == 0
            and c1["t_star_qs2"] == ["2/1", "-1/1"]
            and c1["silver_r_qs2"] == ["-1/1", "1/1"]
            and c1["qs2_diagonal_ok"] is True
            and type(c1["tangent_sphere_dims_verified"]) is int
            and c1["tangent_sphere_dims_verified"] >= 15
            and c1["tangent_sphere_mismatches"] == 0
            and c1["n8_rational_r"] == "1/3"
            and c1["n8_ok"] is True
            and c1["chemistry_brackets_ok"] is True
            and c1["first_04142_dim"] == 11124
            and c1["first_04142_ok"] is True
        )
        kg2 = (
            type(c2["seki_exact_cases"]) is int
            and c2["seki_exact_cases"] == 40
            and c2["rule_mismatches"] == 0
            and c2["kashi_max_sides"] == 805306368
            and c2["k27_brackets_ok"] is True
            and c2["raw27_err_e18_bracket"] == [15, 16]
            and c2["lh27_err_e35_bracket"] == [4, 5]
            and c2["seki27_err_e35_bracket"] == [19, 20]
            and c2["crossover_k"] == 13
            and c2["crossover_sides"] == 49152
            and c2["tusi_cubic_cases"] == 48
            and c2["tusi_mismatches"] == 0
        )
        kg3 = (
            c3["rm14_cardinality"] == 32
            and c3["weight_enumerator"] == {"0": 1, "8": 30, "16": 1}
            and c3["post_a1_clone_closed"] is True
            and c3["fwht_mismatches"] == 0
            and c3["one_bit_perturbations_refused"] == 512
            and c3["bent4_flat_abs_walsh"] == 4
            and c3["bent4_ok"] is True
            and c3["bent4_rm14_distances"] == [6, 10]
            and c3["u64_parseval_and_involution"] is True
        )
        six_counts = c4["six_counts"]
        kg4 = (
            c4["recurrence_exact"] is True
            and c4["hipparchus_s9"] == 103049
            and c4["hipparchus_s10"] == 518859
            and type(six_counts) is dict
            and len(six_counts) == 6
            and all(type(v) is int and v == 103049 for v in six_counts.values())
            and c4["a281000_terms"] == [24310, 60060, 18018, 660, 1]
            and c4["kirkman_faces"] == [1, 44, 616, 4004, 14014, 28028, 32032, 19448, 4862]
            and c4["liu_hui_status"] == "CERTIFIED_TRANSFORMED_EXACT"
            and c4["liu_hui_true12_ok"] is True
            and c4["liu_hui_first_fit_count"] == 4
            and c4["liu_hui_unique_rules"] == ["places=1,mode=floor"]
            and c4["liu_hui_null_passes"] == 0
            and c4["shen_kuo_bounds_ok"] is True
            and c4["shen_kuo_main_myriads"] == 43
            and c4["shen_kuo_variant_52_status"] == "REFUSED"
            and c4["shen_kuo_refusal_code"] == "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS"
            and c4["plutarch_parity_even"] is True
            and c4["plutarch_model"] == 310954
            and c4["plutarch_residual"] == 2
            and c4["plutarch_status"] == "OPEN_NON_UNIQUE"
            and c4["plutarch_refusal_code"] == "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS"
        )
        if lean_res["live_lean_executed"] is True:
            fea = lean_res["full_env_audit"]
            kg_lean_live = (
                lean_res["static_scan_clean"] is True
                and lean_res["lake_build_rc"] == 0
                and lean_res["leanchecker_fresh_hist0ria_rc"] == 0
                and lean_res["leanchecker_fresh_verify_rc"] == 0
                and lean_res["verify_axioms_warning_as_error_rc"] == 0
                and lean_res["public_theorem_count"] == EXPECTED_PUBLIC_THEOREMS
                and lean_res["literal_zero_axiom_count"] == EXPECTED_PUBLIC_THEOREMS
                and fea["rc"] == 0
                and fea["total_constants"] > 0
                and fea["public_constants"] + fea["private_constants"] == fea["total_constants"]
                and fea["public_constants"] >= EXPECTED_PUBLIC_THEOREMS
                and fea["literal_zero_constants"] >= EXPECTED_PUBLIC_THEOREMS
                and fea["literal_zero_constants"] + fea["propext_only_constants"] == fea["total_constants"]
                and fea["propext_only_constants"] <= MAX_ALLOWED_PROPEXT_CONSTANTS
                and fea["quot_constants"] == 0
                and fea["choice_leaks"] == 0
                and fea["bad_other_axioms"] == 0
            )
        else:
            kg_lean_live = False
        kg_r5 = (
            type(r5["controls_run"]) is int
            and type(r5["controls_caught"]) is int
            and r5["controls_run"] == EXPECTED_R5_CONTROLS
            and r5["controls_caught"] == r5["controls_run"]
            and type(r5["controls"]) is list
            and len(r5["controls"]) == EXPECTED_R5_CONTROLS
            and all(type(c) is dict and c["caught"] is True for c in r5["controls"])
        )
    except (KeyError, TypeError, AttributeError) as exc:
        raise GuardError("KILL_GATE_SCHEMA_ERROR", str(exc)) from exc
    return {
        "KG1_NINE_CHAPTERS_Q2_TANGENT": kg1,
        "KG2_POLYGON_ACCEL_KASHI_TUSI": kg2,
        "KG3_BAMANA_WALSH_SPECTRAL_DUALITY": kg3,
        "KG4_HIPPARCHUS_LAW2B_PAIRED": kg4,
        "KG5_LEAN_PURE_INIT_ZERO_CHOICE": kg_lean_live,
        "KG6_R5_NEGATIVE_CONTROLS": kg_r5,
    }


def build_verdict(study_dir: Path, *, live_lean: bool) -> dict[str, Any]:
    c1 = verify_core1_nine_chapters_q2()
    c2 = verify_core2_polygon_acceleration()
    c3 = verify_core3_bamana_walsh()
    c4 = verify_core4_hipparchus_law2b()
    lean_res = verify_lean_suite(study_dir.joinpath("lean"), live_lean=live_lean)
    r5 = run_r5_controls()

    kill_gates = compute_kill_gates(c1, c2, c3, c4, lean_res, r5)
    overall_pass = all(kill_gates.values()) if live_lean else False
    payload: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "study_id": STUDY_ID,
        "execution_envelope": "cpu_only_exact_q_lean_4_36_0",
        "novelty_tier": "N1",
        "axiom_verification_mode": lean_res["axiom_verification_mode"],
        "gate_verification_scope": lean_res["gate_verification_scope"],
        "core1_nine_chapters_q2": c1,
        "core2_polygon_acceleration": c2,
        "core3_bamana_walsh": c3,
        "core4_hipparchus_law2b": c4,
        "lean_verification": lean_res,
        "r5_controls": r5,
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
        "status": "PASS" if overall_pass else "STATIC_ONLY_LIVE_LEAN_REQUIRED",
    }
    payload["payload_sha256"] = sha256_hex(canonical_json_bytes(payload))
    return payload


def verify_verdict_file(verdict_path: Path, expected: dict[str, Any]) -> None:
    on_disk = parse_strict_json(read_lf_text(verdict_path))
    require(type(on_disk) is dict, "VERDICT_NOT_DICT", "verdict JSON must be an object")
    require("payload_sha256" in on_disk, "VERDICT_SHA_INVALID", "missing payload_sha256")
    disk_sha = on_disk["payload_sha256"]
    require(type(disk_sha) is str and len(disk_sha) == 64, "VERDICT_SHA_INVALID", "invalid payload_sha256")
    body = {k: v for k, v in on_disk.items() if k != "payload_sha256"}
    require(sha256_hex(canonical_json_bytes(body)) == disk_sha, "VERDICT_SHA_TAMPER", "payload_sha256 mismatch")
    require(strict_json_eq(on_disk, expected), "VERDICT_PARITY_MISMATCH", "recomputed verdict differs from disk")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Zero-float exact verifier for EXP-HIST0RIA-AB-FUSION.")
    parser.add_argument("--study-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--static-lean", action="store_true", help="Static Lean check only (skip live lake build).")
    parser.add_argument("--test", action="store_true", help="Run built-in R5 negative controls and print JSON.")
    parser.add_argument("--out", type=Path, default=None, help="Write canonical STAGE1_VERDICT.json.")
    parser.add_argument("--check", action="store_true", help="Verify STAGE1_VERDICT.json matches fresh recomputation.")
    args = parser.parse_args(argv)

    if args.test:
        sys.stdout.write(canonical_json_bytes(run_r5_controls()).decode("utf-8"))
        return 0

    verdict = build_verdict(args.study_dir, live_lean=not args.static_lean)
    if args.out is not None:
        args.out.write_bytes(canonical_json_bytes(verdict))
    if args.check:
        verdict_path = args.study_dir.joinpath("STAGE1_VERDICT.json")
        verify_verdict_file(verdict_path, verdict)
    sys.stdout.write(canonical_json_bytes(verdict).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
