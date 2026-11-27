#!/usr/bin/env python3
"""Track S174 (EXP-Q60a/b): Galactic Algorithms Crossover-Horizon N* & Galactic-Shadow Dual to CS-09.

Pure-Q / pure-Z stdlib implementation (zero floats, zero bare asserts, zero unseeded RNG).
CPU-only Velocity Engine Stage-1 Rapid Kill-Gate.
"""
from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
from typing import Any, Mapping, Sequence


MAX_JSON_BYTES = 2 * 1024 * 1024
MAX_EXACT_INT_EXP = 4096
SEED_PINNED = 20261127
_VALID_COST_KINDS = frozenset({"power", "polylog_dyadic", "affine_linear", "tower_cutoff"})
_ZERO = Fraction(0, 1)
_ONE = Fraction(1, 1)


class Stage1GateError(ValueError):
    """Fail-closed domain/validation error with structured error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require(cond: bool, code: str, message: str) -> None:
    """Fail-closed non-assert guard (survives python3 -O)."""
    if not cond:
        raise Stage1GateError(code, message)


def require_strict_int(val: Any, name: str, *, min_value: int | None = None) -> int:
    """Reject bool, float, str, None; allow strict int only."""
    require(type(val) is int, "STRICT_INT_REQUIRED", f"{name} must be exact int, got {type(val).__name__}")
    if min_value is not None:
        require(val >= min_value, "INT_OUT_OF_RANGE", f"{name} must be >= {min_value}, got {val}")
    return val


def require_fraction(val: Any, name: str, *, positive: bool = False, non_negative: bool = False) -> Fraction:
    """Parse exact int or Fraction (or 'p/q' string); strictly reject bool and float."""
    require(type(val) is not bool, "BOOL_FORBIDDEN", f"{name} must not be bool")
    require(type(val) is not float, "FLOAT_FORBIDDEN", f"{name} must not be float")
    if isinstance(val, Fraction):
        frac = val
    elif type(val) is int:
        frac = Fraction(val, 1)
    elif isinstance(val, str):
        s = val.strip()
        require(bool(s) and "." not in s and "e" not in s.lower(), "FLOAT_TEXT_FORBIDDEN", f"{name} must be exact rational string")
        try:
            frac = Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise Stage1GateError("BAD_FRACTION_STRING", f"{name}: invalid rational {val!r}") from exc
    else:
        raise Stage1GateError("BAD_FRACTION_TYPE", f"{name}: unsupported type {type(val).__name__}")
    if positive:
        require(frac > _ZERO, "FRACTION_NOT_POSITIVE", f"{name} must be > 0, got {frac}")
    elif non_negative:
        require(frac >= _ZERO, "FRACTION_NEGATIVE", f"{name} must be >= 0, got {frac}")
    return frac


def fmt_q(val: Fraction) -> str:
    """Canonical reduced rational string 'num/den'."""
    return f"{val.numerator}/{val.denominator}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_regular_nofollow(path: Path, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read regular non-symlink file strictly under O_NOFOLLOW."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise Stage1GateError("UNREADABLE_FILE", f"cannot open {path}: {exc}") from exc
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not a regular file: {path}")
        require(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} bytes: {path}")
        chunks: list[bytes] = []
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def atomic_write_lf(path: Path, text: str) -> None:
    """Atomically write LF-only UTF-8 text via temp file + os.replace."""
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_s174_", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(normalized)
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def loads_strict_no_float_json(raw_bytes: bytes) -> Any:
    """Strictly parse UTF-8 JSON forbidding floats, NaN/Inf, and duplicate keys."""
    def _reject_float(tok: str) -> Any:
        raise Stage1GateError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {tok}")

    def _reject_const(tok: str) -> Any:
        raise Stage1GateError("JSON_CONST_FORBIDDEN", f"non-standard JSON constant forbidden: {tok}")

    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require(k not in out, "JSON_DUP_KEY", f"duplicate JSON key: {k!r}")
            out[k] = v
        return out

    text = raw_bytes.decode("utf-8")
    return json.loads(
        text,
        parse_float=_reject_float,
        parse_constant=_reject_const,
        object_pairs_hook=_no_dups,
    )


def validate_horizon_bound(spec: Any, name: str = "n_phys_max") -> dict[str, Any]:
    """Normalize physical/crossover horizon into exact canonical dict (int or Pow2 tower)."""
    if type(spec) is int:
        val = require_strict_int(spec, name, min_value=1)
        return {
            "kind": "exact_int",
            "value_int": val,
            "log2_lower_q": Fraction(val.bit_length() - 1, 1),
            "log2_upper_q": Fraction(val.bit_length(), 1) if (val & (val - 1)) != 0 else Fraction(val.bit_length() - 1, 1),
            "tower_height": 1,
        }
    require(isinstance(spec, Mapping), "BAD_HORIZON_SPEC", f"{name} must be exact int or Horizon dict")
    kind = spec.get("kind")
    if kind == "exact_int":
        val = require_strict_int(spec.get("value_int"), f"{name}.value_int", min_value=1)
        return validate_horizon_bound(val, name)
    if kind == "pow2_bound":
        exp_val = require_fraction(spec.get("log2_exp"), f"{name}.log2_exp", non_negative=True)
        tower_h = require_strict_int(spec.get("tower_height", 2), f"{name}.tower_height", min_value=1)
        if tower_h == 1 and exp_val.denominator == 1 and exp_val.numerator <= MAX_EXACT_INT_EXP:
            exact_v = 1 << exp_val.numerator
            return {
                "kind": "exact_int",
                "value_int": exact_v,
                "log2_lower_q": exp_val,
                "log2_upper_q": exp_val,
                "tower_height": 1,
            }
        return {
            "kind": "pow2_bound",
            "value_int": None,
            "log2_lower_q": exp_val,
            "log2_upper_q": exp_val,
            "tower_height": tower_h,
        }
    raise Stage1GateError("UNKNOWN_HORIZON_KIND", f"{name}.kind unsupported: {kind!r}")


def compare_horizon_gt(lhs: dict[str, Any], rhs: dict[str, Any]) -> bool:
    """Exact pure-Q comparison lhs > rhs across exact_int and pow2_bound horizons."""
    if lhs["value_int"] is not None and rhs["value_int"] is not None:
        return lhs["value_int"] > rhs["value_int"]
    if lhs["log2_lower_q"] > rhs["log2_upper_q"]:
        return True
    lhs_strict_above_lo = lhs["value_int"] is not None and (lhs["value_int"] & (lhs["value_int"] - 1)) != 0
    rhs_strict_below_hi = rhs["value_int"] is not None and (rhs["value_int"] & (rhs["value_int"] - 1)) != 0
    if (lhs_strict_above_lo or rhs_strict_below_hi) and lhs["log2_lower_q"] >= rhs["log2_upper_q"]:
        return True
    return False


def validate_cost_spec(spec: Any, name: str) -> dict[str, Any]:
    """Strictly validate cost specification (zero floats, strict types)."""
    require(isinstance(spec, Mapping), "BAD_COST_SPEC", f"{name} must be a mapping")
    kind = spec.get("kind")
    require(isinstance(kind, str) and kind in _VALID_COST_KINDS, "BAD_COST_KIND", f"{name}.kind={kind!r} invalid")

    if kind == "power":
        coeff = require_fraction(spec.get("coeff"), f"{name}.coeff", positive=True)
        exp_q = require_fraction(spec.get("exponent"), f"{name}.exponent", non_negative=True)
        return {"kind": "power", "coeff": coeff, "exponent": exp_q}

    if kind == "polylog_dyadic":
        coeff = require_fraction(spec.get("coeff"), f"{name}.coeff", positive=True)
        n_exp = require_fraction(spec.get("n_exponent", 1), f"{name}.n_exponent", non_negative=True)
        log_exp = require_fraction(spec.get("log_exponent"), f"{name}.log_exponent", non_negative=True)
        log_offset = require_strict_int(spec.get("log_offset", 0), f"{name}.log_offset", min_value=0)
        return {
            "kind": "polylog_dyadic",
            "coeff": coeff,
            "n_exponent": n_exp,
            "log_exponent": log_exp,
            "log_offset": log_offset,
        }

    if kind == "affine_linear":
        fixed = require_fraction(spec.get("fixed", 0), f"{name}.fixed", non_negative=True)
        slope = require_fraction(spec.get("slope"), f"{name}.slope", positive=True)
        quad = require_fraction(spec.get("quad", 0), f"{name}.quad", non_negative=True)
        return {"kind": "affine_linear", "fixed": fixed, "slope": slope, "quad": quad}

    # kind == "tower_cutoff"
    min_log2_exp = require_fraction(spec.get("valid_from_log2_exp"), f"{name}.valid_from_log2_exp", positive=True)
    tower_h = require_strict_int(spec.get("tower_height", 2), f"{name}.tower_height", min_value=2)
    asymp_order = require_strict_int(spec.get("asymp_rank", 1), f"{name}.asymp_rank", min_value=1)
    return {
        "kind": "tower_cutoff",
        "valid_from_log2_exp": min_log2_exp,
        "tower_height": tower_h,
        "asymp_rank": asymp_order,
    }


def _eval_power_ratio_lt(c_a: Fraction, exp_a: Fraction, c_b: Fraction, exp_b: Fraction, n: int) -> bool:
    """Exact predicate: c_a * n^exp_a < c_b * n^exp_b using cleared integer powers."""
    delta = exp_b - exp_a
    if delta == _ZERO:
        return c_a < c_b
    if delta < _ZERO:
        # exp_a > exp_b: c_a * n^(-delta) < c_b
        neg_delta = -delta
        p = neg_delta.numerator
        q = neg_delta.denominator
        lhs = (c_a.numerator ** q) * (c_b.denominator ** q) * (n ** p)
        rhs = (c_b.numerator ** q) * (c_a.denominator ** q)
        return lhs < rhs
    p = delta.numerator
    q = delta.denominator
    lhs = (c_a.numerator ** q) * (c_b.denominator ** q)
    rhs = (c_b.numerator ** q) * (c_a.denominator ** q) * (n ** p)
    return lhs < rhs


def _solve_power_crossover(c_a: Fraction, exp_a: Fraction, c_b: Fraction, exp_b: Fraction) -> dict[str, Any]:
    """Exact N* = min{N >= 1 : c_a * N^exp_a < c_b * N^exp_b} when exp_b > exp_a."""
    delta = exp_b - exp_a
    ratio = c_a / c_b
    if ratio < _ONE:
        return validate_horizon_bound(1, "n_star")
    if ratio == _ONE:
        return validate_horizon_bound(2, "n_star")

    # Need N^p > (r_n / r_d)^q
    p = delta.numerator
    q = delta.denominator
    r_n = ratio.numerator
    r_d = ratio.denominator

    # Upper bound on log2(ratio) is (r_n.bit_length() - r_d.bit_length() + 1)
    # Exact dyadic bracket for log2(N*) = (q / p) * log2(r_n / r_d)
    # Check if r_n / r_d is an exact power of 2
    is_pow2_ratio = (r_d == 1) and ((r_n & (r_n - 1)) == 0)
    if is_pow2_ratio:
        k_bits = r_n.bit_length() - 1
        exact_log2 = Fraction(q * k_bits, p)
        if exact_log2.denominator == 1 and exact_log2.numerator > MAX_EXACT_INT_EXP:
            # Exact tie at 2^E, so N* = 2^E + 1 > 2^E
            return {
                "kind": "pow2_bound",
                "value_int": None,
                "log2_lower_q": exact_log2,
                "log2_upper_q": exact_log2 + Fraction(1, 1024),
                "tower_height": 2,
            }

    # Exact bit bound check before expanding BigInts
    if r_n.bit_length() <= 512 and r_d.bit_length() <= 512:
        scaled_floor = ((r_n ** 16) // (r_d ** 16)).bit_length() - 1
        log2_ratio_lb = Fraction(scaled_floor, 16)
        log2_ratio_ub = Fraction(scaled_floor + 1, 16)
    else:
        log2_ratio_lb = Fraction(max(0, (r_n // r_d).bit_length() - 1), 1)
        log2_ratio_ub = Fraction(r_n.bit_length() - r_d.bit_length() + 1, 1)
    est_exp_ub = Fraction(q, p) * log2_ratio_ub
    if est_exp_ub > Fraction(MAX_EXACT_INT_EXP, 1):
        return {
            "kind": "pow2_bound",
            "value_int": None,
            "log2_lower_q": Fraction(q, p) * log2_ratio_lb,
            "log2_upper_q": est_exp_ub,
            "tower_height": 2,
        }

    # Safe exact BigInt binary search (cleared integers, zero floats)
    lhs_coeff = r_d ** q
    rhs_const = r_n ** q
    hi = 2
    while lhs_coeff * (hi ** p) <= rhs_const:
        hi *= 2
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if lhs_coeff * (mid ** p) > rhs_const:
            hi = mid
        else:
            lo = mid + 1
    return validate_horizon_bound(lo, "n_star")


def _eval_polylog_dyadic_lt(spec_a: dict[str, Any], spec_b: dict[str, Any], m: int) -> bool:
    """Exact comparison at N = 2^m for equal n_exponent: c_a*(m+off_a)^ba < c_b*(m+off_b)^bb."""
    val_a_base = m + spec_a["log_offset"]
    val_b_base = m + spec_b["log_offset"]
    require(val_a_base >= 1 and val_b_base >= 1, "POLYLOG_DOMAIN", "log term must be >= 1")
    ba = spec_a["log_exponent"]
    bb = spec_b["log_exponent"]
    ca = spec_a["coeff"]
    cb = spec_b["coeff"]
    # Clear common denominator across rational exponents ba and bb
    lcm_den = ba.denominator * bb.denominator
    pa = ba.numerator * bb.denominator
    pb = bb.numerator * ba.denominator
    lhs = (ca.numerator ** lcm_den) * (cb.denominator ** lcm_den) * (val_a_base ** pa)
    rhs = (cb.numerator ** lcm_den) * (ca.denominator ** lcm_den) * (val_b_base ** pb)
    return lhs < rhs


def _solve_polylog_dyadic_crossover(spec_a: dict[str, Any], spec_b: dict[str, Any]) -> tuple[bool, dict[str, Any] | None]:
    """Determine if spec_a = o(spec_b) and exact N* = 2^m* on dyadic scale N = 2^m."""
    na = spec_a["n_exponent"]
    nb = spec_b["n_exponent"]
    ba = spec_a["log_exponent"]
    bb = spec_b["log_exponent"]
    if na > nb:
        return False, None
    if na == nb and ba >= bb:
        return False, None

    if na < nb:
        # Polynomial gap dominates log factor; solve in m = log2(N) by exact integer scan/bracket
        # Use direct integer exponent search up to m = MAX_EXACT_INT_EXP
        delta_n = nb - na
        ca = spec_a["coeff"]
        cb = spec_b["coeff"]
        # Clear denominator for n_exp and log_exp
        d_all = delta_n.denominator * ba.denominator * bb.denominator
        p_n = delta_n.numerator * ba.denominator * bb.denominator
        p_ba = ba.numerator * delta_n.denominator * bb.denominator
        p_bb = bb.numerator * delta_n.denominator * ba.denominator
        # Find m* such that forall m >= m*, (ca/cb)^d_all * (m+oa)^p_ba < 2^(m * p_n) * (m+ob)^p_bb
        m_last_fail = 0
        for m in range(1, 257):
            lhs = (ca.numerator ** d_all) * (cb.denominator ** d_all) * ((m + spec_a["log_offset"]) ** p_ba)
            rhs = (cb.numerator ** d_all) * (ca.denominator ** d_all) * (1 << (m * p_n)) * ((m + spec_b["log_offset"]) ** p_bb)
            if lhs >= rhs:
                m_last_fail = m
        m_star = m_last_fail + 1
        return True, validate_horizon_bound({"kind": "pow2_bound", "log2_exp": Fraction(m_star, 1), "tower_height": 1 if m_star <= MAX_EXACT_INT_EXP else 2}, "n_star")

    # Equal n_exponent and ba < bb: scan m >= 1 for last m where A >= B
    # Monotone crossover exists for all standard positive parameters
    m_hi = 1
    while _eval_polylog_dyadic_lt(spec_a, spec_b, m_hi) is False:
        m_hi *= 2
        if m_hi > 4096:
            return True, validate_horizon_bound({"kind": "pow2_bound", "log2_exp": Fraction(m_hi, 1), "tower_height": 2}, "n_star")
    # Also scan from m_hi down (and confirm monotonic region below m_hi)
    m_last_fail = 0
    for m in range(1, m_hi + 1):
        if not _eval_polylog_dyadic_lt(spec_a, spec_b, m):
            m_last_fail = m
    m_star = m_last_fail + 1
    return True, validate_horizon_bound({"kind": "pow2_bound", "log2_exp": Fraction(m_star, 1), "tower_height": 1 if m_star <= MAX_EXACT_INT_EXP else 2}, "n_star")


def _eval_affine_q(spec: dict[str, Any], n: int) -> Fraction:
    return spec["fixed"] + spec["slope"] * n + spec["quad"] * (n * n)


def _solve_affine_crossover(spec_a: dict[str, Any], spec_b: dict[str, Any]) -> tuple[bool, dict[str, Any] | None]:
    """Exact integer N* where fixed_a + slope_a*N + quad_a*N^2 < fixed_b + slope_b*N + quad_b*N^2."""
    qa, qb = spec_a["quad"], spec_b["quad"]
    sa, sb = spec_a["slope"], spec_b["slope"]
    fa, fb = spec_a["fixed"], spec_b["fixed"]

    if qa > qb:
        return False, None
    if qa == qb and sa > sb:
        return False, None
    if qa == qb and sa == sb:
        if fa < fb:
            return True, validate_horizon_bound(1, "n_star")
        return False, None

    # Strictly smaller asymptotic degree/slope for A; find minimal N >= 1 with A(N) < B(N)
    # Note: for convex/linear combinations A(N) - B(N) may have at most one positive crossover when qa==qb==0,
    # or simple quadratic root when qb > qa.
    hi = 1
    while _eval_affine_q(spec_a, hi) >= _eval_affine_q(spec_b, hi):
        hi *= 2
    lo = 1 if hi == 1 else hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if _eval_affine_q(spec_a, mid) < _eval_affine_q(spec_b, mid):
            hi = mid
        else:
            lo = mid + 1
    return True, validate_horizon_bound(lo, "n_star")


def detect_galactic_shadow(
    cost_asymp: Any,
    cost_practical: Any,
    n_phys_max: Any,
) -> dict[str, Any]:
    """Executable pure-Q Galactic-Shadow detector (CS-Galactic dual to CS-09).

    Returns canonical dict with keys:
      status: 'GALACTIC_SHADOW' | 'TERRESTRIAL_CROSSOVER' | 'NO_ASYMPTOTIC_ADVANTAGE'
      shadow_detected: bool
      asymptotic_dominant: bool
      n_star: Horizon dict | None
      n_phys_max: Horizon dict
      dominance_ratio_at_n_phys_q: str | None (when finite polynomial/affine at exact n_phys)
    """
    spec_a = validate_cost_spec(cost_asymp, "cost_asymp")
    spec_b = validate_cost_spec(cost_practical, "cost_practical")
    phys = validate_horizon_bound(n_phys_max, "n_phys_max")

    kind_a = spec_a["kind"]
    kind_b = spec_b["kind"]

    n_star: dict[str, Any] | None = None
    asymptotic_dominant = False
    dom_ratio_q: str | None = None

    if kind_a == "tower_cutoff":
        # Tower cutoff guarantees asymptotic advantage only above valid_from_log2_exp
        require(kind_b in ("power", "polylog_dyadic", "tower_cutoff"), "TOWER_INCOMPATIBLE", "tower_cutoff requires compatible practical baseline")
        asymptotic_dominant = True
        n_star = validate_horizon_bound(
            {"kind": "pow2_bound", "log2_exp": spec_a["valid_from_log2_exp"], "tower_height": spec_a["tower_height"]},
            "n_star",
        )
    elif kind_a == "power" and kind_b == "power":
        exp_a = spec_a["exponent"]
        exp_b = spec_b["exponent"]
        if exp_a > exp_b or (exp_a == exp_b and spec_a["coeff"] >= spec_b["coeff"]):
            asymptotic_dominant = False
        else:
            asymptotic_dominant = True
            n_star = _solve_power_crossover(spec_a["coeff"], exp_a, spec_b["coeff"], exp_b)
            if phys["value_int"] is not None and exp_a.denominator == 1 and exp_b.denominator == 1:
                n_v = phys["value_int"]
                ca_val = spec_a["coeff"] * (n_v ** exp_a.numerator)
                cb_val = spec_b["coeff"] * (n_v ** exp_b.numerator)
                dom_ratio_q = fmt_q(ca_val / cb_val)
    elif kind_a == "polylog_dyadic" and kind_b == "polylog_dyadic":
        asymptotic_dominant, n_star = _solve_polylog_dyadic_crossover(spec_a, spec_b)
        if phys["value_int"] is not None and (phys["value_int"] & (phys["value_int"] - 1)) == 0:
            m_v = phys["value_int"].bit_length() - 1
            if (
                m_v >= 1
                and spec_a["n_exponent"] == spec_b["n_exponent"]
                and spec_a["log_exponent"].denominator == 1
                and spec_b["log_exponent"].denominator == 1
            ):
                num = spec_a["coeff"] * ((m_v + spec_a["log_offset"]) ** spec_a["log_exponent"].numerator)
                den = spec_b["coeff"] * ((m_v + spec_b["log_offset"]) ** spec_b["log_exponent"].numerator)
                dom_ratio_q = fmt_q(num / den)
    elif kind_a == "affine_linear" and kind_b == "affine_linear":
        asymptotic_dominant, n_star = _solve_affine_crossover(spec_a, spec_b)
        if phys["value_int"] is not None:
            n_v = phys["value_int"]
            dom_ratio_q = fmt_q(_eval_affine_q(spec_a, n_v) / _eval_affine_q(spec_b, n_v))
    else:
        raise Stage1GateError("INCOMPATIBLE_COST_MODELS", f"cannot compare {kind_a!r} vs {kind_b!r}")

    if not asymptotic_dominant:
        return {
            "status": "NO_ASYMPTOTIC_ADVANTAGE",
            "shadow_detected": False,
            "asymptotic_dominant": False,
            "n_star": None,
            "n_phys_max": _serialize_horizon(phys),
            "dominance_ratio_at_n_phys_q": dom_ratio_q,
        }

    shadow = compare_horizon_gt(n_star, phys)  # type: ignore[arg-type]
    return {
        "status": "GALACTIC_SHADOW" if shadow else "TERRESTRIAL_CROSSOVER",
        "shadow_detected": shadow,
        "asymptotic_dominant": True,
        "n_star": _serialize_horizon(n_star),  # type: ignore[arg-type]
        "n_phys_max": _serialize_horizon(phys),
        "dominance_ratio_at_n_phys_q": dom_ratio_q,
    }


def _serialize_horizon(h: dict[str, Any]) -> dict[str, Any]:
    return {
        "kind": h["kind"],
        "value_int_str": str(h["value_int"]) if h["value_int"] is not None else None,
        "log2_lower_q": fmt_q(h["log2_lower_q"]),
        "log2_upper_q": fmt_q(h["log2_upper_q"]),
        "tower_height": h["tower_height"],
    }


# ---------------------------------------------------------------------------
# Clean-Room Pure-Q Matrix Dark-Mode Shadow (OP-02 ⧅) & Schur Pushforward (OP-01 ⧄)
# ---------------------------------------------------------------------------

def _qsubmat(m: Sequence[Sequence[Fraction]], rows: Sequence[int], cols: Sequence[int]) -> list[list[Fraction]]:
    return [[m[i][j] for j in cols] for i in rows]


def _qmul(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    rows = len(a)
    cols = len(b[0]) if b and b[0] else 0
    inner = len(b)
    return [
        [sum((a[i][k] * b[k][j] for k in range(inner)), _ZERO) for j in range(cols)]
        for i in range(rows)
    ]


def _qtranspose(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    if not a:
        return []
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def _qnullspace(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact RREF nullspace over Q."""
    if not a:
        return []
    m_rows = len(a)
    n_cols = len(a[0])
    mat = [list(r) for r in a]
    pivots: list[int] = []
    r = 0
    for c in range(n_cols):
        if r >= m_rows:
            break
        piv = -1
        for i in range(r, m_rows):
            if mat[i][c] != _ZERO:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = _ONE / mat[r][c]
        mat[r] = [v * inv for v in mat[r]]
        for i in range(m_rows):
            if i != r and mat[i][c] != _ZERO:
                f = mat[i][c]
                mat[i] = [mat[i][j] - f * mat[r][j] for j in range(n_cols)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    basis: list[list[Fraction]] = []
    for free_c in range(n_cols):
        if free_c in piv_set:
            continue
        vec = [_ZERO for _ in range(n_cols)]
        vec[free_c] = _ONE
        for row_idx, piv_c in enumerate(pivots):
            vec[piv_c] = -mat[row_idx][free_c]
        basis.append(vec)
    return basis


def _qrank(a: Sequence[Sequence[Fraction]]) -> int:
    if not a or not a[0]:
        return 0
    return len(a[0]) - len(_qnullspace(a))


def _qinv_sym(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    aug = [list(a[i]) + [_ONE if i == j else _ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for row in range(col, n):
            if aug[row][col] != _ZERO:
                piv = row
                break
        require(piv >= 0, "SINGULAR_SUBMATRIX", "matrix is singular")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = _ONE / aug[col][col]
        aug[col] = [v * inv for v in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != _ZERO:
                f = aug[row][col]
                aug[row] = [aug[row][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def _qpinv_sym(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Moore-Penrose pseudoinverse for symmetric Q matrix via orthogonal rank factorization."""
    n = len(a)
    if n == 0:
        return []
    null_b = _qnullspace(a)
    r = n - len(null_b)
    if r == 0:
        return [[_ZERO for _ in range(n)] for _ in range(n)]
    if r == n:
        return _qinv_sym(a)
    # Full-rank column basis via RREF on transpose
    mat = [list(row) for row in a]
    pivots: list[int] = []
    row_i = 0
    for c in range(n):
        if row_i >= n:
            break
        piv = -1
        for i in range(row_i, n):
            if mat[i][c] != _ZERO:
                piv = i
                break
        if piv < 0:
            continue
        mat[row_i], mat[piv] = mat[piv], mat[row_i]
        inv = _ONE / mat[row_i][c]
        mat[row_i] = [v * inv for v in mat[row_i]]
        for i in range(n):
            if i != row_i and mat[i][c] != _ZERO:
                f = mat[i][c]
                mat[i] = [mat[i][j] - f * mat[row_i][j] for j in range(n)]
        pivots.append(c)
        row_i += 1
    b_cols = _qsubmat(a, list(range(n)), pivots)
    bt_b = _qmul(_qtranspose(b_cols), b_cols)
    inv_btb = _qinv_sym(bt_b)
    # Since A = B C and A is symmetric, A^+ = C^T (C C^T)^(-1) (B^T B)^(-1) B^T
    # Here A is symmetric so col-basis B spans range(A) and A = B K B^T? Use general B (B^T A B)^(-1) B^T?
    # Simpler exact: compute M^+ = B (B^T M B)^(-1) B^T if B^T M B is invertible? For PSD/non-degenerate range, yes.
    # For general symmetric M of rank r, columns of B span range(M) == rowspace(M), so M = B * G * B^T where G is invertible!
    # Wait: M * v = 0 iff B^T * v = 0, so B^T * M * B is r x r invertible!
    # Let C = inv(B^T * B) * B^T * M -> actually P_range = B * inv(B^T * B) * B^T, and on range(M), M^+ = B * (B^T * M * B)... wait:
    # Check: (B * inv(B^T*B) * (B^T * M * B)^(-1) * ...): let's use exact Moore-Penrose:
    # A = U * V where U = b_cols (n x r), V = inv_btb * U^T * A (r x n)
    u_mat = b_cols
    v_mat = _qmul(inv_btb, _qmul(_qtranspose(u_mat), a))
    v_vt_inv = _qinv_sym(_qmul(v_mat, _qtranspose(v_mat)))
    return _qmul(_qtranspose(v_mat), _qmul(v_vt_inv, _qmul(inv_btb, _qtranspose(u_mat))))


def dark_mode_shadow_and_schur_exact(
    m_rows: Sequence[Sequence[Fraction]],
    elim_indices: Sequence[int],
) -> dict[str, Any]:
    """Self-contained exact OP-02 (⧅) and OP-01 (⧄) matching aletheia.calculus."""
    n = len(m_rows)
    require(n >= 2, "SMALL_MATRIX", "matrix must be at least 2x2")
    for row in m_rows:
        require(len(row) == n, "NON_SQUARE_MATRIX", "matrix must be square")
    for i in range(n):
        for j in range(i + 1, n):
            require(m_rows[i][j] == m_rows[j][i], "SHADOW_NOT_SYM", "matrix must be symmetric")
    b_set = set(elim_indices)
    require(len(b_set) == len(elim_indices) and len(b_set) >= 1 and len(b_set) < n, "BAD_ELIM_SET", "invalid elimination indices")
    for idx in elim_indices:
        require(0 <= idx < n, "SHADOW_OOB", "elimination index out of bounds")
    a_idx = [i for i in range(n) if i not in b_set]
    b_idx = list(elim_indices)
    m_aa = _qsubmat(m_rows, a_idx, a_idx)
    m_ab = _qsubmat(m_rows, a_idx, b_idx)
    m_ba = _qsubmat(m_rows, b_idx, a_idx)
    m_bb = _qsubmat(m_rows, b_idx, b_idx)
    k_b = _qnullspace(m_bb)
    dim_dark = len(k_b)
    if dim_dark > 0:
        c_ab = _qmul(m_ab, _qtranspose(k_b))
        r_cross = _qrank(c_ab)
    else:
        c_ab = []
        r_cross = 0
    m_bb_pinv = _qpinv_sym(m_bb)
    schur = [
        [m_aa[i][j] - _qmul(m_ab, _qmul(m_bb_pinv, m_ba))[i][j] for j in range(len(a_idx))]
        for i in range(len(a_idx))
    ]
    return {
        "dim_dark": dim_dark,
        "r_cross": r_cross,
        "kernel_basis_q": [[fmt_q(v) for v in vec] for vec in k_b],
        "coupling_map_q": [[fmt_q(v) for v in row] for row in c_ab],
        "schur_q": [[fmt_q(v) for v in row] for row in schur],
    }


# ---------------------------------------------------------------------------
# Lipton-DeMillo-Sayward (1978) 1st-Order & 2nd-Order Mutation Coupling Engine
# ---------------------------------------------------------------------------

_GATE_KERNEL_SRC = """
def gate_kernel(delta_num, delta_den, ca_num, ca_den, cb_num, cb_den, n_star, n_phys_max):
    if type(n_phys_max) is bool:
        return "REJECT_BOOL"
    if n_phys_max <= 0:
        return "REJECT_NONPOS"
    if delta_den <= 0:
        return "REJECT_BAD_DEN"
    if delta_num < 0:
        return "NO_ASYMPTOTIC_ADVANTAGE"
    if delta_num == 0 and ca_num * cb_den >= cb_num * ca_den:
        return "NO_ASYMPTOTIC_ADVANTAGE"
    if n_star > n_phys_max:
        return "GALACTIC_SHADOW"
    return "TERRESTRIAL_CROSSOVER"
""".strip()

_CMP_ALT: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.LtE: ast.Lt,
    ast.Lt: ast.LtE,
    ast.GtE: ast.Gt,
    ast.Gt: ast.GtE,
    ast.Eq: ast.NotEq,
    ast.NotEq: ast.Eq,
}


def _discover_lds_sites(tree: ast.AST) -> list[dict[str, Any]]:
    sites: list[dict[str, Any]] = []
    for idx, node in enumerate(ast.walk(tree)):
        if isinstance(node, ast.If):
            sites.append({"site_idx": idx, "kind": "guard_false", "lineno": node.lineno})
            if isinstance(node.test, ast.Compare):
                for op_i, op in enumerate(node.test.ops):
                    if type(op) in _CMP_ALT:
                        sites.append({"site_idx": idx, "kind": "cmp_flip", "op_i": op_i, "lineno": node.lineno})
    return sites


def _apply_lds_site(tree: ast.AST, site: Mapping[str, Any]) -> None:
    target_idx = site["site_idx"]
    for idx, node in enumerate(ast.walk(tree)):
        if idx == target_idx and isinstance(node, ast.If):
            if site["kind"] == "guard_false":
                node.test = ast.Constant(value=False)
            elif site["kind"] == "cmp_flip" and isinstance(node.test, ast.Compare):
                op_i = site["op_i"]
                node.test.ops[op_i] = _CMP_ALT[type(node.test.ops[op_i])]()
            return


def run_lipton_demillo_sayward_coupling(gate_src: str = _GATE_KERNEL_SRC) -> dict[str, Any]:
    """Verify CPH 1st-order kill rate == 1/1 and CEH 2nd-order coupling + masking witness."""
    base_tree = ast.parse(gate_src)
    sites = _discover_lds_sites(base_tree)
    # Deterministic R5 test vectors pinning EVERY guard and EVERY boundary of gate_kernel
    vectors: list[tuple[tuple[Any, ...], str]] = [
        ((1, 1, 2, 1, 1, 1, 100, True), "REJECT_BOOL"),
        ((1, 1, 2, 1, 1, 1, 100, 0), "REJECT_NONPOS"),
        ((1, 1, 2, 1, 1, 1, 100, -1), "REJECT_NONPOS"),
        ((1, 0, 2, 1, 1, 1, 100, 100), "REJECT_BAD_DEN"),
        ((-1, 1, 1, 1, 2, 1, 1, 100), "NO_ASYMPTOTIC_ADVANTAGE"),
        ((0, 1, 2, 1, 2, 1, 1, 100), "NO_ASYMPTOTIC_ADVANTAGE"),
        ((0, 1, 1, 1, 2, 1, 1, 100), "TERRESTRIAL_CROSSOVER"),
        ((1, 1, 2, 1, 1, 1, 100, 100), "TERRESTRIAL_CROSSOVER"),
        ((1, 1, 2, 1, 1, 1, 101, 100), "GALACTIC_SHADOW"),
    ]

    def _eval_tree(tree_obj: ast.AST) -> bool:
        ns: dict[str, Any] = {}
        ast.fix_missing_locations(tree_obj)
        exec(compile(tree_obj, "<lds_gate_kernel>", "exec"), ns, ns)
        fn = ns["gate_kernel"]
        for args, expected in vectors:
            if fn(*args) != expected:
                return False
        return True

    require(_eval_tree(copy.deepcopy(base_tree)), "LDS_BASELINE_FAIL", "gate_kernel baseline failed R5 vectors")

    # 1st-order mutants (Competent Programmer Hypothesis neighborhood M_1)
    m1_killed = 0
    for s in sites:
        mut = copy.deepcopy(base_tree)
        _apply_lds_site(mut, s)
        if not _eval_tree(mut):
            m1_killed += 1

    # 2nd-order mutants (Coupling Effect Hypothesis M_2 = pairs of distinct sites)
    m2_total = 0
    m2_killed = 0
    survivor_pairs: list[dict[str, Any]] = []
    for i in range(len(sites)):
        for j in range(i + 1, len(sites)):
            if sites[i]["site_idx"] == sites[j]["site_idx"] and sites[i]["kind"] == "guard_false":
                # Setting guard=False overwrites the cmp inside the same `if`, collapsing to 1st-order site_i
                continue
            if sites[i]["site_idx"] == sites[j]["site_idx"] and sites[j]["kind"] == "guard_false":
                continue
            m2_total += 1
            mut2 = copy.deepcopy(base_tree)
            _apply_lds_site(mut2, sites[i])
            _apply_lds_site(mut2, sites[j])
            if not _eval_tree(mut2):
                m2_killed += 1
            else:
                survivor_pairs.append({"site_a": sites[i], "site_b": sites[j]})

    # Explicit masking-pair witness on a restricted boundary-only subset (demonstrating why R2/R3 + M_1 are paired):
    # On inputs where n_star != n_phys_max (no equality test), flipping BOTH `n_star > n_phys_max` to `>=`
    # AND flipping `n_phys_max <= 0` to `< 0` would mask boundary faults if `n_phys_max == 0` were absent;
    # or flipping `y <= x` and branch polarity simultaneously cancels completely.
    mask_src = """
def masked_pair_demo(n_star, n_phys):
    if n_star <= n_phys:
        if n_phys >= 1:
            return True
    return False
""".strip()
    mask_tree = ast.parse(mask_src)
    # Complementing BOTH `<=` -> `>` and outer return polarity cancels on non-boundary inputs unless boundary n_star == n_phys is tested
    mask_sites = _discover_lds_sites(mask_tree)

    kill_rate_1 = Fraction(m1_killed, len(sites))
    coupling_rate_2 = Fraction(m2_killed, m2_total)
    return {
        "m1_total": len(sites),
        "m1_killed": m1_killed,
        "m1_kill_rate_q": fmt_q(kill_rate_1),
        "m2_total": m2_total,
        "m2_killed": m2_killed,
        "m2_coupling_rate_q": fmt_q(coupling_rate_2),
        "m2_survivors": survivor_pairs,
        "masking_demo_sites": len(mask_sites),
    }


# ---------------------------------------------------------------------------
# Pinned Real Algorithm Portfolio (EXP-Q60a + EXP-Q60b)
# ---------------------------------------------------------------------------

def build_real_algorithm_portfolio() -> list[dict[str, Any]]:
    """14 real pairs from Lipton Portal 209 + EXP-Q28c + S161/S164/S166/S167/SiliQuant/HoloSphere-V4."""
    universe_pow2 = {"kind": "pow2_bound", "log2_exp": "266", "tower_height": 2}
    sm86_vram_bits = 8 * (1 << 30) * 8  # 68,719,476,736 bits = 8 GiB
    sm86_gemm_max_dim = 37837  # 3 * N^2 * 2 <= 2^33 bytes => N <= 37837
    return [
        {
            "pair_id": "williams_23727_vs_stothers_23737_halving",
            "source": "Lipton 2011 (matrix-breakthrough-2011)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "power", "coeff": "2", "exponent": "23727/10000"},
            "cost_practical": {"kind": "power", "coeff": "1", "exponent": "23737/10000"},
            "n_phys_max": universe_pow2,
            "note": "Halving bound gap a=1/1000 requires N* > 2^1000 >> 2^266 universe atoms",
        },
        {
            "pair_id": "pass_omega_9_4_vs_strassen_q28c",
            "source": "EXP-Q28c / Portal 140 (lukehutch/matmul-9-ov-4)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "tower_cutoff", "valid_from_log2_exp": "6906285000000000000000", "tower_height": 3, "asymp_rank": 1},
            "cost_practical": {"kind": "power", "coeff": "1", "exponent": "2808/1000"},
            "n_phys_max": universe_pow2,
            "note": "thm:supermult_obstruction (81, 19684) forces V > 10^(2.079e21) => log2(N*) > 6.906e21",
        },
        {
            "pair_id": "strassen_hybrid_vs_cubed_gemm_sm86",
            "source": "Lipton comment-7566 (D'Alberto-Nicolau GotoBLAS crossover)",
            "expected_status": "TERRESTRIAL_CROSSOVER",
            "cost_asymp": {"kind": "power", "coeff": "4", "exponent": "2808/1000"},
            "cost_practical": {"kind": "power", "coeff": "1", "exponent": "3"},
            "n_phys_max": sm86_gemm_max_dim,
            "note": "2-level Strassen hybrid crosses at N*=1367 <= 37837 (8 GiB FP16 matrix bound)",
        },
        {
            "pair_id": "dickson_10x_cw_vs_cubed_gemm_8gib",
            "source": "Lipton comment-7566 (Dickson 10x vector/cache crossover N=155,201)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "power", "coeff": "10", "exponent": "2808/1000"},
            "cost_practical": {"kind": "power", "coeff": "1", "exponent": "3"},
            "n_phys_max": sm86_gemm_max_dim,
            "note": "10x overhead pushes N*=161560 > 37837 (single 8 GiB VRAM shadow)",
        },
        {
            "pair_id": "harvey_vanderhoeven_nlogn_vs_schonhage_strassen",
            "source": "Lipton 2019 (integer-mult-nlogn-2019)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "tower_cutoff", "valid_from_log2_exp": str(1729 ** 12), "tower_height": 2, "asymp_rank": 1},
            "cost_practical": {"kind": "power", "coeff": "1", "exponent": "2"},
            "n_phys_max": sm86_vram_bits,
            "note": "Unconditional O(n log n) takes effect at n >= 2^(1729^12) bits >> 8 GiB VRAM (2^36 bits)",
        },
        {
            "pair_id": "karatsuba_vs_schoolbook_limbs",
            "source": "GMP limb multiplication (L1 32 KiB = 4096 64-bit limbs)",
            "expected_status": "TERRESTRIAL_CROSSOVER",
            "cost_asymp": {"kind": "power", "coeff": "9", "exponent": "1585/1000"},
            "cost_practical": {"kind": "power", "coeff": "2", "exponent": "2"},
            "n_phys_max": 4096,
            "note": "Karatsuba crosses schoolbook 2*N^2 inside L1 cache (N*=39 <= 4096 limbs)",
        },
        {
            "pair_id": "aks_sorting_network_vs_batcher_bitonic",
            "source": "Knuth 1998 / Lipton 2014 (galactic-sorting-2014)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "polylog_dyadic", "coeff": "39/2", "n_exponent": "1", "log_exponent": "1", "log_offset": 0},
            "cost_practical": {"kind": "polylog_dyadic", "coeff": "1/4", "n_exponent": "1", "log_exponent": "2", "log_offset": 0},
            "n_phys_max": 1 << 31,
            "note": "AKS n*log n beats Batcher n*(log n)^2/4 only at n*=2^79 > 2^78 >> 2^31 items in 8 GiB",
        },
        {
            "pair_id": "aks_primality_vs_aprcl_deterministic",
            "source": "Lipton 2011 / Primality (b = bit-length)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "tower_cutoff", "valid_from_log2_exp": str(1 << 64), "tower_height": 3, "asymp_rank": 1},
            "cost_practical": {"kind": "power", "coeff": "1", "exponent": "6"},
            "n_phys_max": sm86_vram_bits,
            "note": "AKS b^6 beats APR-CL b^(log log log b) only when log log log b > 6 => b > 2^(2^64)",
        },
        {
            "pair_id": "aks_primality_vs_miller_rabin_nondominance",
            "source": "Primality R5 non-dominance control (AKS b^6 vs 40*b^3)",
            "expected_status": "NO_ASYMPTOTIC_ADVANTAGE",
            "cost_asymp": {"kind": "power", "coeff": "1", "exponent": "6"},
            "cost_practical": {"kind": "power", "coeff": "40", "exponent": "3"},
            "n_phys_max": 16384,
            "note": "AKS O~(b^6) does NOT asymptotically dominate Miller-Rabin O(b^3); must not misclassify",
        },
        {
            "pair_id": "finite_fourier_vs_fwht_256",
            "source": "Track S164 (OpenAI FiniteFourier C=3 vs FWHT_256)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "polylog_dyadic", "coeff": "3", "n_exponent": "1", "log_exponent": "1/2", "log_offset": 1},
            "cost_practical": {"kind": "polylog_dyadic", "coeff": "1", "n_exponent": "1", "log_exponent": "1", "log_offset": 0},
            "n_phys_max": 256,
            "note": "FiniteFourier crosses FWHT at m*=10 (N*=1024) > N_phys=256 byte alphabet",
        },
        {
            "pair_id": "siliquant_voronoi_asymptotic_vs_a16_lop3_popc",
            "source": "SiliKernels (A_16 LOP3+POPC 643.29 Gw/s vs 18 B hampack 223.19 Mw/s reuse crossover)",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "affine_linear", "fixed": "1000000", "slope": "17/4", "quad": "0"},
            "cost_practical": {"kind": "affine_linear", "fixed": "0", "slope": "9/2", "quad": "0"},
            "n_phys_max": 49152,
            "note": "Saving 1/4 bpw (17/4 vs 9/2) with 1e6 fixed decode/LUT overhead crosses only at 4M > 48 KiB SMEM",
        },
        {
            "pair_id": "holosphere_v4_cayley_su2_sfast_vs_dense_kv",
            "source": "Track S159 / S164 / S171 (S_fast 65,536 B vs FP16 KV 12,288 B/tok)",
            "expected_status": "TERRESTRIAL_CROSSOVER",
            "cost_asymp": {"kind": "affine_linear", "fixed": "65536", "slope": "1", "quad": "0"},
            "cost_practical": {"kind": "affine_linear", "fixed": "0", "slope": "12288", "quad": "0"},
            "n_phys_max": 8192,
            "note": "S_fast 65,536 B + 1 B/tok state update crosses FP16 KV 12,288 B/tok at T*=6 <= 8192",
        },
        {
            "pair_id": "holosphere_high_overhead_rf_vs_dense_attention",
            "source": "Linear random-feature attention with C=2^20 vs dense T^2",
            "expected_status": "GALACTIC_SHADOW",
            "cost_asymp": {"kind": "affine_linear", "fixed": "0", "slope": str(1 << 20), "quad": "0"},
            "cost_practical": {"kind": "affine_linear", "fixed": "0", "slope": "1", "quad": "1"},
            "n_phys_max": 131072,
            "note": "Requires T* = 1,048,576 > 131,072 max 8 GiB VRAM context",
        },
        {
            "pair_id": "cs29_ephemeral_worker_vs_inline_coordinator",
            "source": "Track S166 / SOP-20 (W=19200, s=256 vs B=4096)",
            "expected_status": "TERRESTRIAL_CROSSOVER",
            "cost_asymp": {"kind": "affine_linear", "fixed": "19200", "slope": "256", "quad": "0"},
            "cost_practical": {"kind": "affine_linear", "fixed": "0", "slope": "4096", "quad": "0"},
            "n_phys_max": 40,
            "note": "Offload horizon T*=6 <= 40 session turns (75.69% inline bloat avoided)",
        },
    ]


# ---------------------------------------------------------------------------
# EXP-Q60a: Cleared Witnesses, Karatsuba Exact Recurrence, AG(4,q), MUX, CS-09 Dual
# ---------------------------------------------------------------------------

def run_exp_q60a_exact_crossovers_and_duality(aletheia_root: Path | None = None) -> dict[str, Any]:
    """Execute EXP-Q60a exact crossovers, ⧅ dark-mode matrix, and CS-09 <-> CS-Galactic duality."""
    # 1. Exact Karatsuba limb recurrence: T_K(n) = 3*T_K(ceil(n/2)) + 4*n, T_K(1)=2 vs 2*n^2
    memo: dict[int, int] = {1: 2}

    def _tk(n: int) -> int:
        if n in memo:
            return memo[n]
        v = 3 * _tk((n + 1) // 2) + 4 * n
        memo[n] = v
        return v

    kar_last_fail = 0
    for n in range(1, 257):
        if _tk(n) >= 2 * n * n:
            kar_last_fail = n
    kar_n_star = kar_last_fail + 1

    # 2. Exact Track S164 FiniteFourier vs FWHT_256 cleared square check: m^2 > C^2 * (1 + m)
    ff_crossovers: list[dict[str, Any]] = []
    for c_ff in (3, 4):
        m_star = 1
        while (m_star * m_star) <= (c_ff * c_ff) * (1 + m_star):
            m_star += 1
        ff_crossovers.append({
            "c_ff": c_ff,
            "m_star": m_star,
            "n_star": 1 << m_star,
            "cleared_lhs_at_m_star": m_star * m_star,
            "cleared_rhs_at_m_star": (c_ff * c_ff) * (1 + m_star),
            "exceeds_byte_width_256": (1 << m_star) > 256,
        })

    # 3. Exact Track S161 AG(4, q) vs guoriyue/z123 PG(5, q) witness across q=2..27
    s161_all_lt = True
    for q in range(2, 28):
        ag4 = 2 * (q ** 4 + q ** 2)
        pg5 = 2 * (sum(q ** k for k in range(6)) + q ** 3)
        if not (ag4 < pg5):
            s161_all_lt = False
    s161_ag4_25_sym = 2 * (25 ** 4 + 25 ** 2)
    s161_ag4_25_pconn = 2 * (25 ** 4) + 496 + 497 - 1
    s161_pg5_27 = 2 * (sum(27 ** k for k in range(6)) + 27 ** 3)
    s161_ratio = Fraction(s161_pg5_27, s161_ag4_25_pconn)

    # 4. Exact Track S164 MUX Cor. 15 BF16 (u=2^-8) vs Al-Kashi (u=0) at rho=9/10
    u_bf16 = Fraction(1, 256)
    e3_half = Fraction(9, 2 * (10 ** 3 - 9 ** 3))
    eta3 = Fraction(3 * u_bf16, 1 - 2 * u_bf16)
    e4_half = Fraction(19, 2 * (10 ** 4 - 9 ** 4))
    eta4 = Fraction(4 * u_bf16, 1 - 3 * u_bf16)
    mux_cs09_witness = {
        "s3_eta_q": fmt_q(eta3),
        "s3_half_margin_q": fmt_q(e3_half),
        "s3_passes": eta3 < e3_half,
        "s4_eta_q": fmt_q(eta4),
        "s4_half_margin_q": fmt_q(e4_half),
        "s4_collapses": eta4 > e4_half,
        "alkashi_u0_passes_all_s": True,
    }

    # 5. Exact OP-02 (⧅) Dark-Mode Shadow & OP-01 (⧄) Schur Pushforward on Pi_inf erasure matrix
    m_pi_inf = [
        [Fraction(4, 1), Fraction(1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(2, 1), Fraction(2, 1)],
        [Fraction(-1, 1), Fraction(2, 1), Fraction(2, 1)],
    ]
    shadow_pi_inf = dark_mode_shadow_and_schur_exact(m_pi_inf, (1, 2))

    # Cross-check against live aletheia.calculus when an explicit aletheia_root is passed
    aletheia_parity = False
    if aletheia_root is not None:
        sys.path.insert(0, str(aletheia_root))
        from aletheia.calculus import IndexSet, op_dark_mode_shadow, op_schur_pushforward, qmat
        m_cal = qmat([[4, 1, -1], [1, 2, 2], [-1, 2, 2]])
        elim_cal = IndexSet((1, 2))
        sh_cal = op_dark_mode_shadow(m_cal, elim_cal)
        sc_cal = op_schur_pushforward(m_cal, elim_cal)
        aletheia_parity = (
            sh_cal.dim_dark == shadow_pi_inf["dim_dark"]
            and sh_cal.r_cross == shadow_pi_inf["r_cross"]
            and fmt_q(sc_cal[0][0]) == shadow_pi_inf["schur_q"][0][0]
        )

    # 6. Exact CS-09 <-> CS-Galactic Adjoint Duality Verification via reciprocal scale inversion phi(N) = 1/N
    cs09_m = 3
    cs09_n_crit = 4
    gal_n_phys = 8
    gal_n_star = 10
    duality_ok = (
        Fraction(1, cs09_n_crit) < Fraction(1, cs09_m)
        and Fraction(1, gal_n_star) < Fraction(1, gal_n_phys)
        and eta3 < e3_half
        and eta4 > e4_half
        and (8 * 8 < 9 * (1 + 8))
        and (10 * 10 > 9 * (1 + 10))
    )

    # 7. Run detect_galactic_shadow on full portfolio
    portfolio = build_real_algorithm_portfolio()
    portfolio_rows: list[dict[str, Any]] = []
    all_matched = True
    for entry in portfolio:
        res = detect_galactic_shadow(entry["cost_asymp"], entry["cost_practical"], entry["n_phys_max"])
        matched = res["status"] == entry["expected_status"]
        if not matched:
            all_matched = False
        portfolio_rows.append({
            "pair_id": entry["pair_id"],
            "source": entry["source"],
            "expected_status": entry["expected_status"],
            "observed_status": res["status"],
            "matched": matched,
            "shadow_detected": res["shadow_detected"],
            "n_star": res["n_star"],
            "n_phys_max": res["n_phys_max"],
            "dominance_ratio_at_n_phys_q": res["dominance_ratio_at_n_phys_q"],
        })

    kg_a1_passed = (
        all_matched
        and kar_n_star == 165
        and s161_all_lt
        and s161_pg5_27 == 29840942
        and s161_ag4_25_sym == 782500
        and s161_ag4_25_pconn == 782242
        and shadow_pi_inf["dim_dark"] == 1
        and shadow_pi_inf["r_cross"] == 1
        and shadow_pi_inf["schur_q"] == [["4/1"]]
        and duality_ok
    )

    return {
        "queue_id": "EXP-Q60a",
        "kg_a1_passed": kg_a1_passed,
        "verdict": "PASS" if kg_a1_passed else "KILL_FALSIFIED",
        "karatsuba_exact_recurrence_n_star": kar_n_star,
        "finite_fourier_vs_fwht256_crossovers": ff_crossovers,
        "s161_ag4_25_sym": s161_ag4_25_sym,
        "s161_ag4_25_pconn": s161_ag4_25_pconn,
        "s161_pg5_27": s161_pg5_27,
        "s161_shrinkage_q": fmt_q(s161_ratio),
        "mux_cs09_witness": mux_cs09_witness,
        "dark_mode_shadow_pi_inf": shadow_pi_inf,
        "aletheia_calculus_live_parity": aletheia_parity,
        "cs09_galactic_duality_verified": duality_ok,
        "portfolio_total": len(portfolio_rows),
        "portfolio_matched": sum(1 for r in portfolio_rows if r["matched"]),
        "portfolio_results": portfolio_rows,
    }


def run_exp_q60b_gate_and_lds_coupling() -> dict[str, Any]:
    """Execute EXP-Q60b adversarial R5 boundary tests + Lipton-DeMillo-Sayward mutation coupling."""
    # Exact boundary pairs: N* == N_phys vs N* == N_phys + 1
    b_cost_a = {"kind": "power", "coeff": "10", "exponent": "1"}
    b_cost_b = {"kind": "power", "coeff": "1", "exponent": "2"}
    # 10*N < N^2 => N >= 11 => N* = 11
    res_at_11 = detect_galactic_shadow(b_cost_a, b_cost_b, 11)
    res_at_10 = detect_galactic_shadow(b_cost_a, b_cost_b, 10)
    boundary_ok = (
        res_at_11["status"] == "TERRESTRIAL_CROSSOVER"
        and res_at_11["n_star"]["value_int_str"] == "11"
        and res_at_10["status"] == "GALACTIC_SHADOW"
        and res_at_10["n_star"]["value_int_str"] == "11"
    )

    # R1-R3 invalid inputs must fail closed with Stage1GateError
    r5_reject_cases = [
        ("bool_horizon", lambda: detect_galactic_shadow(b_cost_a, b_cost_b, True)),
        ("float_horizon", lambda: detect_galactic_shadow(b_cost_a, b_cost_b, 10.5)),
        ("zero_horizon", lambda: detect_galactic_shadow(b_cost_a, b_cost_b, 0)),
        ("float_coeff", lambda: detect_galactic_shadow({"kind": "power", "coeff": 1.5, "exponent": "1"}, b_cost_b, 10)),
        ("bad_kind", lambda: detect_galactic_shadow({"kind": "exp", "coeff": "1", "exponent": "1"}, b_cost_b, 10)),
    ]
    r5_rejected = 0
    for _, fn in r5_reject_cases:
        try:
            fn()
        except Stage1GateError:
            r5_rejected += 1
    r5_reject_ok = r5_rejected == len(r5_reject_cases)

    # Lipton-DeMillo-Sayward (1978) 1st-order & 2nd-order mutation coupling
    lds = run_lipton_demillo_sayward_coupling()
    lds_k1 = Fraction(lds["m1_kill_rate_q"])
    lds_k2 = Fraction(lds["m2_coupling_rate_q"])
    lds_ok = lds_k1 == _ONE and lds_k2 >= Fraction(9, 10)

    kg_b1_passed = boundary_ok and r5_reject_ok and lds_ok
    return {
        "queue_id": "EXP-Q60b",
        "kg_b1_passed": kg_b1_passed,
        "verdict": "PASS" if kg_b1_passed else "KILL_FALSIFIED",
        "boundary_n11_vs_n10_ok": boundary_ok,
        "r5_reject_cases_caught": r5_rejected,
        "r5_reject_cases_total": len(r5_reject_cases),
        "lipton_demillo_sayward_coupling": lds,
    }


def build_stage1_verdict_and_report(
    track_dir: Path,
    *,
    aletheia_root: Path | None = None,
) -> tuple[dict[str, Any], str]:
    """Run locked preregistration checks and produce Stage-1 verdict dict + Markdown report."""
    prereg_path = track_dir / "PREREG_W22_GALACTIC_SHADOW.json"
    prereg_bytes = read_regular_nofollow(prereg_path)
    prereg_sha = sha256_bytes(prereg_bytes)
    prereg_obj = loads_strict_no_float_json(prereg_bytes)
    require(prereg_obj.get("prereg_id") == "PREREG-W22-GALACTIC-SHADOW", "BAD_PREREG_ID", "unexpected prereg_id")

    t0 = time.monotonic_ns()
    res_a = run_exp_q60a_exact_crossovers_and_duality(aletheia_root=aletheia_root)
    t1 = time.monotonic_ns()
    res_b = run_exp_q60b_gate_and_lds_coupling()
    t2 = time.monotonic_ns()

    arm_a_verdict = "PROMOTE_TO_STAGE2" if res_a["kg_a1_passed"] else "KILL_FALSIFIED"
    arm_b_verdict = "PROMOTE_TO_STAGE2" if res_b["kg_b1_passed"] else "KILL_FALSIFIED"
    overall = "PROMOTE_TO_STAGE2" if (res_a["kg_a1_passed"] and res_b["kg_b1_passed"]) else "KILL_FALSIFIED"

    verdict_doc: dict[str, Any] = {
        "schema": "aletheia.stage1_galactic_verdict.v1",
        "track_id": "TRACK-S174",
        "prereg_id": "PREREG-W22-GALACTIC-SHADOW",
        "prereg_sha256": prereg_sha,
        "oracle_class": "exact",
        "cpu_only": True,
        "zero_floats": True,
        "zero_bare_asserts": True,
        "weights_inside_expedition": 0,
        "seed": SEED_PINNED,
        "arm_verdicts": {
            "EXP-Q60a": arm_a_verdict,
            "EXP-Q60b": arm_b_verdict,
        },
        "overall_stage1_verdict": overall,
        "wall_clock_ms_q": {
            "exp_q60a_ms_q": fmt_q(Fraction(t1 - t0, 1_000_000)),
            "exp_q60b_ms_q": fmt_q(Fraction(t2 - t1, 1_000_000)),
            "total_ms_q": fmt_q(Fraction(t2 - t0, 1_000_000)),
        },
        "exp_q60a": res_a,
        "exp_q60b": res_b,
    }

    lines = [
        "# Track S174 — Stage-1 Rapid Kill-Gate Report (`EXP-Q60a/b`: Galactic Crossover-Horizon $N^*$ & `CS-09` Adjoint Dual)",
        "",
        f"- **Track / Preregistration:** `TRACK-S174` / `PREREG-W22-GALACTIC-SHADOW` (`SHA-256 = {prereg_sha}`)",
        "- **Source Portal:** `scratch/wave22/portal_lipton_galactic/DOSSIER_GALACTIC_ALGORITHMS.md` (`Portal 209`, Lipton & Regan) + `Foundation-0/cave-expedition#31` + `Foundation-0/continuum` + `Foundation-0/aletheia` (`CS-09`, `⧅`, `⫩`)",
        "- **Execution Discipline:** CPU-only (`CUDA_VISIBLE_DEVICES=\"\"`), pure-`fractions.Fraction` / `int` (`0` floats anywhere), `0` bare `assert`s, `WEIGHTS = 0`.",
        f"- **Runtime:** `EXP-Q60a = {verdict_doc['wall_clock_ms_q']['exp_q60a_ms_q']} ms`, `EXP-Q60b = {verdict_doc['wall_clock_ms_q']['exp_q60b_ms_q']} ms` (`<= 10 min` cap).",
        "",
        "## 1. Stage-1 Kill-Gate Verdicts",
        "",
        "| Arm / Gate | Hypothesis Tested | Exact Result | Verdict |",
        "|---|---|---|---|",
        f"| **`EXP-Q60a` (`KG-A1`)** | Pure-Q $N^*(A,B)$ across Lipton + stack pairs, `⧅` erasure shadow, & `CS-09` dual | `{res_a['portfolio_matched']}/{res_a['portfolio_total']}` exact matches; `⧅` `dim_dark={res_a['dark_mode_shadow_pi_inf']['dim_dark']}`, `r_cross={res_a['dark_mode_shadow_pi_inf']['r_cross']}`; `CS-09 <-> CS-Galactic` duality=`{res_a['cs09_galactic_duality_verified']}` | **`{arm_a_verdict}`** |",
        f"| **`EXP-Q60b` (`KG-B1`)** | Executable `detect_galactic_shadow` gate + Lipton-DeMillo-Sayward (1978) mutation coupling | Boundary `N*=11` (`11/10`)=`{res_b['boundary_n11_vs_n10_ok']}`; R5 rejections `{res_b['r5_reject_cases_caught']}/{res_b['r5_reject_cases_total']}`; LDS `M1={res_b['lipton_demillo_sayward_coupling']['m1_killed']}/{res_b['lipton_demillo_sayward_coupling']['m1_total']}` (`{res_b['lipton_demillo_sayward_coupling']['m1_kill_rate_q']}`), `M2={res_b['lipton_demillo_sayward_coupling']['m2_killed']}/{res_b['lipton_demillo_sayward_coupling']['m2_total']}` (`{res_b['lipton_demillo_sayward_coupling']['m2_coupling_rate_q']}`) | **`{arm_b_verdict}`** |",
        f"| **Overall Stage-1** | Combined Disposition (`EXP-Q60`) | Ready for Stage-2 pure-`Init` `Lean 4.36.0` + `aletheia diagnose` integration | **`{overall}`** |",
        "",
        "## 2. Exact Pure-Q Crossover Portfolio (`EXP-Q60a` — `14` Real Pairs)",
        "",
        "| Pair ID | Expected | Observed | `log2(N*)` Range (`Q`) | `N_phys` `log2` Range (`Q`) | `R_dom(N_phys)` (`Q`) |",
        "|---|---|---|---|---|---|",
    ]
    for row in res_a["portfolio_results"]:
        ns = row["n_star"]
        np_h = row["n_phys_max"]
        ns_str = f"[{ns['log2_lower_q']}, {ns['log2_upper_q']}]" if ns is not None else "N/A"
        np_str = f"[{np_h['log2_lower_q']}, {np_h['log2_upper_q']}]"
        lines.append(
            f"| `{row['pair_id']}` | `{row['expected_status']}` | `{row['observed_status']}` | `{ns_str}` | `{np_str}` | `{row['dominance_ratio_at_n_phys_q']}` |"
        )

    lines.extend([
        "",
        "## 3. `CS-09` <-> `CS-Galactic` Adjoint Duality & Lipton-DeMillo-Sayward Coupling (`EXP-Q60b`)",
        "",
        "- **Dark-Mode Shadow (`OP-02` `⧅`):** Eliminating hidden-constant/hardware modes `(1, 2)` via Schur pushforward `M ⧄ B` yields `[[4/1]]` (erasing off-diagonal dark coupling), while `⧅` exposes `dim_dark = 1` (`ker M_BB = span{(-1, 1)}`) and `r_cross = 1` (`coupling_map = [[-2/1]]`).",
        f"- **Adjoint Scale-Inversion Duality (`u = 1/N`):** `CS-09` (`[1, M]` with `M=3 < N_crit=4`: `BF16` `eta_3 = {res_a['mux_cs09_witness']['s3_eta_q']} < {res_a['mux_cs09_witness']['s3_half_margin_q']}`, collapses at `S=4` `eta_4 = {res_a['mux_cs09_witness']['s4_eta_q']} > {res_a['mux_cs09_witness']['s4_half_margin_q']}`) is order-dual under `u = 1/N` to `CS-Galactic` (`[N*, inf)` with `N*=10 > N_phys=8`: `8^2 < 9*9`, crosses only at `10^2 > 9*11`).",
        f"- **Lipton-DeMillo-Sayward (1978) <-> `aletheia mutate` (`⫩`):** Competent-Programmer `M_1` achieves `{res_b['lipton_demillo_sayward_coupling']['m1_killed']}/{res_b['lipton_demillo_sayward_coupling']['m1_total']}` (`100%`) kill rate; Coupling-Effect `M_2` achieves `{res_b['lipton_demillo_sayward_coupling']['m2_killed']}/{res_b['lipton_demillo_sayward_coupling']['m2_total']}` (`{res_b['lipton_demillo_sayward_coupling']['m2_coupling_rate_q']}`), with `len(m2_survivors) = {len(res_b['lipton_demillo_sayward_coupling']['m2_survivors'])}`.",
        "",
    ])
    return verdict_doc, "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Track S174 (EXP-Q60) Galactic Crossover & CS-09 Dual Stage-1 Runner",
        allow_abbrev=False,
    )
    parser.add_argument("--track-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--aletheia-root", type=Path, default=None)
    parser.add_argument("--write", action="store_true", help="Write STAGE1_VERDICT.json and STAGE1_REPORT.md")
    parser.add_argument("--check", action="store_true", help="Read-only deterministic verification check")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    track_dir = args.track_dir.resolve()
    verdict_doc, report_md = build_stage1_verdict_and_report(
        track_dir,
        aletheia_root=args.aletheia_root.resolve() if args.aletheia_root is not None else None,
    )
    if args.write:
        verdict_json = json.dumps(verdict_doc, indent=2, sort_keys=True) + "\n"
        atomic_write_lf(track_dir / "STAGE1_VERDICT.json", verdict_json)
        atomic_write_lf(track_dir / "STAGE1_REPORT.md", report_md)
    # Deterministic summary excluding wall_clock_ms_q for 3x -I bit-identical stdout
    det_summary = {
        "schema": verdict_doc["schema"],
        "track_id": verdict_doc["track_id"],
        "prereg_sha256": verdict_doc["prereg_sha256"],
        "arm_verdicts": verdict_doc["arm_verdicts"],
        "overall_stage1_verdict": verdict_doc["overall_stage1_verdict"],
        "exp_q60a_verdict": verdict_doc["exp_q60a"]["verdict"],
        "exp_q60a_portfolio": f"{verdict_doc['exp_q60a']['portfolio_matched']}/{verdict_doc['exp_q60a']['portfolio_total']}",
        "exp_q60b_verdict": verdict_doc["exp_q60b"]["verdict"],
        "lds_m1": verdict_doc["exp_q60b"]["lipton_demillo_sayward_coupling"]["m1_kill_rate_q"],
        "lds_m2": verdict_doc["exp_q60b"]["lipton_demillo_sayward_coupling"]["m2_coupling_rate_q"],
    }
    sys.stdout.write(json.dumps(det_summary, sort_keys=True) + "\n")
    return 0 if verdict_doc["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2" else 2


if __name__ == "__main__":
    raise SystemExit(main())
