#!/usr/bin/env python3
"""Option-II ContinuumCore Trust-Core Gate (Exact-Q & Two-Tier Zero-Leak Firewall).

Pure Python stdlib (fractions.Fraction and int ONLY — zero float, zero bare assert).
Every trust-path guard in this module is fail-closed with a named VerificationError
code and mutation-hardened to 100% kill rate by test_continuum_core_r5.py.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any, Dict, Sequence, Tuple


class VerificationError(RuntimeError):
    """Named fail-closed verification error (never stripped by python -O)."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise VerificationError(code, detail)


def ceil_nat_q(x: Fraction) -> int:
    if x <= 0:
        return 0
    return (x.numerator + x.denominator - 1) // x.denominator


@dataclass(frozen=True)
class IntervalQ:
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        require(
            self.lo <= self.hi,
            "ERR_INVALID_INTERVAL_ORDER",
            f"lo={self.lo} > hi={self.hi}",
        )

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi


def interval_inv(iv: IntervalQ) -> IntervalQ:
    require(
        iv.lo > 0,
        "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL",
        f"nonpositive lower bound lo={iv.lo}",
    )
    return IntervalQ(Fraction(1, 1) / iv.hi, Fraction(1, 1) / iv.lo)


def check_steklov_sandwich(t: Fraction, s: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
    require(0 < t, "ERR_STEKLOV_T_NONPOS", f"t={t} must be > 0")
    require(t < Fraction(3, 1), "ERR_STEKLOV_T_GE_3", f"t={t} must be < 3")
    require(s > 0, "ERR_STEKLOV_S_NONPOS", f"s={s} must be > 0")
    s_lo = t * (Fraction(1, 1) - t / 3)
    s_hi = t * (Fraction(1, 1) - t / 3 + Fraction(2, 45) * t * t)
    require(s_lo <= s, "ERR_STEKLOV_S_BELOW_BRACKET", f"s={s} < {s_lo}")
    require(s <= s_hi, "ERR_STEKLOV_S_ABOVE_BRACKET", f"s={s} > {s_hi}")
    ratio = t / s
    lo = Fraction(1, 1) + t / 3
    hi = Fraction(1, 1) + t / (Fraction(3, 1) - t)
    return (lo, ratio, hi)


def bruhat_tits_modulus(p: int, rho: Fraction, eps: Fraction) -> int:
    require(p >= 2, "ERR_BRUHAT_P_LT_2", f"p={p} < 2")
    require(0 <= rho, "ERR_BRUHAT_RHO_NEG", f"rho={rho} < 0")
    require(rho < Fraction(p, 1), "ERR_BRUHAT_CRITICAL_PINCH", f"rho={rho} >= p={p}")
    require(eps > 0, "ERR_BRUHAT_EPS_NONPOS", f"eps={eps} <= 0")
    diff = Fraction(p, 1) - rho
    return max(1, ceil_nat_q((Fraction(p, 1) * rho) / (eps * diff * diff)))


def check_lumpable_row_sums(
    a11: Fraction, a12: Fraction, a21: Fraction, a22: Fraction, r: Fraction,
    b11: Fraction, b12: Fraction, b21: Fraction, b22: Fraction, s: Fraction,
) -> None:
    require(a11 + a12 == Fraction(1, 1) - r, "ERR_LUMP_ROW_A1", "block A row 1 mismatch")
    require(a21 + a22 == Fraction(1, 1) - r, "ERR_LUMP_ROW_A2", "block A row 2 mismatch")
    require(b11 + b12 == Fraction(1, 1) - s, "ERR_LUMP_ROW_B1", "block B row 1 mismatch")
    require(b21 + b22 == Fraction(1, 1) - s, "ERR_LUMP_ROW_B2", "block B row 2 mismatch")


TIER0_ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
TIER1_ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_TIER0_IMPORTS = (
    "import Mathlib",
    "import AnalyticBridge",
    "import Batteries",
    "import Aesop",
    "import Qq",
    "import Std.Tactic.BVDecide",
)

FORBIDDEN_LEAN_ESCAPES = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bunsafe\s",
    r"@\[implemented_by\b",
    r"@\[extern\b",
    r"\baxiom\s+",
)


def classify_axiom_profile(axioms: Sequence[str]) -> str:
    tier = "Tier0_PureConstructive"
    for ax in axioms:
        if ax in TIER0_ALLOWED_AXIOMS:
            continue
        if ax == "Classical.choice":
            tier = "Tier1_Classical"
        else:
            return "Rejected_Unsound"
    return tier


def enforce_axiom_tier(axioms: Sequence[str], claimed_tier: str) -> str:
    actual = classify_axiom_profile(axioms)
    require(actual != "Rejected_Unsound", "ERR_UNSOUND_AXIOM", f"unsound axioms={list(axioms)}")
    if claimed_tier == "Tier0_PureConstructive":
        require(
            actual == "Tier0_PureConstructive",
            "ERR_TIER_CONFLATION",
            f"claimed Tier0_PureConstructive but actual={actual}",
        )
    else:
        require(
            claimed_tier == "Tier1_Classical",
            "ERR_UNKNOWN_CLAIMED_TIER",
            f"unknown claimed tier={claimed_tier!r}",
        )
    return actual


def audit_tier0_lake_manifest(data: Any) -> None:
    require(isinstance(data, dict), "ERR_TIER0_MANIFEST_NOT_DICT", "manifest must be JSON object")
    require("packages" in data, "ERR_TIER0_MANIFEST_NO_PACKAGES", "missing packages field")
    pkgs = data["packages"]
    require(isinstance(pkgs, list), "ERR_TIER0_MANIFEST_BAD_PACKAGES", "packages must be a list")
    require(len(pkgs) == 0, "ERR_TIER0_NONEMPTY_PACKAGES", f"expected empty packages, got {len(pkgs)}")


def audit_tier0_lean_source(rel_name: str, text: str) -> None:
    for tok in FORBIDDEN_TIER0_IMPORTS:
        require(tok not in text, "ERR_TIER0_IMPORTS_TIER1_LEAK", f"{rel_name}: forbidden {tok!r}")
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for pat in FORBIDDEN_LEAN_ESCAPES:
        require(re.search(pat, stripped) is None, "ERR_TIER0_LEAN_ESCAPE", f"{rel_name}: escape {pat}")
    require("/home/" not in text, "ERR_RAW_HOME_PATH", f"{rel_name}: raw /home/ path")
    require("/Users/" not in text, "ERR_RAW_HOME_PATH", f"{rel_name}: raw /Users/ path")


def audit_tier1_manifest(data: Any, expected_toolchain: str) -> None:
    require(isinstance(data, dict), "ERR_TIER1_NOT_DICT", "manifest must be JSON object")
    require(data.get("schema") == "aletheia.lean_tier_manifest.v1", "ERR_TIER1_SCHEMA", "bad schema")
    require(data.get("tier") == "Tier1_Classical", "ERR_TIER1_TIER", "bad tier")
    require(data.get("toolchain") == expected_toolchain, "ERR_TIER1_TOOLCHAIN", "toolchain mismatch")
    require(
        set(data.get("allowed_axioms", [])) == set(TIER1_ALLOWED_AXIOMS),
        "ERR_TIER1_ALLOWED_AXIOMS",
        "allowed_axioms mismatch",
    )
    require(
        {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}.issubset(
            set(data.get("forbidden_axioms", []))
        ),
        "ERR_TIER1_FORBIDDEN_AXIOMS",
        "forbidden_axioms incomplete",
    )
    require(data.get("tier0_local_deps") == ["../core"], "ERR_TIER1_LOCAL_DEPS", "bad tier0_local_deps")
    policy = data.get("one_way_import_policy", {})
    require(policy.get("tier1_imports_tier0") is True, "ERR_TIER1_POLICY_T1_T0", "tier1_imports_tier0 must be true")
    require(policy.get("tier0_imports_tier1") is False, "ERR_TIER1_POLICY_T0_T1", "tier0_imports_tier1 must be false")
    require(
        policy.get("tier0_packages_must_be_empty") is True,
        "ERR_TIER1_POLICY_EMPTY_PKGS",
        "tier0_packages_must_be_empty must be true",
    )
    att = data.get("clean_room_attestation", {})
    require(att.get("zero_vendored_atlas_lean") is True, "ERR_TIER1_CLEAN_ROOM_ATLAS", "atlas attestation false")
    require(att.get("zero_vendored_aquariuslab") is True, "ERR_TIER1_CLEAN_ROOM_AQUA", "aquarius attestation false")
    require(att.get("zero_vendored_noncommercial") is True, "ERR_TIER1_CLEAN_ROOM_NC", "noncommercial attestation false")
    require(att.get("license") == "Apache-2.0", "ERR_TIER1_LICENSE", "license must be Apache-2.0")
    bridges = data.get("flagship_bridges", [])
    require(isinstance(bridges, list), "ERR_TIER1_BRIDGES_TYPE", "flagship_bridges must be list")
    require(len(bridges) == 8, "ERR_TIER1_BRIDGES_COUNT", f"expected 8 flagship bridges, got {len(bridges)}")


def audit_lake_build_result(returncode: int, stdout: str, stderr: str) -> None:
    require(returncode == 0, "ERR_LAKE_BUILD_FAILED", f"rc={returncode}")
    combined = (stdout + "\n" + stderr).lower()
    require("warning:" not in combined, "ERR_LAKE_BUILD_WARNINGS", "warnings detected")


def audit_verify_axioms_stdout(stdout: str, min_decls: int, claimed_tier: str) -> Tuple[int, Tuple[str, ...]]:
    audited = 0
    seen: set[str] = set()
    for line in stdout.splitlines():
        if "does not depend on any axioms" in line:
            audited += 1
        elif "depends on axioms:" in line:
            audited += 1
            m = re.search(r"\[(.*)\]", line)
            require(m is not None, "ERR_AXIOM_LINE_PARSE", f"cannot parse {line!r}")
            assert_m = m
            if assert_m is not None:
                axs = [x.strip() for x in assert_m.group(1).split(",") if x.strip()]
                seen.update(axs)
                enforce_axiom_tier(axs, claimed_tier)
        elif line.strip():
            raise VerificationError("ERR_VERIFY_AXIOMS_UNEXPECTED_LINE", line)
    require(audited >= min_decls, "ERR_VERIFY_AXIOMS_TOO_FEW", f"audited={audited} < {min_decls}")
    return (audited, tuple(sorted(seen)))
