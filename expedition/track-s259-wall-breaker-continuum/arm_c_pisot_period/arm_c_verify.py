#!/usr/bin/env python3
"""
Track S259 / EXP-Q127 — Arm C Verifier: Pisot Contracting Window vs. Period Ring
and Pure-Init Lean 4.36.0 Analytic Bridge (`TrigCReal`).

Pure Python stdlib only (`ast`, `fractions`, `decimal`, `math`, `json`, `hashlib`,
`subprocess`, `tempfile`, `shutil`, `re`, `pathlib`, `sys`, `os`, `argparse`).
CPU-only, zero bare asserts, zero external dependencies, deterministic `--run`
and exact-rederivation `--check`.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path
from typing import Any


ARM_DIR = Path(__file__).resolve().parent
TRACK_DIR = ARM_DIR.parent
EXPEDITION_DIR = TRACK_DIR.parent
LEAN_SRC_DIR = ARM_DIR / "Lean"
S250_CORE_DIR = EXPEDITION_DIR / "track-s250-continuum-core-option2" / "core"

VERDICT_PATH = ARM_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = ARM_DIR / "STAGE1_REPORT.md"

LOCKED_PREREG_SHA256 = (
    "0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6"
)
LOCKED_SYNTHESIS_SHA256 = (
    "8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607"
)
LOCKED_S250_SHA256 = {
    "ContinuumCore/RatQ.lean": (
        "3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143"
    ),
    "ContinuumCore/ConstructiveReal.lean": (
        "5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0"
    ),
    "ContinuumCore/SinEnclosure.lean": (
        "a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e"
    ),
    "VerifyAxioms.lean": (
        "2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195"
    ),
}

LEAN_MODULES = [
    "TrigCReal/RatQ.lean",
    "TrigCReal/ConstructiveReal.lean",
    "TrigCReal/TrigSeries.lean",
    "TrigCReal/ChebyshevNiven.lean",
]
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset(
    {
        "Classical.choice",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    }
)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _parse_float_finite(s: str) -> float:
    val = float(s)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite JSON float: {s!r}")
    return val


def _loads_strict_json(text: str) -> Any:
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_float_finite,
        parse_constant=lambda c: (_ for _ in ()).throw(
            ValueError(f"Invalid JSON constant: {c}")
        ),
    )


def _dumps_canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"


def _strict_json_eq(a: Any, b: Any, path: str = "$") -> None:
    if type(a) is not type(b):
        raise ValueError(
            f"JSON type mismatch at {path}: {type(a).__name__} != {type(b).__name__}"
        )
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            raise ValueError(
                f"JSON keys mismatch at {path}: {sorted(a.keys())} != {sorted(b.keys())}"
            )
        for k in sorted(a.keys()):
            _strict_json_eq(a[k], b[k], f"{path}.{k}")
    elif isinstance(a, list):
        if len(a) != len(b):
            raise ValueError(
                f"JSON list length mismatch at {path}: {len(a)} != {len(b)}"
            )
        for idx, (va, vb) in enumerate(zip(a, b)):
            _strict_json_eq(va, vb, f"{path}[{idx}]")
    elif isinstance(a, float):
        if math.isnan(a) or math.isnan(b) or math.isinf(a) or math.isinf(b):
            raise ValueError(f"Non-finite float at {path}")
        if a != b or math.copysign(1.0, a) != math.copysign(1.0, b):
            raise ValueError(f"Float mismatch at {path}: {a!r} != {b!r}")
    else:
        if a != b:
            raise ValueError(f"Value mismatch at {path}: {a!r} != {b!r}")


def _frac_to_str(f: Fraction) -> str:
    if not isinstance(f, Fraction):
        raise TypeError(f"Expected Fraction, got {type(f).__name__}")
    return f"{f.numerator}/{f.denominator}"


def _frac_to_dec(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def _dec_str(d: Decimal, places: int = 24) -> str:
    if not d.is_finite():
        raise ValueError(f"Non-finite Decimal: {d}")
    fmt = f"{{:.{places}e}}"
    return fmt.format(d)


def _atan_inv_dec(x_inv: int) -> Decimal:
    if type(x_inv) is not int or x_inv <= 1:
        raise ValueError(f"Expected int > 1, got {x_inv!r}")
    x2 = Decimal(x_inv * x_inv)
    term = Decimal(1) / Decimal(x_inv)
    total = term
    k = 1
    while True:
        term = -term / x2
        add = term / Decimal(2 * k + 1)
        if add == 0:
            break
        total += add
        k += 1
    return total


def _pi_dec(prec: int = 100) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 12
        val = Decimal(4) * (
            Decimal(4) * _atan_inv_dec(5) - _atan_inv_dec(239)
        )
    with localcontext() as ctx:
        ctx.prec = prec
        return +val


def _bisect_root(poly_fn: Any, lo: str, hi: str, prec: int = 100) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 12
        a = Decimal(lo)
        b = Decimal(hi)
        fa = poly_fn(a)
        fb = poly_fn(b)
        if (fa > 0 and fb > 0) or (fa < 0 and fb < 0):
            raise ValueError("Root not bracketed in _bisect_root")
        iters = int((prec + 12) * 3.5) + 20
        for _ in range(iters):
            mid = (a + b) / Decimal(2)
            fm = poly_fn(mid)
            if fm == 0:
                a = b = mid
                break
            if (fa <= 0 and fm <= 0) or (fa >= 0 and fm >= 0):
                a, fa = mid, fm
            else:
                b = mid
        root = (a + b) / Decimal(2)
    with localcontext() as ctx:
        ctx.prec = prec
        return +root


# =============================================================================
# KG_C1: Pure-Init Lean 4.36.0 TrigCReal Library & Live Axiom Audit
# =============================================================================


def _extract_public_lean_decls(lean_dir: Path) -> list[str]:
    ns_re = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)\s*$")
    end_re = re.compile(r"^end\s+([A-Za-z0-9_.']+)\s*$")
    decl_re = re.compile(
        r"^(?:@\[[^\]]+\]\s+)*(?:noncomputable\s+)?(theorem|def|abbrev)\s+([A-Za-z0-9_.']+)"
    )
    all_decls: list[str] = []
    for rel in LEAN_MODULES:
        path = lean_dir / rel
        if not path.is_file():
            raise ValueError(f"Missing Lean module: {rel}")
        stack: list[str] = []
        in_block = False
        for raw in path.read_text(encoding="utf-8").splitlines():
            if in_block:
                if "-/" in raw:
                    in_block = False
                continue
            stripped = raw.strip()
            if stripped.startswith("/-") and "-/" not in stripped:
                in_block = True
                continue
            if stripped.startswith("--") or not stripped:
                continue
            m_ns = ns_re.match(stripped)
            if m_ns:
                stack.append(m_ns.group(1))
                continue
            m_end = end_re.match(stripped)
            if m_end:
                if stack and stack[-1] == m_end.group(1):
                    stack.pop()
                continue
            if raw.startswith(" ") or raw.startswith("\t"):
                continue
            if stripped.startswith("private "):
                continue
            if stripped.startswith("protected "):
                stripped = stripped[len("protected ") :]
            m_d = decl_re.match(stripped)
            if m_d:
                name = m_d.group(2)
                fq = ".".join(stack + [name]) if stack else name
                all_decls.append(fq)
    return all_decls


def _parse_verify_axioms_file(path: Path) -> list[str]:
    if not path.is_file():
        raise ValueError("Missing VerifyAxioms.lean")
    pat = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
    decls: list[str] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        m = pat.match(raw.strip())
        if m:
            decls.append(m.group(1))
    return decls


def run_kg_c1() -> dict[str, Any]:
    # 1. Verify read-only S250 SHA-256 anchors and prereg/synthesis SHA-256 anchors
    s250_checks: dict[str, dict[str, Any]] = {}
    s250_all_ok = True
    for rel, expected in sorted(LOCKED_S250_SHA256.items()):
        p = S250_CORE_DIR / rel
        if not p.is_file():
            raise ValueError(f"Read-only S250 anchor missing: {rel}")
        actual = _sha256_file(p)
        matched = actual == expected
        if not matched:
            s250_all_ok = False
        s250_checks[rel] = {
            "expected_sha256": expected,
            "actual_sha256": actual,
            "matched": matched,
        }

    prereg_path = TRACK_DIR / "PREREG_Q127.md"
    synth_path = EXPEDITION_DIR / "scratch" / "WALL_BREAKER_SYNTHESIS_Q127.md"
    prereg_sha = _sha256_file(prereg_path)
    synth_sha = _sha256_file(synth_path)
    anchors_ok = (
        s250_all_ok
        and prereg_sha == LOCKED_PREREG_SHA256
        and synth_sha == LOCKED_SYNTHESIS_SHA256
    )

    # 2. Verify pure-Init Lake project configuration (no [[lean_exe]], packages=[])
    toolchain = (LEAN_SRC_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    lakefile_text = (LEAN_SRC_DIR / "lakefile.toml").read_text(encoding="utf-8")
    manifest = _loads_strict_json(
        (LEAN_SRC_DIR / "lake-manifest.json").read_text(encoding="utf-8")
    )
    has_lean_lib = "[[lean_lib]]" in lakefile_text
    has_lean_exe = "[[lean_exe]]" in lakefile_text
    manifest_packages = manifest.get("packages", None)
    packages_empty = isinstance(manifest_packages, list) and len(manifest_packages) == 0

    # 3. Verify no Mathlib imports & VerifyAxioms.lean covers EVERY public decl
    lean_files = sorted(LEAN_SRC_DIR.rglob("*.lean"))
    mathlib_hits: list[str] = []
    source_shas: dict[str, str] = {}
    for lf in lean_files:
        rel = lf.relative_to(LEAN_SRC_DIR).as_posix()
        source_shas[rel] = _sha256_file(lf)
        for line in lf.read_text(encoding="utf-8").splitlines():
            s = line.strip()
            if s.startswith("import ") and "Mathlib" in s:
                mathlib_hits.append(f"{rel}: {s}")

    expected_decls = _extract_public_lean_decls(LEAN_SRC_DIR)
    listed_decls = _parse_verify_axioms_file(LEAN_SRC_DIR / "VerifyAxioms.lean")
    decl_coverage_exact = expected_decls == listed_decls

    # Required flagship theorems present
    required_symbols = [
        "TrigCReal.cosCReal",
        "TrigCReal.sinCReal",
        "TrigCReal.cosCReal_add",
        "TrigCReal.sinCReal_add",
        "TrigCReal.cosCReal_sq_add_sinCReal_sq",
        "TrigCReal.cheb2Rat",
        "TrigCReal.cheb2",
        "TrigCReal.two_mul_cosCReal_nat_mul",
        "TrigCReal.piHalf",
        "TrigCReal.piCReal",
        "TrigCReal.cosCReal_pi",
        "TrigCReal.arccosOneThird",
        "TrigCReal.arccosThreeFifths",
        "TrigCReal.niven_irrational_over_pi",
        "TrigCReal.arccos_one_third_irrational_over_pi",
        "TrigCReal.arccos_three_fifths_irrational_over_pi",
        "TrigCReal.rational_angle_one_half_control",
    ]
    missing_symbols = [s for s in required_symbols if s not in expected_decls]

    # 4. Run live isolated `lake build && lake env lean VerifyAxioms.lean`
    # Building in a fresh TemporaryDirectory guarantees zero stale .olean cache
    # AND keeps arm_c_pisot_period/Lean/ free of binary .lake artifacts.
    with tempfile.TemporaryDirectory(prefix="trigcreal_isolated_") as tmpdir:
        iso_lean = Path(tmpdir) / "Lean"
        shutil.copytree(
            LEAN_SRC_DIR,
            iso_lean,
            ignore=shutil.ignore_patterns(".lake", "__pycache__"),
        )
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        build_proc = subprocess.run(
            ["lake", "build"],
            cwd=str(iso_lean),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        build_ok = build_proc.returncode == 0
        if not build_ok:
            raise RuntimeError(
                f"Isolated lake build failed (rc={build_proc.returncode}):\n"
                f"{build_proc.stdout}\n{build_proc.stderr}"
            )
        ax_proc = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=str(iso_lean),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        ax_ok = ax_proc.returncode == 0
        if not ax_ok:
            raise RuntimeError(
                f"Isolated VerifyAxioms failed (rc={ax_proc.returncode}):\n"
                f"{ax_proc.stdout}\n{ax_proc.stderr}"
            )
        raw_out = ax_proc.stdout + "\n" + ax_proc.stderr

    pat_no = re.compile(r"^'([^']+)' does not depend on any axioms$")
    pat_dep = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    audited_names: list[str] = []
    unique_axioms: set[str] = set()
    zero_axiom_count = 0
    unparsed_lines: list[str] = []
    flagship_axioms: dict[str, list[str]] = {}

    for raw_line in raw_out.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m1 = pat_no.match(line)
        if m1:
            name = m1.group(1)
            audited_names.append(name)
            zero_axiom_count += 1
            if name in required_symbols:
                flagship_axioms[name] = []
            continue
        m2 = pat_dep.match(line)
        if m2:
            name = m2.group(1)
            axs = sorted(a.strip() for a in m2.group(2).split(",") if a.strip())
            audited_names.append(name)
            unique_axioms.update(axs)
            if name in required_symbols:
                flagship_axioms[name] = axs
            continue
        unparsed_lines.append(line)

    output_matches_decls = audited_names == expected_decls
    forbidden_used = sorted(unique_axioms - ALLOWED_AXIOMS)
    axioms_pure = (
        len(forbidden_used) == 0
        and len(unique_axioms & FORBIDDEN_AXIOMS) == 0
        and len(unparsed_lines) == 0
    )

    # Verify Lean/ directory on disk has no .lake binary dir
    lake_dir_clean = not (LEAN_SRC_DIR / ".lake").exists()

    passed = (
        anchors_ok
        and toolchain == "leanprover/lean4:v4.36.0"
        and has_lean_lib
        and (not has_lean_exe)
        and packages_empty
        and len(mathlib_hits) == 0
        and decl_coverage_exact
        and len(missing_symbols) == 0
        and build_ok
        and ax_ok
        and output_matches_decls
        and axioms_pure
        and lake_dir_clean
    )

    return {
        "gate": "KG_C1",
        "passed": passed,
        "toolchain": toolchain,
        "has_lean_lib": has_lean_lib,
        "has_lean_exe": has_lean_exe,
        "manifest_packages_empty": packages_empty,
        "mathlib_import_count": len(mathlib_hits),
        "lake_dir_clean": lake_dir_clean,
        "s250_anchors_verified": s250_all_ok,
        "s250_anchors": s250_checks,
        "prereg_sha256_matched": prereg_sha == LOCKED_PREREG_SHA256,
        "synthesis_sha256_matched": synth_sha == LOCKED_SYNTHESIS_SHA256,
        "external_anchor_dependencies": {
            "fail_closed_on_missing_or_mismatch": True,
            "required_relative_paths": [
                "../PREREG_Q127.md",
                "../../scratch/WALL_BREAKER_SYNTHESIS_Q127.md",
            ]
            + [
                f"../../track-s250-continuum-core-option2/core/{rel}"
                for rel in sorted(LOCKED_S250_SHA256.keys())
            ],
            "isolated_snapshot_note": (
                "Full --run and --check verify all read-only external anchors on disk "
                "and intentionally fail closed (FileNotFoundError/ValueError) if any "
                "external anchor is absent or modified in an isolated snapshot."
            ),
        },
        "public_decl_count": len(expected_decls),
        "verify_axioms_decl_count": len(listed_decls),
        "axiom_audit_decl_scope": (
            f"All {len(expected_decls)} explicit public theorem/def/abbrev declarations "
            "across the 4 TrigCReal modules (structure-generated kernel projections/constructors "
            "and typeclass instances are excluded from individual #print axioms lines as "
            "definitionally trivial kernel projections and are transitively exercised by the "
            "audited declarations)."
        ),
        "decl_coverage_exact": decl_coverage_exact,
        "output_matches_decls": output_matches_decls,
        "zero_axiom_decl_count": zero_axiom_count,
        "unique_axioms": sorted(unique_axioms),
        "forbidden_axioms_found": forbidden_used,
        "unparsed_output_count": len(unparsed_lines),
        "missing_flagship_symbols": missing_symbols,
        "flagship_axioms": flagship_axioms,
        "lean_source_sha256": source_shas,
    }


# =============================================================================
# KG_C2: Pisot vs. Non-Pisot / pi Contracting-Window Separation Radius h(Lambda_N)
# =============================================================================


def _poly_separation_algebraic(
    beta_dec: Decimal,
    companion_coeffs: list[int],
    digits: list[int],
    N: int,
    prec: int = 80,
) -> tuple[int, Decimal]:
    """
    Exact Z[beta] polynomial separation radius:
      Lambda_N = { sum_{k=0}^N a_k beta^k : a_k in digits },
    deduplicating distinct representations of the SAME element of Z[beta] using
    exact integer companion-matrix reduction (beta^d = sum_{j=0}^{d-1} c_j beta^j).
    """
    d = len(companion_coeffs)
    with localcontext() as ctx:
        ctx.prec = prec
        pows_vec: list[tuple[int, ...]] = []
        cur = [0] * d
        cur[0] = 1
        for _ in range(N + 1):
            pows_vec.append(tuple(cur))
            nxt = [0] * d
            top = cur[d - 1]
            for j in range(1, d):
                nxt[j] = cur[j - 1]
            for j in range(d):
                nxt[j] += top * companion_coeffs[j]
            cur = nxt
        pows_dec = [Decimal(1)]
        for _ in range(N):
            pows_dec.append(pows_dec[-1] * beta_dec)

        vals: dict[tuple[int, ...], Decimal] = {}

        def rec(k: int, vec: tuple[int, ...], val: Decimal) -> None:
            if k > N:
                if vec not in vals:
                    vals[vec] = val
                return
            pv = pows_vec[k]
            pd = pows_dec[k]
            for a in digits:
                if a == 0:
                    rec(k + 1, vec, val)
                else:
                    nvec = tuple(vec[j] + a * pv[j] for j in range(d))
                    rec(k + 1, nvec, val + Decimal(a) * pd)

        rec(0, tuple([0] * d), Decimal(0))
        svals = sorted(vals.values())
        if len(svals) < 2:
            raise ValueError("Need >= 2 distinct points for separation radius")
        min_gap = min(svals[i + 1] - svals[i] for i in range(len(svals) - 1))
        return len(svals), min_gap


def _poly_separation_transcendental(
    beta_dec: Decimal, digits: list[int], N: int, prec: int = 80
) -> tuple[int, Decimal]:
    """
    For transcendental beta (pi), all polynomials sum_{k=0}^N a_k beta^k with
    distinct digit tuples are algebraically distinct.
    """
    with localcontext() as ctx:
        ctx.prec = prec
        pows_dec = [Decimal(1)]
        for _ in range(N):
            pows_dec.append(pows_dec[-1] * beta_dec)
        vals: list[Decimal] = []

        def rec(k: int, val: Decimal) -> None:
            if k > N:
                vals.append(val)
                return
            pd = pows_dec[k]
            for a in digits:
                rec(k + 1, val + Decimal(a) * pd)

        rec(0, Decimal(0))
        vals.sort()
        min_gap = min(vals[i + 1] - vals[i] for i in range(len(vals) - 1))
        return len(vals), min_gap


def _power_int_dist_profile(beta_dec: Decimal, n_max: int = 48, prec: int = 90) -> dict[str, Any]:
    with localcontext() as ctx:
        ctx.prec = prec
        cur = Decimal(1)
        dists: list[Decimal] = []
        for _ in range(1, n_max + 1):
            cur = cur * beta_dec
            nearest = cur.to_integral_value()
            dists.append(abs(cur - nearest))
        mean_all = sum(dists, Decimal(0)) / Decimal(len(dists))
        mean_tail = sum(dists[n_max // 2 :], Decimal(0)) / Decimal(len(dists[n_max // 2 :]))
        return {
            "dist_n12": float(dists[11]),
            "dist_n24": float(dists[23]),
            "dist_n36": float(dists[35]),
            "dist_n48": float(dists[47]),
            "mean_dist_1_to_48": float(mean_all),
            "mean_dist_25_to_48": float(mean_tail),
        }


def run_kg_c2() -> dict[str, Any]:
    prec = 90
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _pi_dec(prec)
        # 1. Quadratic Pisot: phi (x^2 - x - 1 = 0), conjugate = -1/phi
        phi = _bisect_root(lambda x: x * x - x - Decimal(1), "1.5", "1.7", prec)
        phi_c2_abs = Decimal(1) / phi
        garsia_phi = Decimal(1) - phi_c2_abs  # M = 1

        # 2. Cubic Pisot 1: Tribonacci tau_3 (x^3 - x^2 - x - 1 = 0)
        # Complex conjugate pair has product = 1/tau_3 => |tau_2| = |tau_3| = tau_3^{-1/2}
        tau3 = _bisect_root(
            lambda x: x * x * x - x * x - x - Decimal(1), "1.8", "1.9", prec
        )
        tau3_conj_abs = (Decimal(1) / tau3).sqrt()
        garsia_tau3 = (Decimal(1) - tau3_conj_abs) ** 2  # M = 1

        # 3. Cubic Pisot 2: Plastic constant rho (x^3 - x - 1 = 0)
        # Complex conjugate pair has product = 1/rho => |rho_2| = |rho_3| = rho^{-1/2}
        rho = _bisect_root(
            lambda x: x * x * x - x - Decimal(1), "1.3", "1.4", prec
        )
        rho_conj_abs = (Decimal(1) / rho).sqrt()
        garsia_rho = (Decimal(1) - rho_conj_abs) ** 2  # M = 1

        # 4. Non-Pisot algebraic control 1: degree-4 Salem (x^4 - x^3 - x^2 - x + 1 = 0)
        # Roots: sigma > 1, 1/sigma < 1, and two conjugates ON the unit circle |s3| = |s4| = 1
        salem = _bisect_root(
            lambda x: x**4 - x**3 - x**2 - x + Decimal(1), "1.7", "1.8", prec
        )
        salem_max_conj = Decimal(1)

        # 5. Non-Pisot algebraic control 2: degree-3 Perron (x^3 - 4x - 1 = 0)
        # Dominant root theta_P ~ 2.1149, expanding negative conjugate theta_2 ~ -1.8608 (|theta_2| > 1!)
        perron = _bisect_root(
            lambda x: x**3 - Decimal(4) * x - Decimal(1), "2.0", "2.2", prec
        )
        perron_neg_conj = _bisect_root(
            lambda x: x**3 - Decimal(4) * x - Decimal(1), "-2.0", "-1.7", prec
        )
        perron_max_conj = abs(perron_neg_conj)

    # Evaluate canonical-alphabet separation radius h(P_N(beta)) across growing N
    # Canonical beta-expansion alphabet A_beta = {0, 1, ..., floor(beta)}
    specs = [
        ("phi_pisot_deg2", "Pisot", phi, [1, 1], [0, 1], [4, 6, 8, 10, 12], garsia_phi, phi_c2_abs),
        ("tribonacci_pisot_deg3", "Pisot", tau3, [1, 1, 1], [0, 1], [4, 6, 8, 10, 12], garsia_tau3, tau3_conj_abs),
        ("plastic_pisot_deg3", "Pisot", rho, [1, 1, 0], [0, 1], [4, 6, 8, 10, 12], garsia_rho, rho_conj_abs),
        ("salem_non_pisot_deg4", "Salem", salem, [-1, 1, 1, 1], [0, 1], [4, 6, 8, 10, 12], Decimal(0), salem_max_conj),
        ("perron_non_pisot_deg3", "Perron", perron, [1, 4, 0], [0, 1, 2], [2, 4, 6, 7], Decimal(0), perron_max_conj),
    ]

    results: dict[str, Any] = {}
    for name, cls, beta_d, comp, digits, Ns, garsia_lb, max_conj in specs:
        series = []
        for N in Ns:
            n_pts, h_val = _poly_separation_algebraic(beta_d, comp, digits, N, prec=80)
            series.append(
                {
                    "N": N,
                    "distinct_points": n_pts,
                    "h_Lambda_N": float(h_val),
                    "h_Lambda_N_str": _dec_str(h_val, 16),
                }
            )
        pdist = _power_int_dist_profile(beta_d, n_max=48, prec=prec)
        results[name] = {
            "class": cls,
            "beta_value": str(beta_d)[:32],
            "canonical_digits": digits,
            "max_other_conjugate_abs": float(max_conj),
            "garsia_uniform_lower_bound": float(garsia_lb),
            "separation_curve": series,
            "h_final": series[-1]["h_Lambda_N"],
            "h_ratio_final_over_initial": series[-1]["h_Lambda_N"] / series[0]["h_Lambda_N"],
            "power_int_distance": pdist,
        }

    # Transcendental control: pi with canonical alphabet {0, 1, 2, 3}
    pi_series = []
    for N in [2, 3, 4, 5, 6]:
        n_pts, h_val = _poly_separation_transcendental(pi_d, [0, 1, 2, 3], N, prec=80)
        pi_series.append(
            {
                "N": N,
                "distinct_points": n_pts,
                "h_Lambda_N": float(h_val),
                "h_Lambda_N_str": _dec_str(h_val, 16),
            }
        )
    pi_pdist = _power_int_dist_profile(pi_d, n_max=48, prec=prec)
    results["pi_transcendental"] = {
        "class": "Transcendental",
        "beta_value": str(pi_d)[:32],
        "canonical_digits": [0, 1, 2, 3],
        "max_other_conjugate_abs": None,
        "garsia_uniform_lower_bound": 0.0,
        "separation_curve": pi_series,
        "h_final": pi_series[-1]["h_Lambda_N"],
        "h_ratio_final_over_initial": pi_series[-1]["h_Lambda_N"] / pi_series[0]["h_Lambda_N"],
        "power_int_distance": pi_pdist,
    }

    # Check quantitative kill-gate criteria:
    # 1) Every Pisot satisfies h(Lambda_N) >= garsia_lb > 0 across all tested N AND dist(theta^48, Z) < 5e-3
    pisot_keys = ["phi_pisot_deg2", "tribonacci_pisot_deg3", "plastic_pisot_deg3"]
    pisot_uniform_ok = all(
        results[k]["garsia_uniform_lower_bound"] > 0.0
        and all(
            pt["h_Lambda_N"] >= results[k]["garsia_uniform_lower_bound"]
            for pt in results[k]["separation_curve"]
        )
        and results[k]["power_int_distance"]["dist_n48"] < 5e-3
        for k in pisot_keys
    )
    # 2) Non-Pisot controls collapse:
    #    - Salem h_final < 0.03 and ratio < 0.12 and mean tail dist > 0.10
    #    - Perron h_final < 0.01 and ratio < 0.07 and mean tail dist > 0.15
    #    - pi h_final < 0.002 and ratio < 0.02 and mean tail dist > 0.15
    salem_collapse = (
        results["salem_non_pisot_deg4"]["h_final"] < 0.03
        and results["salem_non_pisot_deg4"]["h_ratio_final_over_initial"] < 0.12
        and results["salem_non_pisot_deg4"]["power_int_distance"]["mean_dist_25_to_48"] > 0.10
    )
    perron_collapse = (
        results["perron_non_pisot_deg3"]["h_final"] < 0.01
        and results["perron_non_pisot_deg3"]["h_ratio_final_over_initial"] < 0.07
        and results["perron_non_pisot_deg3"]["power_int_distance"]["mean_dist_25_to_48"] > 0.15
    )
    pi_collapse = (
        results["pi_transcendental"]["h_final"] < 0.002
        and results["pi_transcendental"]["h_ratio_final_over_initial"] < 0.02
        and results["pi_transcendental"]["power_int_distance"]["mean_dist_25_to_48"] > 0.15
    )

    passed = pisot_uniform_ok and salem_collapse and perron_collapse and pi_collapse
    return {
        "gate": "KG_C2",
        "passed": passed,
        "pisot_uniform_positive_verified": pisot_uniform_ok,
        "salem_collapse_verified": salem_collapse,
        "perron_collapse_verified": perron_collapse,
        "pi_collapse_verified": pi_collapse,
        "min_pisot_h_final": min(results[k]["h_final"] for k in pisot_keys),
        "max_non_pisot_perron_pi_h_final": max(
            results["perron_non_pisot_deg3"]["h_final"],
            results["pi_transcendental"]["h_final"],
        ),
        "models": results,
    }


# =============================================================================
# KG_C3: Fricke-Vogt Exact-Q Trace Map & W^{1,r} Quasicrystal Phason Tomography
# =============================================================================


def _mat2_mul(
    A: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
    B: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    return (
        (
            A[0][0] * B[0][0] + A[0][1] * B[1][0],
            A[0][0] * B[0][1] + A[0][1] * B[1][1],
        ),
        (
            A[1][0] * B[0][0] + A[1][1] * B[1][0],
            A[1][0] * B[0][1] + A[1][1] * B[1][1],
        ),
    )


def _mat2_tr(
    A: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
) -> Fraction:
    return A[0][0] + A[1][1]


def _mat2_det(
    A: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
) -> Fraction:
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def _fricke_vogt_check(
    vA: Fraction, vB: Fraction, E: Fraction, steps: int = 20
) -> dict[str, Any]:
    MA = ((E - vA, Fraction(-1)), (Fraction(1), Fraction(0)))
    MB = ((E - vB, Fraction(-1)), (Fraction(1), Fraction(0)))
    mats = [MB, MA]
    for _ in range(2, steps + 3):
        mats.append(_mat2_mul(mats[-1], mats[-2]))
    dets_all_one = all(_mat2_det(m) == Fraction(1) for m in mats)
    traces = [_mat2_tr(m) for m in mats]
    # Exact Fricke-Vogt trace map recursion: t_{n+2} = t_{n+1} * t_n - t_{n-1}
    rec_ok = all(
        traces[n + 2] == traces[n + 1] * traces[n] - traces[n - 1]
        for n in range(1, steps + 1)
    )
    # Exact Fricke-Vogt invariant I_n = x_n^2 + y_n^2 + z_n^2 - x_n y_n z_n - 4
    invs = [
        traces[n] ** 2
        + traces[n + 1] ** 2
        + traces[n + 2] ** 2
        - traces[n] * traces[n + 1] * traces[n + 2]
        - Fraction(4)
        for n in range(steps + 1)
    ]
    expected_I = (vA - vB) ** 2
    conserved = all(val == expected_I for val in invs)
    return {
        "vA": _frac_to_str(vA),
        "vB": _frac_to_str(vB),
        "E": _frac_to_str(E),
        "steps": steps,
        "sl2_det_all_one": dets_all_one,
        "trace_map_recursion_exact": rec_ok,
        "expected_I": _frac_to_str(expected_I),
        "I_n0": _frac_to_str(invs[0]),
        "I_n20": _frac_to_str(invs[steps]),
        "conserved_all_steps": conserved,
        "first_6_traces": [_frac_to_str(t) for t in traces[:6]],
    }


def _sturmian_word(length: int, alpha_dec: Decimal, c_perp_dec: Decimal) -> list[int]:
    out: list[int] = []
    with localcontext() as ctx:
        ctx.prec = 80
        for i in range(length):
            f1 = int(
                (Decimal(i + 1) * alpha_dec + c_perp_dec).to_integral_value(
                    rounding=ROUND_FLOOR
                )
            )
            f0 = int(
                (Decimal(i) * alpha_dec + c_perp_dec).to_integral_value(
                    rounding=ROUND_FLOOR
                )
            )
            out.append(1 if f1 > f0 else 0)
    return out


def _substitution_word(rules: dict[int, list[int]], seed: list[int], min_len: int) -> list[int]:
    w = list(seed)
    while len(w) < min_len:
        nxt: list[int] = []
        for ch in w:
            nxt.extend(rules[ch])
        w = nxt
    return w


def _solve_linear_kirchhoff_exact(
    n_nodes: int,
    edges: list[tuple[int, int, Fraction]],
    fixed: dict[int, Fraction],
) -> tuple[dict[int, Fraction], Fraction]:
    free = [i for i in range(n_nodes) if i not in fixed]
    idx = {u: k for k, u in enumerate(free)}
    m = len(free)
    A = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    b = [Fraction(0) for _ in range(m)]
    for u, v, c in edges:
        if u in idx:
            iu = idx[u]
            A[iu][iu] += c
            if v in idx:
                A[iu][idx[v]] -= c
            else:
                b[iu] += c * fixed[v]
        if v in idx:
            iv = idx[v]
            A[iv][iv] += c
            if u in idx:
                A[iv][idx[u]] -= c
            else:
                b[iv] += c * fixed[u]
    for col in range(m):
        piv = -1
        for r in range(col, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise ValueError("Singular Kirchhoff linear system")
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        pv = A[col][col]
        for r in range(col + 1, m):
            f = A[r][col] / pv
            if f != 0:
                for c2 in range(col, m):
                    A[r][c2] -= f * A[col][c2]
                b[r] -= f * b[col]
    x = [Fraction(0)] * m
    for r in range(m - 1, -1, -1):
        s = b[r]
        for c2 in range(r + 1, m):
            s -= A[r][c2] * x[c2]
        x[r] = s / A[r][r]
    pot = dict(fixed)
    for k, u in enumerate(free):
        pot[u] = x[k]
    G2 = sum(c * (pot[u] - pot[v]) ** 2 for u, v, c in edges)
    return pot, G2


def _solve_nonlinear_kirchhoff_decimal(
    n_nodes: int,
    edges_dec: list[tuple[int, int, Decimal]],
    fixed_dec: dict[int, Decimal],
    r_dec: Decimal,
    init_pot_dec: dict[int, Decimal],
    prec: int = 80,
) -> tuple[list[Decimal], Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        free = [i for i in range(n_nodes) if i not in fixed_dec]
        idx = {u: k for k, u in enumerate(free)}
        m = len(free)
        V = [init_pot_dec[i] for i in range(n_nodes)]
        rm1 = r_dec - Decimal(1)
        rm2 = r_dec - Decimal(2)
        zero = Decimal(0)
        res = Decimal(1)
        for _ in range(60):
            F = [zero] * m
            J = [[zero] * m for _ in range(m)]
            for u, v, c in edges_dec:
                du = V[u] - V[v]
                ad = abs(du)
                if ad == zero:
                    cur = zero
                    deriv = zero
                else:
                    sgn = Decimal(1) if du > zero else Decimal(-1)
                    p_rm2 = ad**rm2
                    cur = c * sgn * ad * p_rm2
                    deriv = c * rm1 * p_rm2
                if u in idx:
                    iu = idx[u]
                    F[iu] += cur
                    J[iu][iu] += deriv
                    if v in idx:
                        J[iu][idx[v]] -= deriv
                if v in idx:
                    iv = idx[v]
                    F[iv] -= cur
                    J[iv][iv] += deriv
                    if u in idx:
                        J[iv][idx[u]] -= deriv
            res = max((abs(val) for val in F), default=zero)
            if res < Decimal("1e-60"):
                break
            rhs = [-val for val in F]
            for col in range(m):
                piv = max(range(col, m), key=lambda r_idx: abs(J[r_idx][col]))
                if J[piv][col] == zero:
                    raise ValueError("Singular Jacobian in nonlinear Kirchhoff solver")
                J[col], J[piv] = J[piv], J[col]
                rhs[col], rhs[piv] = rhs[piv], rhs[col]
                pv = J[col][col]
                for r_idx in range(col + 1, m):
                    f = J[r_idx][col] / pv
                    if f != zero:
                        for c2 in range(col, m):
                            J[r_idx][c2] -= f * J[col][c2]
                        rhs[r_idx] -= f * rhs[col]
            delta = [zero] * m
            for r_idx in range(m - 1, -1, -1):
                s = rhs[r_idx]
                for c2 in range(r_idx + 1, m):
                    s -= J[r_idx][c2] * delta[c2]
                delta[r_idx] = s / J[r_idx][r_idx]
            for k, u in enumerate(free):
                V[u] += delta[k]
        Gr = sum(
            (c * (abs(V[u] - V[v]) ** r_dec) for u, v, c in edges_dec), zero
        )
        return V, Gr, res


def _build_two_rail_ladder(
    word: list[int],
    cond_map: dict[int, Fraction],
    c_bot: Fraction = Fraction(2),
    g_rung: Fraction = Fraction(1, 2),
) -> tuple[int, list[tuple[int, int, Fraction]], dict[int, Fraction]]:
    L = len(word)
    n_nodes = 2 * (L + 1)
    edges: list[tuple[int, int, Fraction]] = []
    for i, sym in enumerate(word):
        edges.append((i, i + 1, cond_map[sym]))
        edges.append((L + 1 + i, L + 2 + i, c_bot))
    for i in range(L + 1):
        edges.append((i, L + 1 + i, g_rung))
    fixed = {0: Fraction(1), L: Fraction(0)}
    return n_nodes, edges, fixed


def _probe_ladder_w1r(
    word: list[int],
    cond_map: dict[int, Fraction],
    prec: int = 80,
) -> dict[str, Any]:
    """
    Match linear r=2 effective conductance EXACTLY to G_2 = 1/1 in Fraction arithmetic,
    then evaluate d_r Lambda_r|_{r=2} both via exact variational envelope formula AND
    independent from-scratch nonlinear Newton-Raphson central FD at r = 2 +/- 1e-12.
    """
    n_nodes, edges, fixed = _build_two_rail_ladder(word, cond_map)
    _, G2_raw = _solve_linear_kirchhoff_exact(n_nodes, edges, fixed)
    edges_norm = [(u, v, c / G2_raw) for u, v, c in edges]
    pot_n, G2_matched = _solve_linear_kirchhoff_exact(n_nodes, edges_norm, fixed)
    if G2_matched != Fraction(1):
        raise ValueError(f"Exact r=2 conductance matching failed: {G2_matched}")

    with localcontext() as ctx:
        ctx.prec = prec
        slope_env = Decimal(0)
        for u, v, c in edges_norm:
            dv = abs(_frac_to_dec(pot_n[u] - pot_n[v]))
            if dv > 0:
                slope_env += _frac_to_dec(c) * dv * dv * dv.ln()
        edges_dec = [(u, v, _frac_to_dec(c)) for u, v, c in edges_norm]
        fixed_dec = {u: _frac_to_dec(val) for u, val in fixed.items()}
        init_dec = {u: _frac_to_dec(val) for u, val in pot_n.items()}
        h = Decimal("1e-12")
        _, Gp, resp = _solve_nonlinear_kirchhoff_decimal(
            n_nodes, edges_dec, fixed_dec, Decimal(2) + h, init_dec, prec=prec
        )
        _, Gm, resm = _solve_nonlinear_kirchhoff_decimal(
            n_nodes, edges_dec, fixed_dec, Decimal(2) - h, init_dec, prec=prec
        )
        slope_fd = (Gp - Gm) / (Decimal(2) * h)
        fd_err = abs(slope_env - slope_fd)
        kres = max(resp, resm)

    return {
        "word": "".join(str(s) for s in word),
        "length": len(word),
        "symbol_counts": {str(k): word.count(k) for k in sorted(cond_map.keys())},
        "G2_raw": float(_frac_to_dec(G2_raw)),
        "G2_matched_exact": _frac_to_str(G2_matched),
        "d_r_Lambda_r_at_2_envelope": float(slope_env),
        "d_r_Lambda_r_at_2_envelope_str": _dec_str(slope_env, 18),
        "d_r_Lambda_r_at_2_newton_fd": float(slope_fd),
        "fd_vs_envelope_abs_err": float(fd_err),
        "newton_max_kres": float(kres),
    }


def _bruhat_tits_w2_reference(prec: int = 80) -> dict[str, Any]:
    """
    Bruhat-Tits tree (Axis W2): R_{p,r}^{(inf)} = 1 / (1 - p^{-r/(r-1)}),
    G_{p,r}^{(inf)} = 1 / R_{p,r}^{(inf)} = 1 - p^{-r/(r-1)}.
    Like-for-like derivatives at r = 2:
      d_r ln R_{p,r}^{(inf)}|_{r=2} = +ln(p) / (p^2 - 1) > 0,
      d_r ln G_{p,r}^{(inf)}|_{r=2} = -ln(p) / (p^2 - 1) < 0.
    Both finite quasicrystal ladders and Bruhat-Tits trees share the SAME sign
    under like-for-like comparison (d_r ln R_r|_2 > 0, equivalently
    d_r ln G_r|_2 < 0). The genuine structural contrast is Type P (algebraic
    finite-ladder phason resolution vs. periodic shift invariance) vs. Type Pi
    (transcendental prime sum approaching -zeta'(2)/zeta(2) in ln R, or
    +zeta'(2)/zeta(2) in ln G).
    """
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    with localcontext() as ctx:
        ctx.prec = prec
        per_prime = []
        partial_sum_ln_R = Decimal(0)
        partial_sum_ln_G = Decimal(0)
        for p in primes:
            pd = Decimal(p)
            slope_ln_R = pd.ln() / Decimal(p * p - 1)
            slope_ln_G = -slope_ln_R
            # Also verify central FD on R_{p,r}^{(inf)} = 1/(1 - p^{-r/(r-1)})
            # and G_{p,r}^{(inf)} = 1 - p^{-r/(r-1)}
            h = Decimal("1e-12")

            def ln_R(r_val: Decimal) -> Decimal:
                rstar = r_val / (r_val - Decimal(1))
                return -(Decimal(1) - pd ** (-rstar)).ln()

            def ln_G(r_val: Decimal) -> Decimal:
                rstar = r_val / (r_val - Decimal(1))
                return (Decimal(1) - pd ** (-rstar)).ln()

            fd_slope_R = (ln_R(Decimal(2) + h) - ln_R(Decimal(2) - h)) / (Decimal(2) * h)
            fd_slope_G = (ln_G(Decimal(2) + h) - ln_G(Decimal(2) - h)) / (Decimal(2) * h)
            partial_sum_ln_R += slope_ln_R
            partial_sum_ln_G += slope_ln_G
            per_prime.append(
                {
                    "p": p,
                    "d_r_ln_R_inf_at_2": float(slope_ln_R),
                    "d_r_ln_G_inf_at_2": float(slope_ln_G),
                    "fd_err": float(max(abs(slope_ln_R - fd_slope_R), abs(slope_ln_G - fd_slope_G))),
                }
            )
    return {
        "primes_evaluated": primes,
        "per_prime": per_prime,
        "partial_prime_sum_d_r_ln_R_neg_zeta_prime_over_zeta_2": float(partial_sum_ln_R),
        "partial_prime_sum_d_r_ln_G_pos_zeta_prime_over_zeta_2": float(partial_sum_ln_G),
        "partial_prime_sum_neg_zeta_prime_over_zeta_2": float(partial_sum_ln_R),
        "max_fd_err": max(x["fd_err"] for x in per_prime),
        "sign_d_r_ln_R_at_2": "positive",
        "sign_d_r_ln_G_at_2": "negative",
    }


def run_kg_c3() -> dict[str, Any]:
    # 1. Exact-Fraction Fricke-Vogt trace map n = 0..20
    fv_fib_1 = _fricke_vogt_check(Fraction(1), Fraction(-1), Fraction(1, 2), steps=20)
    fv_fib_2 = _fricke_vogt_check(Fraction(3, 2), Fraction(-1, 3), Fraction(5, 7), steps=20)
    fv_periodic = _fricke_vogt_check(Fraction(1), Fraction(1), Fraction(1, 2), steps=20)
    fv_ok = (
        fv_fib_1["sl2_det_all_one"]
        and fv_fib_1["trace_map_recursion_exact"]
        and fv_fib_1["conserved_all_steps"]
        and fv_fib_1["expected_I"] == "4/1"
        and fv_fib_2["sl2_det_all_one"]
        and fv_fib_2["trace_map_recursion_exact"]
        and fv_fib_2["conserved_all_steps"]
        and fv_periodic["conserved_all_steps"]
        and fv_periodic["expected_I"] == "0/1"
    )

    # 2. Fibonacci/Sturmian quasicrystal 2-rail resistor ladder across phason shifts c_perp
    with localcontext() as ctx:
        ctx.prec = 80
        phi_inv = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
    cond2 = {0: Fraction(3), 1: Fraction(1)}
    c_perp_values = ["0.01", "0.15", "0.37", "0.62", "0.88"]
    fib_phason_probes = []
    for cp in c_perp_values:
        w = _sturmian_word(13, phi_inv, Decimal(cp))
        probe = _probe_ladder_w1r(w, cond2)
        probe["c_perp"] = cp
        fib_phason_probes.append(probe)

    # Note Law-2 mirror symmetry check: c_perp=0.37 vs c_perp=0.62 are exact reversals
    w_037 = fib_phason_probes[2]["word"]
    w_062 = fib_phason_probes[3]["word"]
    mirror_pair_exact = w_037 == w_062[::-1]
    mirror_slope_diff = abs(
        fib_phason_probes[2]["d_r_Lambda_r_at_2_envelope"]
        - fib_phason_probes[3]["d_r_Lambda_r_at_2_envelope"]
    )

    # Single interior phason flip AB -> BA preserving exact multiset (N_A=8, N_B=5) AND G_2=1
    w0 = _sturmian_word(13, phi_inv, Decimal("0.01"))
    flip_pos = next(
        i for i in range(2, len(w0) - 2) if w0[i] == 1 and w0[i + 1] == 0
    )
    w1 = list(w0)
    w1[flip_pos], w1[flip_pos + 1] = 0, 1
    probe_before_flip = _probe_ladder_w1r(w0, cond2)
    probe_after_flip = _probe_ladder_w1r(w1, cond2)
    single_flip_delta = abs(
        probe_after_flip["d_r_Lambda_r_at_2_envelope"]
        - probe_before_flip["d_r_Lambda_r_at_2_envelope"]
    )

    # 3. Cubic Pisot quasicrystal ladders: Tribonacci & Plastic phason flips
    cond3 = {0: Fraction(1), 1: Fraction(2), 2: Fraction(4)}
    trib_full = _substitution_word({0: [0, 1], 1: [0, 2], 2: [0]}, [0], 24)
    trib_w0 = trib_full[:13]
    trib_w1 = trib_full[2:15]  # shifted cut-and-project window
    trib_p0 = _probe_ladder_w1r(trib_w0, cond3)
    trib_p1 = _probe_ladder_w1r(trib_w1, cond3)
    trib_delta = abs(
        trib_p1["d_r_Lambda_r_at_2_envelope"] - trib_p0["d_r_Lambda_r_at_2_envelope"]
    )

    plast_full = _substitution_word({0: [1], 1: [2], 2: [0, 1]}, [0], 28)
    plast_w0 = plast_full[5:18]
    plast_w1 = plast_full[8:21]
    plast_p0 = _probe_ladder_w1r(plast_w0, cond3)
    plast_p1 = _probe_ladder_w1r(plast_w1, cond3)
    plast_delta = abs(
        plast_p1["d_r_Lambda_r_at_2_envelope"] - plast_p0["d_r_Lambda_r_at_2_envelope"]
    )

    # 4. R5 Control: Periodic crystal ladder under lattice-period translation (must be identically 0)
    w_per_0 = [1, 0] * 6
    w_per_shift = w_per_0[2:] + w_per_0[:2]
    per_p0 = _probe_ladder_w1r(w_per_0, cond2)
    per_p1 = _probe_ladder_w1r(w_per_shift, cond2)
    periodic_shift_delta = abs(
        per_p1["d_r_Lambda_r_at_2_envelope"] - per_p0["d_r_Lambda_r_at_2_envelope"]
    )
    periodic_fd_delta = abs(
        per_p1["d_r_Lambda_r_at_2_newton_fd"] - per_p0["d_r_Lambda_r_at_2_newton_fd"]
    )

    # 5. Bruhat-Tits W2 comparison
    bt_ref = _bruhat_tits_w2_reference(prec=80)

    all_probes = fib_phason_probes + [
        probe_before_flip,
        probe_after_flip,
        trib_p0,
        trib_p1,
        plast_p0,
        plast_p1,
        per_p0,
        per_p1,
    ]
    max_fd_err = max(p["fd_vs_envelope_abs_err"] for p in all_probes)
    max_kres = max(p["newton_max_kres"] for p in all_probes)
    distinct_fib_slopes = len(
        {round(p["d_r_Lambda_r_at_2_envelope"], 9) for p in fib_phason_probes}
    )

    phason_detected = (
        single_flip_delta > 1e-4
        and distinct_fib_slopes >= 4
        and trib_delta > 1e-4
        and plast_delta > 1e-4
        and max_fd_err < 1e-20
        and max_kres < 1e-60
    )
    periodic_null_ok = periodic_shift_delta == 0.0 and periodic_fd_delta == 0.0
    all_ladders_ln_G_neg = all(p["d_r_Lambda_r_at_2_envelope"] < 0.0 for p in all_probes)
    all_ladders_ln_R_pos = all(-p["d_r_Lambda_r_at_2_envelope"] > 0.0 for p in all_probes)
    bt_all_ln_R_pos = all(x["d_r_ln_R_inf_at_2"] > 0.0 for x in bt_ref["per_prime"])
    bt_all_ln_G_neg = all(x["d_r_ln_G_inf_at_2"] < 0.0 for x in bt_ref["per_prime"])
    like_for_like_sign_parity = (
        all_ladders_ln_G_neg
        and all_ladders_ln_R_pos
        and bt_all_ln_R_pos
        and bt_all_ln_G_neg
    )
    bt_ref["ladder_sign_d_r_ln_R_at_2"] = "positive" if all_ladders_ln_R_pos else "non-positive"
    bt_ref["ladder_sign_d_r_ln_G_at_2"] = "negative" if all_ladders_ln_G_neg else "non-negative"
    bt_ref["like_for_like_sign_parity_with_ladders"] = like_for_like_sign_parity
    bt_ref["ladder_d_r_ln_R_at_2_range"] = [
        min(-p["d_r_Lambda_r_at_2_envelope"] for p in all_probes),
        max(-p["d_r_Lambda_r_at_2_envelope"] for p in all_probes),
    ]
    bt_ref["ladder_d_r_ln_G_at_2_range"] = [
        min(p["d_r_Lambda_r_at_2_envelope"] for p in all_probes),
        max(p["d_r_Lambda_r_at_2_envelope"] for p in all_probes),
    ]
    bt_ok = (
        bt_ref["max_fd_err"] < 1e-20
        and bt_ref["partial_prime_sum_neg_zeta_prime_over_zeta_2"] > 0.5
        and like_for_like_sign_parity
    )

    passed = fv_ok and phason_detected and periodic_null_ok and bt_ok
    return {
        "gate": "KG_C3",
        "passed": passed,
        "fricke_vogt": {
            "passed": fv_ok,
            "fibonacci_vA1_vBm1": fv_fib_1,
            "fibonacci_rational_generic": fv_fib_2,
            "periodic_null_I0": fv_periodic,
        },
        "quasicrystal_w1r_phason_tomography": {
            "phason_detected": phason_detected,
            "fibonacci_distinct_slopes_among_5_shifts": distinct_fib_slopes,
            "fibonacci_phason_probes": fib_phason_probes,
            "law2_mirror_symmetry_pair": {
                "c_perp_a": "0.37",
                "c_perp_b": "0.62",
                "words_exact_reversals": mirror_pair_exact,
                "slope_diff": mirror_slope_diff,
            },
            "single_interior_phason_flip": {
                "flip_index": flip_pos,
                "before": probe_before_flip,
                "after": probe_after_flip,
                "abs_delta_slope": single_flip_delta,
            },
            "tribonacci_window_shift": {
                "before": trib_p0,
                "after": trib_p1,
                "abs_delta_slope": trib_delta,
            },
            "plastic_window_shift": {
                "before": plast_p0,
                "after": plast_p1,
                "abs_delta_slope": plast_delta,
            },
            "max_fd_vs_envelope_err": max_fd_err,
            "max_newton_kres": max_kres,
        },
        "r5_periodic_crystal_control": {
            "passed": periodic_null_ok,
            "unshifted": per_p0,
            "lattice_shifted": per_p1,
            "envelope_delta": periodic_shift_delta,
            "newton_fd_delta": periodic_fd_delta,
        },
        "bruhat_tits_w2_comparison": bt_ref,
    }


# =============================================================================
# KG_C4: Painleve I Exact-Q Resurgence, Stokes Period Lock & Riccati R5 Control
# =============================================================================


def _neville_richardson(seq: list[Decimal], order: int, prec: int = 100) -> Decimal:
    if len(seq) < order + 1:
        raise ValueError("Sequence too short for Richardson order")
    with localcontext() as ctx:
        ctx.prec = prec
        vals = list(seq[-(order + 1) :])
        n0 = len(seq) - (order + 1)
        # seq[i] corresponds to index i + 1 (1-based)
        xs = [Decimal(n0 + i + 1) for i in range(order + 1)]
        for k in range(1, order + 1):
            nxt: list[Decimal] = []
            for i in range(len(vals) - 1):
                hi = Decimal(1) / xs[i]
                hik = Decimal(1) / xs[i + k]
                nxt.append((hi * vals[i + 1] - hik * vals[i]) / (hi - hik))
            vals = nxt
        return vals[0]


def _solve_and_verify_euler_family_transseries(
    lam: Fraction, K: int = 7, M: int = 10
) -> dict[str, Any]:
    """
    Solve the multi-instanton transseries directly from the ODE operator
        N_lam[Y] = x^2 Y'(x) + Y(x) + lam * Y(x)^2 - x = 0
    for Y(x) = y^(0)(x) + sum_{k=1}^K zeta^k y^(k)(x), where
    zeta = sigma * x^{-2*lam} * exp(+1/x) obeys x^2 d/dx (zeta^k) = (-k - 2*lam*k*x) * zeta^k.

    - At lam = 0 (linear Euler ODE x^2 y' + y = x), the operator computes zero
      cross-sector nonlinear forcing for every k = 2..K and every power x^0..x^M.
    - At lam = 1 (nonlinear Euler-Riccati non-vacuity control on the SAME solver),
      the operator produces strictly nonzero forcing and d_k = 1/1 for k = 2..K.
    """
    # Sector k = 0: [x^m](x^2 y0' + y0 + lam * y0^2) = [x^m](x)
    y0 = [Fraction(0)] * (M + 2)
    for m in range(1, M + 2):
        rhs = Fraction(1) if m == 1 else Fraction(0)
        deriv_m = Fraction(m - 1) * y0[m - 1]
        quad_m = lam * sum(y0[s] * y0[m - s] for s in range(1, m))
        y0[m] = rhs - deriv_m - quad_m

    # Sector k = 1: x^2 (y1)' + 2*lam*(y0 - x)*y1 = 0, normalized y^(1)(0) = 1
    y1 = [Fraction(0)] * (M + 1)
    y1[0] = Fraction(1)
    for m in range(1, M + 1):
        y1[m] = (
            -Fraction(2)
            * lam
            * sum(y0[s] * y1[m + 1 - s] for s in range(2, m + 2))
            / Fraction(m)
        )

    y_sec: dict[int, list[Fraction]] = {0: y0[: M + 1], 1: y1}
    forcings: dict[int, list[Fraction]] = {}
    for k in range(2, K + 1):
        fk = [Fraction(0)] * (M + 1)
        for j in range(1, k):
            for m in range(M + 1):
                fk[m] += lam * sum(
                    y_sec[j][s] * y_sec[k - j][m - s] for s in range(m + 1)
                )
        forcings[k] = fk
        yk = [Fraction(0)] * (M + 1)
        for m in range(M + 1):
            deriv_m = Fraction(m - 1) * yk[m - 1] if m >= 1 else Fraction(0)
            cross_m = Fraction(2) * lam * (
                sum(y0[s] * yk[m - s] for s in range(1, m + 1))
                - (Fraction(k) * yk[m - 1] if m >= 1 else Fraction(0))
            )
            yk[m] = -(fk[m] + deriv_m + cross_m) / Fraction(1 - k)
        y_sec[k] = yk

    # Independent direct verification of the full ODE operator residual
    # [zeta^k x^m](x^2 Y' + Y + lam * Y^2 - x) across all k = 0..K, m = 0..M
    max_ode_res = Fraction(0)
    for k in range(0, K + 1):
        yk = y_sec[k]
        for m in range(M + 1):
            t_deriv = -Fraction(k) * yk[m]
            if m >= 1:
                t_deriv += (Fraction(m - 1) - Fraction(2) * lam * Fraction(k)) * yk[m - 1]
            t_lin = yk[m]
            t_quad = lam * sum(
                sum(y_sec[j][s] * y_sec[k - j][m - s] for s in range(m + 1))
                for j in range(0, k + 1)
            )
            t_rhs = Fraction(1) if (k == 0 and m == 1) else Fraction(0)
            res = abs(t_deriv + t_lin + t_quad - t_rhs)
            if res > max_ode_res:
                max_ode_res = res

    max_forcing = max(abs(x) for fk in forcings.values() for x in fk)
    d_k_2_to_K = [y_sec[k][0] for k in range(2, K + 1)]
    return {
        "lambda": lam,
        "K": K,
        "M": M,
        "max_full_ode_residual": max_ode_res,
        "max_forcing_norm_k2_to_K": max_forcing,
        "d_k_2_to_K": d_k_2_to_K,
    }


def _solve_airy_riccati_transseries_and_cole_hopf(
    r_direct_riccati: list[Fraction],
    c_airy: list[Fraction],
    K: int = 7,
    M: int = 12,
) -> dict[str, Any]:
    """
    Substitute the full multi-instanton transseries
        y(z) = z^{1/2} sum_{k=0}^K zeta^k sum_{m=0}^M y^(k)_m z^{-3m/2},
        zeta = sigma * exp((4/3) z^{3/2})  (zeta' = 2 z^{1/2} zeta)
    directly into the nonlinear Airy-Riccati ODE y'(z) + y(z)^2 = z (with y^(0) = -r),
    verify zero full-ODE residual across all (k, m), and then apply the exact
    Cole-Hopf inverse map psi'(z) = y(z) psi(z) (psi = psi_- sum_{k=0}^K zeta^k phi^(k)(z)).
    Under Cole-Hopf linearization, phi^(1) matches psi_+/psi_- identically across all m=0..M
    and ALL higher-instanton wave-function sectors phi^(k)_m (k=2..K, m=0..M) collapse to 0/1.
    """
    y_ar: dict[int, list[Fraction]] = {0: [-r_direct_riccati[m] for m in range(M + 1)]}
    # k = 1: normalized by Wronskian W(psi_-, psi_+) = 2 => y^(1)_0 = 2
    y1 = [Fraction(0)] * (M + 1)
    y1[0] = Fraction(2)
    for m in range(1, M + 1):
        y1[m] = -Fraction(4, 3 * m) * sum(
            r_direct_riccati[s] * y1[m + 1 - s] for s in range(2, m + 2)
        )
    y_ar[1] = y1

    for k in range(2, K + 1):
        yk = [Fraction(0)] * (M + 1)
        for m in range(M + 1):
            deriv_m = Fraction(4 - 3 * m, 2) * yk[m - 1] if m >= 1 else Fraction(0)
            lin_r = Fraction(2) * sum(
                r_direct_riccati[s] * yk[m - s] for s in range(1, m + 1)
            )
            quad = sum(
                sum(y_ar[j][s] * y_ar[k - j][m - s] for s in range(m + 1))
                for j in range(1, k)
            )
            yk[m] = (-deriv_m + lin_r - quad) / Fraction(2 * (k - 1))
        y_ar[k] = yk

    # Independent verification of full Airy-Riccati ODE residual [zeta^k z^{1 - 3m/2}](y' + y^2 - z)
    max_riccati_ode_res = Fraction(0)
    for k in range(0, K + 1):
        yk = y_ar[k]
        # Note: for k=1, m=0..M-1 is fully constrained by r[0..M]; check m=0..M for k!=1 and m=0..M-1 for k=1
        m_lim = M if k != 1 else M - 1
        for m in range(m_lim + 1):
            t_exp_deriv = Fraction(2 * k) * yk[m]
            t_pow_deriv = Fraction(4 - 3 * m, 2) * yk[m - 1] if m >= 1 else Fraction(0)
            t_quad = sum(
                sum(y_ar[j][s] * y_ar[k - j][m - s] for s in range(m + 1))
                for j in range(0, k + 1)
            )
            t_rhs = Fraction(1) if (k == 0 and m == 0) else Fraction(0)
            res = abs(t_exp_deriv + t_pow_deriv + t_quad - t_rhs)
            if res > max_riccati_ode_res:
                max_riccati_ode_res = res

    # Exact Cole-Hopf inverse ODE: 2*k*phi^(k)_m - (3(m-1)/2)*phi^(k)_{m-1} = sum_{j=1}^k (y^(j) * phi^(k-j))_m
    phi_ch: dict[int, list[Fraction]] = {0: [Fraction(1)] + [Fraction(0)] * M}
    for k in range(1, K + 1):
        pk = [Fraction(0)] * (M + 1)
        for m in range(M + 1):
            deriv_m = -Fraction(3 * (m - 1), 2) * pk[m - 1] if m >= 1 else Fraction(0)
            rhs = sum(
                sum(y_ar[j][s] * phi_ch[k - j][m - s] for s in range(m + 1))
                for j in range(1, k + 1)
            )
            pk[m] = (rhs - deriv_m) / Fraction(2 * k)
        phi_ch[k] = pk

    # Compare phi_ch[1] against the direct linear Airy ratio psi_+/psi_- = (sum (-1)^m c_m z^{-3m/2})/(sum c_m z^{-3m/2})
    ratio_psi_plus_over_minus = [Fraction(0)] * (M + 1)
    for m in range(M + 1):
        num = ((-1) ** m) * c_airy[m]
        ratio_psi_plus_over_minus[m] = num - sum(
            ratio_psi_plus_over_minus[s] * c_airy[m - s] for s in range(m)
        )
    phi1_matches_linear_airy_ratio = phi_ch[1] == ratio_psi_plus_over_minus
    max_phi_higher_inst = max(
        abs(x) for k in range(2, K + 1) for x in phi_ch[k]
    )
    phi_leading_k2_to_K = [phi_ch[k][0] for k in range(2, K + 1)]
    d_riccati_1_to_K = [y_ar[k][0] for k in range(1, K + 1)]
    hankel2_riccati = [
        d_riccati_1_to_K[i] * d_riccati_1_to_K[i + 2] - d_riccati_1_to_K[i + 1] ** 2
        for i in range(len(d_riccati_1_to_K) - 2)
    ]
    return {
        "K": K,
        "M": M,
        "max_riccati_transseries_ode_residual": max_riccati_ode_res,
        "cole_hopf_phi1_matches_linear_airy_ratio": phi1_matches_linear_airy_ratio,
        "cole_hopf_max_abs_phi_k2_to_K_all_orders": max_phi_higher_inst,
        "cole_hopf_leading_phi_k2_to_K": phi_leading_k2_to_K,
        "riccati_leading_d_k_1_to_K": d_riccati_1_to_K,
        "riccati_hankel2_commutator_defect": hankel2_riccati,
    }


def run_kg_c4() -> dict[str, Any]:
    prec = 105
    N = 65
    # 1. Exact Fraction recursion for Painleve I: u^2 - (1/6) u'' = z
    # u(z) ~ z^{1/2} sum_{n=0}^inf u_n z^{-5n/2}, u_0 = 1
    u = [Fraction(0)] * (N + 1)
    u[0] = Fraction(1)
    for n in range(1, N + 1):
        lin = Fraction(25 * (n - 1) ** 2 - 1, 48) * u[n - 1]
        quad = sum(u[k] * u[n - k] for k in range(1, n))
        u[n] = lin - Fraction(1, 2) * quad

    # Verify exact first 5 canonical terms
    expected_u0_to_u4 = [
        Fraction(1, 1),
        Fraction(-1, 48),
        Fraction(-49, 4608),
        Fraction(-1225, 55296),
        Fraction(-4412401, 42467328),
    ]
    if u[:5] != expected_u0_to_u4:
        raise ValueError(f"Painleve I recursion mismatch: {u[:5]}")

    # 2. Exact rational WKB 1-instanton recursion b_m = u_m^(1) * A^m
    b_wkb = [Fraction(0)] * 10
    b_wkb[0] = Fraction(1)
    c192 = Fraction(192, 25)
    for m in range(1, 10):
        rhs = Fraction(2) * sum(
            u[j] * (c192**j) * b_wkb[m + 1 - 2 * j]
            for j in range(1, (m + 1) // 2 + 1)
        )
        extra = Fraction((10 * (m - 1) + 1) * (10 * (m - 1) + 9), 50) * b_wkb[m - 1]
        b_wkb[m] = (rhs - extra) / Fraction(4 * m)

    # 3. Exact rational non-Abelian multi-instanton leading amplitudes d_k (k=1..7)
    # Forced by quadratic coupling -(u^(1) + ...)^2:
    # d_1 = 1, d_k = (1 / (2(k^2 - 1))) * sum_{j=1}^{k-1} d_j d_{k-j}
    d_inst = [Fraction(0)] * 8
    d_inst[1] = Fraction(1)
    for k in range(2, 8):
        d_inst[k] = sum(d_inst[j] * d_inst[k - j] for j in range(1, k)) / Fraction(
            2 * (k * k - 1)
        )
    all_higher_inst_nonzero = all(d_inst[k] > 0 for k in range(2, 8))
    painleve_i_hankel2 = [
        d_inst[k] * d_inst[k + 2] - d_inst[k + 1] ** 2 for k in range(1, 6)
    ]
    painleve_i_hankel2_all_nonzero = all(h != 0 for h in painleve_i_hankel2)

    # 4. High-order Neville-Richardson Stokes constant extraction from u_n
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _pi_dec(prec)
        sqrt_pi = pi_d.sqrt()
        sqrt3 = Decimal(3).sqrt()
        A = Decimal(8) * sqrt3 / Decimal(5)
        A2 = A * A

        ratios: list[Decimal] = []
        g_cur = sqrt_pi / Decimal(2)  # Gamma(3/2)
        A_pow = A * A.sqrt()          # A^{3/2}
        for n in range(1, N + 1):
            if n > 1:
                g_cur *= Decimal((4 * n - 3) * (4 * n - 5)) / Decimal(4)
                A_pow *= A2
            ratios.append(_frac_to_dec(u[n]) * A_pow / g_cur)

        C_est = _neville_richardson(ratios, order=20, prec=prec)
        C_exact = -(sqrt3.sqrt()) / (Decimal(2) * pi_d * sqrt_pi)
        C_rel_err = abs(C_est - C_exact) / abs(C_exact)

        # GIKM/Marino normalization: S1_gikm = -i * pi * C_lim => S1_gikm^2 * pi = -sqrt(3)/4
        S1_gikm_sq_pi_est = -((pi_d * C_est) ** 2) * pi_d
        S1_gikm_sq_pi_exact = -sqrt3 / Decimal(4)
        S1_gikm_sq_pi_err = abs(S1_gikm_sq_pi_est - S1_gikm_sq_pi_exact)

        # Canonical Borel-A period normalization: S1_borel = sqrt(A/2) * S1_gikm = -i * sqrt(3/(5*pi))
        # => S1_borel^2 * pi = -3/5 exact in Q!
        S1_borel_sq_pi_est = -(A / Decimal(2)) * ((pi_d * C_est) ** 2) * pi_d
        S1_borel_sq_pi_exact = Decimal(-3) / Decimal(5)
        S1_borel_sq_pi_err = abs(S1_borel_sq_pi_est - S1_borel_sq_pi_exact)

        # Independent extraction of subleading 1-instanton b_1 = u_1^(1) * A = -1/8 from u_n alone
        sub_seq = [
            (ratios[n - 1] / C_est - Decimal(1)) * (Decimal(2 * n) - Decimal("1.5"))
            for n in range(1, N + 1)
        ]
        b1_est = _neville_richardson(sub_seq, order=18, prec=prec)
        b1_exact = _frac_to_dec(b_wkb[1])  # -1/8
        b1_err = abs(b1_est - b1_exact)

        # 5. R5 Control: Airy-Riccati ODE y' + y^2 = z (quadratic yet Cole-Hopf linearizable!)
        # + Euler linear ODE x^2 y' + y = x
        N_ric = 45
        c_airy = [Fraction(1)]
        for n in range(1, N_ric + 1):
            c_airy.append(
                -Fraction((6 * n - 1) * (6 * n - 5), 48 * n) * c_airy[-1]
            )
        p_airy = [c_airy[0]]
        for n in range(1, N_ric + 1):
            p_airy.append(c_airy[n] + Fraction(6 * (n - 1) + 1, 4) * c_airy[n - 1])
        r_from_linear = [Fraction(0)] * (N_ric + 1)
        for n in range(N_ric + 1):
            r_from_linear[n] = p_airy[n] - sum(
                r_from_linear[k] * c_airy[n - k] for k in range(n)
            )
        r_direct_riccati = [Fraction(0)] * (N_ric + 1)
        r_direct_riccati[0] = Fraction(1)
        for n in range(1, N_ric + 1):
            r_direct_riccati[n] = (
                -Fraction(3 * n - 4, 4) * r_direct_riccati[n - 1]
                - Fraction(1, 2)
                * sum(r_direct_riccati[k] * r_direct_riccati[n - k] for k in range(1, n))
            )
        cole_hopf_exact_match = r_from_linear == r_direct_riccati

        # Run the SAME Richardson extractor on Airy linear series c_airy -> 1/(2*pi)
        airy_ratios: list[Decimal] = []
        fac = Decimal(1)
        a43 = Decimal(4) / Decimal(3)
        a43_p = a43
        for n in range(1, N_ric + 1):
            if n > 1:
                fac *= Decimal(n - 1)
                a43_p *= a43
            sgn = Decimal(-1) if (n % 2 == 1) else Decimal(1)
            airy_ratios.append(sgn * _frac_to_dec(c_airy[n]) * a43_p / fac)
        airy_C_est = _neville_richardson(airy_ratios, order=15, prec=prec)
        airy_C_exact = Decimal(1) / (Decimal(2) * pi_d)
        airy_C_err = abs(airy_C_est - airy_C_exact)

        # Genuine multi-instanton Airy-Riccati transseries + exact Cole-Hopf collapse
        airy_ts = _solve_airy_riccati_transseries_and_cole_hopf(
            r_direct_riccati, c_airy, K=7, M=12
        )
        airy_cole_hopf_collapse_ok = (
            airy_ts["max_riccati_transseries_ode_residual"] == Fraction(0)
            and airy_ts["cole_hopf_phi1_matches_linear_airy_ratio"]
            and airy_ts["cole_hopf_max_abs_phi_k2_to_K_all_orders"] == Fraction(0)
            and all(h == Fraction(0) for h in airy_ts["riccati_hankel2_commutator_defect"])
        )

        # Genuine ODE-derived Euler linear series x^2 y'(x) + y(x) = x:
        # y(x) = sum_{n>=1} c_n x^n => [x^n](x^2 y' + y - x) = (n-1)*c_{n-1} + c_n - delta_{n,1} = 0
        # => c_1 = 1, c_{n+1} = -n * c_n (derived from ODE differentiation, zero hardcoded factorials)
        N_euler = 40
        euler_c = [Fraction(0)] * (N_euler + 1)
        for n in range(1, N_euler + 1):
            rhs_e = Fraction(1) if n == 1 else Fraction(0)
            euler_c[n] = rhs_e - Fraction(n - 1) * euler_c[n - 1]
        euler_ode_res_max = max(
            abs(
                Fraction(n - 1) * euler_c[n - 1]
                + euler_c[n]
                - (Fraction(1) if n == 1 else Fraction(0))
            )
            for n in range(1, N_euler + 1)
        )
        # Borel transform B[y](xi) = sum_{m=0}^{N_euler-1} (c_{m+1} / m!) xi^m from ODE-derived c_n
        euler_borel: list[Fraction] = []
        fac_int = 1
        for m in range(N_euler):
            if m > 0:
                fac_int *= m
            euler_borel.append(euler_c[m + 1] / Fraction(fac_int))
        # Exact [0/1] Pade approximant P_0 / (1 + q_1 * xi) from ODE-derived b_0, b_1
        pade_P0 = euler_borel[0]
        pade_q1 = -euler_borel[1] / euler_borel[0]
        euler_pade_pole = -Fraction(1) / pade_q1
        euler_pade_residue = pade_P0 / pade_q1
        euler_pade_res_max = max(
            abs(euler_borel[m] + pade_q1 * euler_borel[m - 1])
            for m in range(1, N_euler)
        )
        # Kronecker Hankel rank-1 criterion: H_1(m) != 0 and H_2(m) == 0 for all m
        euler_hankel1_all_nonzero = all(euler_borel[m] != 0 for m in range(N_euler))
        euler_hankel2_max = max(
            abs(euler_borel[m] * euler_borel[m + 2] - euler_borel[m + 1] ** 2)
            for m in range(N_euler - 2)
        )
        # Independent Neville-Richardson extraction from ODE-derived Domb-Sykes ratios
        # c_{n+1} / (n * c_n) -> 1 / xi_0 = -1 and (-xi_est)^m * c_{m+1} / m! -> residue = 1
        euler_ds_ratios = [
            _frac_to_dec(euler_c[n + 1] / (Fraction(n) * euler_c[n]))
            for n in range(1, N_euler)
        ]
        euler_inv_pole_est = _neville_richardson(euler_ds_ratios, order=12, prec=prec)
        euler_rich_pole_est = Decimal(1) / euler_inv_pole_est
        euler_rich_pole_err = abs(euler_rich_pole_est - Decimal(-1))
        # For a simple pole B[y](xi) ~ R / (xi - xi_0) = (-R/xi_0) sum (xi/xi_0)^m,
        # b_m = (-R/xi_0) * xi_0^{-m} => R = -xi_0 * xi_0^m * b_m
        euler_res_seq = [
            (-euler_rich_pole_est)
            * (euler_rich_pole_est**m)
            * _frac_to_dec(euler_borel[m])
            for m in range(1, N_euler)
        ]
        euler_rich_residue_est = _neville_richardson(euler_res_seq, order=12, prec=prec)
        euler_rich_residue_err = abs(euler_rich_residue_est - Decimal(1))

        # Direct transseries substitution into N_lam[Y] = x^2 Y' + Y + lam Y^2 - x
        # at lam = 0 (linear Euler ODE) and lam = 1 (nonlinear Euler-Riccati non-vacuity check)
        euler_ts_linear = _solve_and_verify_euler_family_transseries(
            Fraction(0), K=7, M=10
        )
        euler_ts_nonlin_probe = _solve_and_verify_euler_family_transseries(
            Fraction(1), K=7, M=10
        )

        euler_single_pole_and_zero_forcing_ok = (
            euler_ode_res_max == Fraction(0)
            and euler_pade_pole == Fraction(-1)
            and euler_pade_residue == Fraction(1)
            and euler_pade_res_max == Fraction(0)
            and euler_hankel1_all_nonzero
            and euler_hankel2_max == Fraction(0)
            and euler_rich_pole_err < Decimal("1e-25")
            and euler_rich_residue_err < Decimal("1e-25")
            and euler_ts_linear["max_full_ode_residual"] == Fraction(0)
            and euler_ts_linear["max_forcing_norm_k2_to_K"] == Fraction(0)
            and all(dk == Fraction(0) for dk in euler_ts_linear["d_k_2_to_K"])
            and euler_ts_nonlin_probe["max_full_ode_residual"] == Fraction(0)
            and euler_ts_nonlin_probe["max_forcing_norm_k2_to_K"] > Fraction(0)
            and all(dk > Fraction(0) for dk in euler_ts_nonlin_probe["d_k_2_to_K"])
        )

    stokes_lock_ok = (
        C_rel_err < Decimal("1e-18")
        and S1_borel_sq_pi_err < Decimal("1e-18")
        and S1_gikm_sq_pi_err < Decimal("1e-18")
        and b1_err < Decimal("1e-15")
        and b_wkb[1] == Fraction(-1, 8)
        and all_higher_inst_nonzero
        and painleve_i_hankel2_all_nonzero
    )
    riccati_r5_ok = (
        cole_hopf_exact_match
        and airy_C_err < Decimal("1e-20")
        and airy_cole_hopf_collapse_ok
        and euler_single_pole_and_zero_forcing_ok
    )
    passed = stokes_lock_ok and riccati_r5_ok

    return {
        "gate": "KG_C4",
        "passed": passed,
        "order_N": N,
        "instanton_action_formula": "8*sqrt(3)/5",
        "first_5_exact_u_n": [_frac_to_str(x) for x in u[:5]],
        "u_65_num_digits": len(str(abs(u[N].numerator))),
        "u_65_den_digits": len(str(u[N].denominator)),
        "leading_asymptotic_C_lim": {
            "estimated": str(C_est)[:34],
            "exact": str(C_exact)[:34],
            "rel_err": float(C_rel_err),
        },
        "stokes_period_lock_borel": {
            "formula": "S1_borel^2 * pi = -3/5",
            "estimated": str(S1_borel_sq_pi_est)[:34],
            "exact": "-0.6",
            "abs_err": float(S1_borel_sq_pi_err),
        },
        "stokes_period_lock_gikm": {
            "formula": "S1_gikm^2 * pi = -sqrt(3)/4",
            "estimated": str(S1_gikm_sq_pi_est)[:34],
            "exact": str(S1_gikm_sq_pi_exact)[:34],
            "abs_err": float(S1_gikm_sq_pi_err),
        },
        "subleading_1instanton_b1": {
            "exact_wkb_fraction": _frac_to_str(b_wkb[1]),
            "wkb_first_5_b_k": [_frac_to_str(x) for x in b_wkb[:5]],
            "richardson_estimated": str(b1_est)[:30],
            "abs_err": float(b1_err),
        },
        "non_abelian_multi_instanton_tower": {
            "all_k2_to_k7_nonzero": all_higher_inst_nonzero,
            "leading_amplitudes_d_k_1_to_7": [_frac_to_str(x) for x in d_inst[1:]],
            "hankel2_commutator_defect_k1_to_5": [_frac_to_str(x) for x in painleve_i_hankel2],
            "hankel2_all_nonzero": painleve_i_hankel2_all_nonzero,
        },
        "r5_riccati_linearizable_control": {
            "passed": riccati_r5_ok,
            "airy_riccati_order": N_ric,
            "cole_hopf_exact_fraction_match_all_orders": cole_hopf_exact_match,
            "airy_riccati_first_6_r_n": [_frac_to_str(x) for x in r_direct_riccati[:6]],
            "airy_linear_first_5_c_n": [_frac_to_str(x) for x in c_airy[:5]],
            "airy_linear_C_est": str(airy_C_est)[:32],
            "airy_linear_C_exact_1_over_2pi": str(airy_C_exact)[:32],
            "airy_linear_C_abs_err": float(airy_C_err),
            "airy_riccati_transseries_cole_hopf": {
                "sectors_K": airy_ts["K"],
                "asymptotic_order_M": airy_ts["M"],
                "max_riccati_ode_residual": _frac_to_str(
                    airy_ts["max_riccati_transseries_ode_residual"]
                ),
                "cole_hopf_phi1_matches_linear_airy_ratio": airy_ts[
                    "cole_hopf_phi1_matches_linear_airy_ratio"
                ],
                "cole_hopf_max_abs_phi_k2_to_k7_all_orders": _frac_to_str(
                    airy_ts["cole_hopf_max_abs_phi_k2_to_K_all_orders"]
                ),
                "cole_hopf_leading_phi_k2_to_k7": [
                    _frac_to_str(x) for x in airy_ts["cole_hopf_leading_phi_k2_to_K"]
                ],
                "riccati_leading_d_k_1_to_7": [
                    _frac_to_str(x) for x in airy_ts["riccati_leading_d_k_1_to_K"]
                ],
                "riccati_hankel2_commutator_defect_k1_to_5": [
                    _frac_to_str(x) for x in airy_ts["riccati_hankel2_commutator_defect"]
                ],
                "collapse_verified": airy_cole_hopf_collapse_ok,
            },
            "euler_linear_ode_transseries_control": {
                "order_N": N_euler,
                "first_6_ode_derived_c_n": [_frac_to_str(x) for x in euler_c[1:7]],
                "ode_residual_max": _frac_to_str(euler_ode_res_max),
                "pade_0_1_pole_xi": _frac_to_str(euler_pade_pole),
                "pade_0_1_residue": _frac_to_str(euler_pade_residue),
                "pade_residual_max": _frac_to_str(euler_pade_res_max),
                "kronecker_hankel1_all_nonzero": euler_hankel1_all_nonzero,
                "kronecker_hankel2_max": _frac_to_str(euler_hankel2_max),
                "richardson_pole_est": str(euler_rich_pole_est)[:28],
                "richardson_pole_abs_err": float(euler_rich_pole_err),
                "richardson_residue_est": str(euler_rich_residue_est)[:28],
                "richardson_residue_abs_err": float(euler_rich_residue_err),
                "linear_lambda0_full_ode_residual_max": _frac_to_str(
                    euler_ts_linear["max_full_ode_residual"]
                ),
                "linear_lambda0_max_forcing_norm_k2_to_k7": _frac_to_str(
                    euler_ts_linear["max_forcing_norm_k2_to_K"]
                ),
                "linear_lambda0_d_k_2_to_7": [
                    _frac_to_str(x) for x in euler_ts_linear["d_k_2_to_K"]
                ],
                "nonvacuity_lambda1_full_ode_residual_max": _frac_to_str(
                    euler_ts_nonlin_probe["max_full_ode_residual"]
                ),
                "nonvacuity_lambda1_max_forcing_norm_k2_to_k7": _frac_to_str(
                    euler_ts_nonlin_probe["max_forcing_norm_k2_to_K"]
                ),
                "nonvacuity_lambda1_d_k_2_to_7": [
                    _frac_to_str(x) for x in euler_ts_nonlin_probe["d_k_2_to_K"]
                ],
                "verified": euler_single_pole_and_zero_forcing_ok,
            },
        },
    }


# =============================================================================
# KG_C5: Law-5 Anti-Smuggling Boundary (Type P vs. Type Pi) + Neural Cross-Arm Check
# =============================================================================


def run_kg_c5(kg_c2: dict[str, Any], kg_c3: dict[str, Any], kg_c4: dict[str, Any]) -> dict[str, Any]:
    # Quantitative classification of peer Arm D live M5/M6 top singular-value ratios
    # (reported on swarm board #5593 / #5598: M5 s1/s2 = 1.451, M6 s1/s2 = 1.263)
    with localcontext() as ctx:
        ctx.prec = 80
        m5_ratio = Decimal("1.451")
        m6_ratio = Decimal("1.263")
    m5_pdist = _power_int_dist_profile(m5_ratio, n_max=48, prec=80)
    m6_pdist = _power_int_dist_profile(m6_ratio, n_max=48, prec=80)
    neural_non_pisot_confirmed = (
        m5_pdist["mean_dist_25_to_48"] > 0.15
        and m6_pdist["mean_dist_25_to_48"] > 0.15
    )

    boundary_table = [
        {
            "regime": "Type P (Algebraic Contracting Window)",
            "witnesses": ["phi (deg 2)", "Tribonacci tau_3 (deg 3)", "Plastic rho (deg 3)"],
            "galois_condition": "All non-dominant conjugates |theta_j| < 1",
            "separation_radius": (
                f"Uniformly bounded away from 0: h >= c_Garsia > 0 "
                f"(min observed h_final = {kg_c2['min_pisot_h_final']:.6f})"
            ),
            "power_int_contraction": "Exponentially decays dist(theta^n, Z) -> 0",
            "transfer_invariant": "Exact rational Fricke-Vogt I in Q (0 drift across n=0..20)",
            "w1r_probe_signature": (
                f"Finite local phason flips resolved (d_r ln G_r|_2 = d_r Lambda_r|_2 < 0, "
                f"equivalently d_r ln R_r|_2 > 0; |Delta| in "
                f"[{kg_c3['quasicrystal_w1r_phason_tomography']['tribonacci_window_shift']['abs_delta_slope']:.2e}, "
                f"{kg_c3['quasicrystal_w1r_phason_tomography']['plastic_window_shift']['abs_delta_slope']:.2e}], "
                f"single flip {kg_c3['quasicrystal_w1r_phason_tomography']['single_interior_phason_flip']['abs_delta_slope']:.2e})"
            ),
        },
        {
            "regime": "Non-Pisot Continuous Bulk (Salem / Perron / Neural Weights)",
            "witnesses": ["Salem deg-4 (|s_3|=1)", "Perron deg-3 (|t_2|=1.861>1)", "M5/M6 s1/s2=1.451/1.263"],
            "galois_condition": "At least one conjugate |theta_j| >= 1 (or non-algebraic bulk)",
            "separation_radius": (
                f"Collapses with N (Perron h_final = "
                f"{kg_c2['models']['perron_non_pisot_deg3']['h_final']:.6e})"
            ),
            "power_int_contraction": "No contraction: mean tail dist(beta^n, Z) in [0.15, 0.35]",
            "transfer_invariant": "No uniform contracting-window Delone separation",
            "w1r_probe_signature": "Continuous-bulk crowding (Arm D M6 gap 1.71e-6 rad)",
        },
        {
            "regime": "Type Pi (Transcendental Period / Resurgent Stokes Ring)",
            "witnesses": ["beta = pi", "Bruhat-Tits prod_p R_{p,r} = zeta(r*)", "Painleve I S1^2 * pi = -3/5"],
            "galois_condition": "Transcendental over Q (no finite minimal polynomial)",
            "separation_radius": (
                f"Collapses rapidly with N (pi h_final = "
                f"{kg_c2['models']['pi_transcendental']['h_final']:.6e})"
            ),
            "power_int_contraction": "No contraction: mean tail dist(pi^n, Z) > 0.15",
            "transfer_invariant": (
                f"Multi-place Euler product zeta(r*) / non-Abelian Stokes lock "
                f"S1^2*pi = -3/5 (err {kg_c4['stokes_period_lock_borel']['abs_err']:.2e})"
            ),
            "w1r_probe_signature": (
                f"Exact analytical p-adic tree slope d_r ln R_(p,r)|_2 = +ln(p)/(p^2-1) > 0 "
                f"(equivalently d_r ln G_(p,r)|_2 = -ln(p)/(p^2-1) < 0, same sign as finite ladders); "
                f"prime sum approaches -zeta'(2)/zeta(2) in ln R "
                f"(10-prime partial sum {kg_c3['bruhat_tits_w2_comparison']['partial_prime_sum_neg_zeta_prime_over_zeta_2']:.6f})"
            ),
        },
    ]

    # Law-5 explicit anti-smuggling check: zero conflation of Type P and Type Pi
    strict_gap_ratio = (
        kg_c2["min_pisot_h_final"] / kg_c2["max_non_pisot_perron_pi_h_final"]
    )
    passed = (
        kg_c2["passed"]
        and kg_c3["passed"]
        and kg_c4["passed"]
        and neural_non_pisot_confirmed
        and strict_gap_ratio > 10.0
    )

    return {
        "gate": "KG_C5",
        "passed": passed,
        "law5_anti_smuggling_statement": (
            "Type P algebraic contracting-window invariants (finite Galois conjugates "
            "|theta_j|<1, uniform Garsia separation h>0, exact Q-valued Fricke-Vogt I) "
            "are strictly disjoint from Type Pi period/Stokes invariants (transcendental "
            "collapse h->0, multi-place Euler product zeta(r*), Painleve I non-Abelian "
            "Stokes lock S1^2*pi=-3/5). Neither can be smuggled into the other."
        ),
        "min_pisot_over_max_perron_pi_separation_ratio": strict_gap_ratio,
        "cross_arm_d_neural_spectrum_check": {
            "M5_s1_over_s2_1p451": m5_pdist,
            "M6_s1_over_s2_1p263": m6_pdist,
            "classified_as_non_pisot_bulk": neural_non_pisot_confirmed,
        },
        "boundary_classification_table": boundary_table,
    }


# =============================================================================
# KG_C6: Domain-Valid R5 Controls & Rational-Angle Chebyshev Control
# =============================================================================


def _cheb2_rat(n: int, u: Fraction) -> Fraction:
    if type(n) is not int or n < 0:
        raise ValueError(f"Expected non-negative int n, got {n!r}")
    if n == 0:
        return Fraction(2)
    if n == 1:
        return u
    t0, t1 = Fraction(2), u
    for _ in range(2, n + 1):
        t0, t1 = t1, u * t1 - t0
    return t1


def _check_in_script_r4_and_hygiene() -> dict[str, Any]:
    script_path = Path(__file__).resolve()
    tree = ast.parse(
        script_path.read_text(encoding="utf-8"), filename=str(script_path)
    )
    bare_assert_count = sum(
        1 for node in ast.walk(tree) if isinstance(node, ast.Assert)
    )
    shell_true_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            for kw in node.keywords:
                if kw.arg == "shell":
                    if not (
                        isinstance(kw.value, ast.Constant)
                        and kw.value.value is False
                    ):
                        shell_true_count += 1

    pyc_count = 0
    lake_present = False
    crlf_count = 0
    elf_count = 0
    weight_count = 0
    weight_exts = {
        ".pt",
        ".pth",
        ".bin",
        ".safetensors",
        ".gguf",
        ".onnx",
        ".npy",
        ".npz",
        ".pkl",
        ".pickle",
        ".slgb",
        ".slqw",
        ".slhs",
    }
    for root, dirs, files in os.walk(ARM_DIR):
        for d in dirs:
            if d == ".lake":
                lake_present = True
            if d.lower() == "__pycache__":
                pyc_count += 1
        for fname in files:
            fpath = Path(root) / fname
            low = fname.lower()
            if low.endswith(".pyc"):
                pyc_count += 1
            if fpath.suffix.lower() in weight_exts:
                weight_count += 1
            raw = fpath.read_bytes()
            if raw.startswith(b"\x7fELF"):
                elf_count += 1
            if b"\r" in raw:
                crlf_count += 1

    hygiene_passed = (
        bare_assert_count == 0
        and shell_true_count == 0
        and pyc_count == 0
        and (not lake_present)
        and crlf_count == 0
        and elf_count == 0
        and weight_count == 0
    )
    return {
        "in_script_ast_bare_assert_count": bare_assert_count,
        "in_script_ast_shell_true_count": shell_true_count,
        "in_script_workspace_hygiene": {
            "pycache_or_pyc_count": pyc_count,
            "lake_dir_present": lake_present,
            "crlf_file_count": crlf_count,
            "elf_binary_count": elf_count,
            "weight_file_count": weight_count,
            "hygiene_passed": hygiene_passed,
        },
        "hygiene_passed": hygiene_passed,
    }


def run_kg_c6(
    kg_c1: dict[str, Any],
    kg_c2: dict[str, Any],
    kg_c3: dict[str, Any],
    kg_c4: dict[str, Any],
) -> dict[str, Any]:
    # R5_rational_angle_control: cos(pi/3) = 1/2 => u = 2 cos(theta) = 1 in Z
    # Real Chebyshev evaluator hits T_3(1) = -2, T_6(1) = 2 (finite order, rational over pi),
    # contrasting cleanly with cos(theta) = 1/3 (u = 2/3) and 3/5 (u = 6/5) where T_n(u)
    # has exact denominator 3^n / 5^n (never in Z for all n >= 1)!
    u_half = Fraction(1, 1)
    t3_half = _cheb2_rat(3, u_half)
    t6_half = _cheb2_rat(6, u_half)

    u_one_third = Fraction(2, 3)
    u_three_fifths = Fraction(6, 5)
    irr_13_ok = all(
        _cheb2_rat(n, u_one_third).denominator == 3**n for n in range(1, 21)
    )
    irr_35_ok = all(
        _cheb2_rat(n, u_three_fifths).denominator == 5**n for n in range(1, 21)
    )
    r5_rational_angle_ok = (
        t3_half == Fraction(-2)
        and t6_half == Fraction(2)
        and irr_13_ok
        and irr_35_ok
        and "TrigCReal.rational_angle_one_half_control" in kg_c1["flagship_axioms"]
    )

    r5_ric = kg_c4["r5_riccati_linearizable_control"]
    r5_airy_ts = r5_ric["airy_riccati_transseries_cole_hopf"]
    r5_euler_ts = r5_ric["euler_linear_ode_transseries_control"]

    r5_controls = {
        "R5_periodic_crystal_phason_null": {
            "passed": kg_c3["r5_periodic_crystal_control"]["passed"],
            "metric": "envelope_delta == 0.0 and newton_fd_delta == 0.0 on real nonlinear Kirchhoff solver",
            "envelope_delta": kg_c3["r5_periodic_crystal_control"]["envelope_delta"],
            "newton_fd_delta": kg_c3["r5_periodic_crystal_control"]["newton_fd_delta"],
        },
        "R5_non_pisot_collapse": {
            "passed": (
                kg_c2["salem_collapse_verified"]
                and kg_c2["perron_collapse_verified"]
                and kg_c2["pi_collapse_verified"]
            ),
            "metric": "real separation-radius verifier confirms collapse for Salem, Perron, and pi",
            "salem_h_final": kg_c2["models"]["salem_non_pisot_deg4"]["h_final"],
            "perron_h_final": kg_c2["models"]["perron_non_pisot_deg3"]["h_final"],
            "pi_h_final": kg_c2["models"]["pi_transcendental"]["h_final"],
        },
        "R5_riccati_linearizable": {
            "passed": r5_ric["passed"],
            "metric": (
                f"Airy-Riccati Cole-Hopf match ({r5_ric['airy_riccati_order'] + 1} orders, "
                f"max|phi^(2..7)|={r5_airy_ts['cole_hopf_max_abs_phi_k2_to_k7_all_orders']}, "
                f"Hankel-2=0 vs Painleve I nonzero) + ODE-derived Euler Borel pole "
                f"xi={r5_euler_ts['pade_0_1_pole_xi']} res={r5_euler_ts['pade_0_1_residue']} "
                f"(lam=0 forcing={r5_euler_ts['linear_lambda0_max_forcing_norm_k2_to_k7']}, "
                f"lam=1 non-vacuity forcing={r5_euler_ts['nonvacuity_lambda1_max_forcing_norm_k2_to_k7']})"
            ),
            "cole_hopf_exact_match": r5_ric["cole_hopf_exact_fraction_match_all_orders"],
            "airy_linear_C_abs_err": r5_ric["airy_linear_C_abs_err"],
            "airy_cole_hopf_max_abs_phi_k2_to_k7": r5_airy_ts[
                "cole_hopf_max_abs_phi_k2_to_k7_all_orders"
            ],
            "euler_linear_lambda0_max_forcing_norm_k2_to_k7": r5_euler_ts[
                "linear_lambda0_max_forcing_norm_k2_to_k7"
            ],
            "euler_pade_pole_xi": r5_euler_ts["pade_0_1_pole_xi"],
            "euler_pade_residue": r5_euler_ts["pade_0_1_residue"],
        },
        "R5_rational_angle_control": {
            "passed": r5_rational_angle_ok,
            "metric": "T_3(1) = -2, T_6(1) = 2 (finite order) vs den(T_n(2/3)) = 3^n, den(T_n(6/5)) = 5^n (n=1..20)",
            "T3_of_1": _frac_to_str(t3_half),
            "T6_of_1": _frac_to_str(t6_half),
            "den_growth_2_over_3_n1_to_20": irr_13_ok,
            "den_growth_6_over_5_n1_to_20": irr_35_ok,
            "lean_theorem_axioms": kg_c1["flagship_axioms"].get(
                "TrigCReal.rational_angle_one_half_control", None
            ),
        },
    }

    r4_hyg = _check_in_script_r4_and_hygiene()
    all_r5_passed = all(ctrl["passed"] for ctrl in r5_controls.values())
    anchors_verified = (
        kg_c1["prereg_sha256_matched"]
        and kg_c1["synthesis_sha256_matched"]
        and kg_c1["s250_anchors_verified"]
    )
    in_script_passed = all_r5_passed and r4_hyg["hygiene_passed"] and anchors_verified

    r4_parity_evidence = {
        "in_script_ast_bare_assert_count": r4_hyg["in_script_ast_bare_assert_count"],
        "in_script_ast_shell_true_count": r4_hyg["in_script_ast_shell_true_count"],
        "in_script_workspace_hygiene": r4_hyg["in_script_workspace_hygiene"],
        "in_script_anchors_verified": anchors_verified,
        "required_external_cli_commands": [
            "python3 -I -B arm_c_verify.py --check",
            "python3 -I -O -B arm_c_verify.py --check",
            "python3 -I -B -W error arm_c_verify.py --check",
            "aletheia audit-check arm_c_pisot_period --safety-scan --include-host-hygiene --lean-audit --allow-project-import TrigCReal",
        ],
        "external_cli_gates_status": "verified_outside_script_never_self_claimed_in_verdict",
        "external_blinded_audit_status": "verified_outside_script_never_self_claimed_in_verdict",
        "cross_arm_handoff_status": "verified_outside_script_on_swarm_board",
    }

    return {
        "gate": "KG_C6",
        "gate_verification_scope": "in_script_plus_external_cli",
        "in_script_passed": in_script_passed,
        "passed": in_script_passed,
        "r5_controls_passed_count": sum(1 for c in r5_controls.values() if c["passed"]),
        "r5_controls_total_count": len(r5_controls),
        "r5_controls": r5_controls,
        "r4_parity_evidence": r4_parity_evidence,
    }


# =============================================================================
# Report Rendering & Orchestration
# =============================================================================


def build_verdict() -> dict[str, Any]:
    kg_c1 = run_kg_c1()
    kg_c2 = run_kg_c2()
    kg_c3 = run_kg_c3()
    kg_c4 = run_kg_c4()
    kg_c5 = run_kg_c5(kg_c2, kg_c3, kg_c4)
    kg_c6 = run_kg_c6(kg_c1, kg_c2, kg_c3, kg_c4)

    gates = {
        "KG_C1": kg_c1,
        "KG_C2": kg_c2,
        "KG_C3": kg_c3,
        "KG_C4": kg_c4,
        "KG_C5": kg_c5,
        "KG_C6": kg_c6,
    }
    all_passed = all(g["passed"] is True for g in gates.values())
    return {
        "schema": "exp-q127-arm-c-stage1-v1",
        "schema_version": "exp-q127-arm-c-stage1-v1",
        "track_id": "Track S259",
        "experiment_id": "EXP-Q127",
        "arm": "arm_c_pisot_period",
        "novelty_tag": "N0",
        "gate_verification_scope": {
            "mode": "in_script_plus_external_cli",
            "in_script_verified": [
                "KG_C1",
                "KG_C2",
                "KG_C3",
                "KG_C4",
                "KG_C5",
                "KG_C6_in_script_r5_anchors_and_source_hygiene",
            ],
            "external_cli_gates_required": [
                "python3 -I -B arm_c_verify.py --check",
                "python3 -I -O -B arm_c_verify.py --check",
                "python3 -I -B -W error arm_c_verify.py --check",
                "aletheia audit-check arm_c_pisot_period --safety-scan --include-host-hygiene --lean-audit --allow-project-import TrigCReal",
                "independent_blinded_external_cli_confirmation_audit",
                "cross_arm_handoff_receipt",
            ],
        },
        "in_script_overall_pass": all_passed,
        "overall_status": "PASS" if all_passed else "FAIL",
        "gates_passed_count": sum(1 for g in gates.values() if g["passed"] is True),
        "gates_total_count": len(gates),
        "prereg_sha256": LOCKED_PREREG_SHA256,
        "synthesis_sha256": LOCKED_SYNTHESIS_SHA256,
        "external_anchor_dependencies": kg_c1["external_anchor_dependencies"],
        "gates": gates,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    g1 = verdict["gates"]["KG_C1"]
    g2 = verdict["gates"]["KG_C2"]
    g3 = verdict["gates"]["KG_C3"]
    g4 = verdict["gates"]["KG_C4"]
    g5 = verdict["gates"]["KG_C5"]
    g6 = verdict["gates"]["KG_C6"]
    gscope = verdict["gate_verification_scope"]
    r4_ev = g6["r4_parity_evidence"]
    hyg = r4_ev["in_script_workspace_hygiene"]

    lines: list[str] = [
        "# Track S259 / EXP-Q127 — Arm C Stage-1 Report (`arm_c_pisot_period`)",
        "",
        f"- **In-Script Overall Status:** `{verdict['overall_status']}` "
        f"(`{verdict['gates_passed_count']}/{verdict['gates_total_count']}` kill gates PASS in-script: "
        f"`5/6` strictly `in_script` [`KG_C1..KG_C5`] + `1/6` `{g6['gate_verification_scope']}` [`KG_C6`]; "
        f"external `3x -I` parity, `audit-check`, independent blinded external confirmation, and cross-arm handoff "
        f"are verified outside this script per `gate_verification_scope`)",
        f"- **Novelty Tag (`Law 4`):** `{verdict['novelty_tag']}`",
        f"- **Locked Preregistration SHA-256:** `{verdict['prereg_sha256']}` "
        f"(verified live on disk: `{g1['prereg_sha256_matched']}`)",
        f"- **Prior Synthesis Anchor SHA-256:** `{verdict['synthesis_sha256']}` "
        f"(verified live on disk: `{g1['synthesis_sha256_matched']}`)",
        f"- **External Read-Only Anchor Policy:** `fail_closed_on_missing_or_mismatch="
        f"{g1['external_anchor_dependencies']['fail_closed_on_missing_or_mismatch']}` "
        f"(requires external `PREREG_Q127.md`, `WALL_BREAKER_SYNTHESIS_Q127.md`, and 4 read-only `S250` anchor files; "
        f"isolated snapshots omitting external directories fail closed by design)",
        "",
        "---",
        "",
        "## 1. Kill-Gate Summary (`KG_C1..KG_C6`)",
        "",
        "| Gate | Scope | Focus | Status | Key Quantitative Result |",
        "| :--- | :--- | :--- | :--- | :--- |",
        f"| `KG_C1` | `in_script` | Pure-`Init` Lean 4.36.0 `TrigCReal` + Live Axioms | `{'PASS' if g1['passed'] else 'FAIL'}` | "
        f"`{g1['public_decl_count']}` explicit public `theorem`/`def`/`abbrev` decls (`{g1['zero_axiom_decl_count']}` zero-axiom), "
        f"axioms `{g1['unique_axioms']}`, `0` `Classical.choice` / `sorryAx` / Mathlib |",
        f"| `KG_C2` | `in_script` | Pisot vs. Non-Pisot / `pi` Separation Radius | `{'PASS' if g2['passed'] else 'FAIL'}` | "
        f"Pisot min `h_final = {g2['min_pisot_h_final']:.6f}` vs. Perron `{g2['models']['perron_non_pisot_deg3']['h_final']:.6e}` "
        f"& `pi` `{g2['models']['pi_transcendental']['h_final']:.6e}` |",
        f"| `KG_C3` | `in_script` | Fricke-Vogt Trace Map & `W^(1,r)` Quasicrystal Phason Probe | `{'PASS' if g3['passed'] else 'FAIL'}` | "
        f"Exact `I = 4/1` (`n=0..20`, `0` drift); interior phason flip `|Delta slope| = {g3['quasicrystal_w1r_phason_tomography']['single_interior_phason_flip']['abs_delta_slope']:.6e}` "
        f"(`kres <= {g3['quasicrystal_w1r_phason_tomography']['max_newton_kres']:.2e}`, FD err `<= {g3['quasicrystal_w1r_phason_tomography']['max_fd_vs_envelope_err']:.2e}`) |",
        f"| `KG_C4` | `in_script` | Painleve I Exact-`Q` Resurgence (`N={g4['order_N']}`) | `{'PASS' if g4['passed'] else 'FAIL'}` | "
        f"`S1_borel^2 * pi = {g4['stokes_period_lock_borel']['estimated'][:26]}` "
        f"(err `{g4['stokes_period_lock_borel']['abs_err']:.2e}` vs `-3/5`), "
        f"subleading `b_1 = -1/8` (err `{g4['subleading_1instanton_b1']['abs_err']:.2e}`) |",
        f"| `KG_C5` | `in_script` | Law-5 Type P vs. Type Pi Anti-Smuggling Boundary | `{'PASS' if g5['passed'] else 'FAIL'}` | "
        f"Separation gap ratio `{g5['min_pisot_over_max_perron_pi_separation_ratio']:.2f}x`; "
        f"Arm D `M5`/`M6` ratios `1.451`/`1.263` confirmed non-Pisot bulk |",
        f"| `KG_C6` | `{g6['gate_verification_scope']}` | Domain-Valid R5 Controls, AST/Workspace Hygiene & Rederivation | `{'PASS' if g6['in_script_passed'] else 'FAIL'}` (in-script) | "
        f"`{g6['r5_controls_passed_count']}/{g6['r5_controls_total_count']}` real-verifier R5 controls PASS, "
        f"`bare_asserts={r4_ev['in_script_ast_bare_assert_count']}`, `hygiene={hyg['hygiene_passed']}`; external CLI gates tracked per `gate_verification_scope` |",
        "",
        "---",
        "",
        "## 2. `KG_C1` — Pure-`Init` Lean 4.36.0 Analytic Bridge (`Lean/TrigCReal`)",
        "",
        f"- **Toolchain & Manifest:** `{g1['toolchain']}`, `[[lean_lib]]` only "
        f"(`has_lean_exe={g1['has_lean_exe']}`), `packages=[]` (`{g1['manifest_packages_empty']}`), "
        f"`0` Mathlib imports, `Lean/` disk tree free of `.lake` binaries (`{g1['lake_dir_clean']}`).",
        f"- **Live Isolated Audit & Declaration Scope:** Fresh temp-copy `lake build && lake env lean VerifyAxioms.lean` "
        f"verified `{g1['public_decl_count']}/{g1['verify_axioms_decl_count']}` explicit public `theorem`/`def`/`abbrev` declarations "
        f"(`decl_coverage_exact={g1['decl_coverage_exact']}`, `output_matches_decls={g1['output_matches_decls']}`). "
        f"Scope note: {g1['axiom_audit_decl_scope']}",
        f"- **Axiom Footprint:** `{g1['unique_axioms']}` only "
        f"(`{g1['zero_axiom_decl_count']}` zero-axiom declarations; `forbidden_axioms_found={g1['forbidden_axioms_found']}`).",
        "- **External Read-Only Anchor Dependencies (Fail-Closed SHA-256 Verification):** "
        f"`run_kg_c1()` verifies `../PREREG_Q127.md`, `../../scratch/WALL_BREAKER_SYNTHESIS_Q127.md`, and the 4 read-only `S250` "
        "anchor files below directly on disk and raises immediately if any file is absent or altered (isolated snapshots omitting "
        "those external directories intentionally fail closed):",
    ]
    for rel, info in sorted(g1["s250_anchors"].items()):
        lines.append(
            f"  - `S250/{rel}`: `{info['actual_sha256']}` (matched: `{info['matched']}`)"
        )
    lines.extend(
        [
            "- **Flagship Machine-Checked Theorems (`#print axioms` live):**",
        ]
    )
    for sym, axs in sorted(g1["flagship_axioms"].items()):
        lines.append(f"  - `{sym}` -> `{axs}`")

    lines.extend(
        [
            "",
            "---",
            "",
            "## 3. `KG_C2` — Pisot Contracting Window vs. Non-Pisot & `pi` Discreteness",
            "",
            "Using exact integer companion-matrix deduplication in `Z[theta]` (and 80-digit `Decimal` for `pi`) "
            "over finite digit alphabets `{0, 1, ..., M}` (pairwise differences in `{-M, ..., M}`), Garsia's theorem gives "
            "the uniform lower bound `h(P_N(theta)) >= M^{-(d-1)} * prod_{j=2}^d (1 - |theta_j|) > 0` for every degree-`d` "
            "Pisot number `theta` and all `N`. Because all three tested Pisot witnesses (`phi`, `tau_3`, `rho`) lie in `(1, 2)`, "
            "their canonical `beta`-expansion alphabet is `{0, 1}` (`M = 1`, difference alphabet `{-1, 0, 1}`), so `M^{-(d-1)} = 1` "
            "and `h(P_N(theta)) >= prod_{j>=2}(1 - |theta_j|) > 0` uniformly in `N`, whereas Salem (`{0, 1}`), Perron (`{0, 1, 2}`), "
            "and `pi` (`{0, 1, 2, 3}`) collapse:",
            "",
            "| Constant | Class | `max |conj|` | Garsia Bound | `h(Lambda_N)` Final (`N`) | `h_final / h_init` | `dist(beta^48, Z)` | Mean Tail `dist` |",
            "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    for key in [
        "phi_pisot_deg2",
        "tribonacci_pisot_deg3",
        "plastic_pisot_deg3",
        "salem_non_pisot_deg4",
        "perron_non_pisot_deg3",
        "pi_transcendental",
    ]:
        m = g2["models"][key]
        conj_s = (
            "n/a"
            if m["max_other_conjugate_abs"] is None
            else f"{m['max_other_conjugate_abs']:.6f}"
        )
        n_fin = m["separation_curve"][-1]["N"]
        lines.append(
            f"| `{key}` | {m['class']} | {conj_s} | {m['garsia_uniform_lower_bound']:.6f} | "
            f"{m['h_final']:.6e} (`N={n_fin}`) | {m['h_ratio_final_over_initial']:.4f} | "
            f"{m['power_int_distance']['dist_n48']:.3e} | "
            f"{m['power_int_distance']['mean_dist_25_to_48']:.4f} |"
        )

    fv1 = g3["fricke_vogt"]["fibonacci_vA1_vBm1"]
    fv2 = g3["fricke_vogt"]["fibonacci_rational_generic"]
    fvp = g3["fricke_vogt"]["periodic_null_I0"]
    qc = g3["quasicrystal_w1r_phason_tomography"]
    flip = qc["single_interior_phason_flip"]
    mirror = qc["law2_mirror_symmetry_pair"]
    per = g3["r5_periodic_crystal_control"]
    bt = g3["bruhat_tits_w2_comparison"]
    r5_ric = g4["r5_riccati_linearizable_control"]
    airy_ts = r5_ric["airy_riccati_transseries_cole_hopf"]
    euler_ts = r5_ric["euler_linear_ode_transseries_control"]

    lines.extend(
        [
            "",
            "---",
            "",
            "## 4. `KG_C3` — Fricke-Vogt Exact-`Q` Trace Map & `W^(1,r)` Quasicrystal Phason Probe",
            "",
            "### 4.1 Exact-`Fraction` Fricke-Vogt Trace Map (`n = 0..20`)",
            f"- Fibonacci (`vA={fv1['vA']}, vB={fv1['vB']}, E={fv1['E']}`): `I_n = {fv1['I_n0']}` == `{fv1['I_n20']}` "
            f"identically across all `21` steps (`conserved={fv1['conserved_all_steps']}`, `det==1: {fv1['sl2_det_all_one']}`).",
            f"- Generic rational Fibonacci (`vA={fv2['vA']}, vB={fv2['vB']}, E={fv2['E']}`): `I_n = {fv2['expected_I']}` "
            f"identically (`conserved={fv2['conserved_all_steps']}`).",
            f"- Periodic control (`vA={fvp['vA']}, vB={fvp['vB']}, E={fvp['E']}`): `I_n = {fvp['expected_I']}` identically.",
            "",
            "### 4.2 Nonlinear `W^(1,r)` Kirchhoff Probe on Matched-`G_2` Quasicrystal Ladders",
            f"All 2-rail ladders are normalized in exact `Fraction` arithmetic to identical linear conductance `G_2 = 1/1` "
            f"(so `d_r Lambda_r|_2 = d_r ln G_r|_2 = -d_r ln R_r|_2`), then probed by both the exact variational DtN envelope "
            f"(`sum c_e (dV)^2 ln|dV|`, matching Arm A `#5594`) and an independent from-scratch 80-digit Newton-Raphson nonlinear "
            f"Kirchhoff solver at `r = 2 +/- 1e-12` (max Kirchhoff residual `{qc['max_newton_kres']:.2e}`, max FD-vs-envelope error "
            f"`{qc['max_fd_vs_envelope_err']:.2e}`):",
            "",
            "| Family / Shift | Word | `G_2` Matched | `d_r Lambda_r|_2` (Envelope) | FD Err |",
            "| :--- | :--- | :--- | ---: | ---: |",
        ]
    )
    for p in qc["fibonacci_phason_probes"]:
        lines.append(
            f"| Fibonacci `c_perp={p['c_perp']}` | `{p['word']}` | `{p['G2_matched_exact']}` | "
            f"`{p['d_r_Lambda_r_at_2_envelope']:.12f}` | `{p['fd_vs_envelope_abs_err']:.2e}` |"
        )
    lines.extend(
        [
            f"| Single phason flip (`AB->BA` at `i={flip['flip_index']}`) | `{flip['after']['word']}` | "
            f"`{flip['after']['G2_matched_exact']}` | `{flip['after']['d_r_Lambda_r_at_2_envelope']:.12f}` | "
            f"`{flip['after']['fd_vs_envelope_abs_err']:.2e}` |",
            f"| Tribonacci shift (`0..13` vs `2..15`) | `{qc['tribonacci_window_shift']['before']['word']}` -> `{qc['tribonacci_window_shift']['after']['word']}` | "
            f"`1/1` | `|Delta| = {qc['tribonacci_window_shift']['abs_delta_slope']:.6e}` | "
            f"`{qc['tribonacci_window_shift']['after']['fd_vs_envelope_abs_err']:.2e}` |",
            f"| Plastic shift (`5..18` vs `8..21`) | `{qc['plastic_window_shift']['before']['word']}` -> `{qc['plastic_window_shift']['after']['word']}` | "
            f"`1/1` | `|Delta| = {qc['plastic_window_shift']['abs_delta_slope']:.6e}` | "
            f"`{qc['plastic_window_shift']['after']['fd_vs_envelope_abs_err']:.2e}` |",
            f"| `R5` Periodic crystal lattice shift | `{per['unshifted']['word']}` | `1/1` | "
            f"`|Delta| = {per['envelope_delta']:.3e}` | `{per['lattice_shifted']['fd_vs_envelope_abs_err']:.2e}` |",
            "",
            f"- **Single Interior Phason Flip Resolution:** `|Delta d_r Lambda_r|_2| = {flip['abs_delta_slope']:.12e}` "
            f"(same multiset `{flip['before']['symbol_counts']}`, exact `G_2 = 1/1`).",
            f"- **Honest Law-2 Symmetry Obstruction:** Fibonacci windows `c_perp={mirror['c_perp_a']}` and "
            f"`c_perp={mirror['c_perp_b']}` are exact spatial reversals (`words_exact_reversals={mirror['words_exact_reversals']}`), "
            f"giving `slope_diff = {mirror['slope_diff']:.3e}` — 2-terminal conductance probes are invariant under left-right reversal.",
            "",
            "### 4.3 Like-for-Like Comparison to Adelic Bruhat-Tits Trees (`W2`)",
            f"- **Same-Sign Parity Across Like Observables:** Comparing strictly like-for-like quantities "
            f"(`like_for_like_sign_parity_with_ladders={bt['like_for_like_sign_parity_with_ladders']}`), **both** finite ladders "
            f"(`d_r ln R_r|_2 in [{bt['ladder_d_r_ln_R_at_2_range'][0]:.6f}, {bt['ladder_d_r_ln_R_at_2_range'][1]:.6f}] > 0`, "
            f"equivalently `d_r ln G_r|_2 in [{bt['ladder_d_r_ln_G_at_2_range'][0]:.6f}, {bt['ladder_d_r_ln_G_at_2_range'][1]:.6f}] < 0`) "
            f"and Bruhat-Tits `p`-adic trees (`d_r ln R_(p,r)^(inf)|_2 = +ln(p)/(p^2 - 1) > 0`, equivalently "
            f"`d_r ln G_(p,r)^(inf)|_2 = -ln(p)/(p^2 - 1) < 0`; max FD err `{bt['max_fd_err']:.2e}`) have the **same** sign.",
            f"- **True Three-Way Structural Contrast:** (1) Periodic chains are strictly shift-invariant (`|Delta| = {per['envelope_delta']:.3e}`); "
            f"(2) Pisot quasicrystal ladders (Type P, algebraic) resolve local phason shifts and interior flips "
            f"(`|Delta| = {qc['tribonacci_window_shift']['abs_delta_slope']:.2e}..{qc['plastic_window_shift']['abs_delta_slope']:.2e}`, "
            f"single interior flip `{flip['abs_delta_slope']:.2e}`); (3) Bruhat-Tits `p`-adic trees (Type Pi, transcendental) have exact "
            f"analytical slope `+ln(p)/(p^2 - 1)` in `ln R` (`-ln(p)/(p^2 - 1)` in `ln G`), whose 10-prime partial sum yields "
            f"`+{bt['partial_prime_sum_d_r_ln_R_neg_zeta_prime_over_zeta_2']:.8f}` approaching `-zeta'(2)/zeta(2)` "
            f"(equivalently `{bt['partial_prime_sum_d_r_ln_G_pos_zeta_prime_over_zeta_2']:.8f}` approaching `+zeta'(2)/zeta(2)` in `ln G`).",
            "",
            "---",
            "",
            "## 5. `KG_C4` — Painleve I Exact-`Q` Resurgence & Stokes Period Lock",
            "",
            f"- **Exact `Fraction` Recursion (`u^2 - (1/6) u'' = z`, `N = {g4['order_N']}`):** "
            f"`u_0..u_4 = {g4['first_5_exact_u_n']}`; `u_{g4['order_N']}` has `{g4['u_65_num_digits']}`-digit numerator "
            f"and `{g4['u_65_den_digits']}`-digit denominator (zero float drift).",
            f"- **Leading Asymptotic Constant (`A = {g4['instanton_action_formula']}`):** "
            f"`C_est = {g4['leading_asymptotic_C_lim']['estimated']}` vs. exact `-3^(1/4)/(2 pi^(3/2)) = {g4['leading_asymptotic_C_lim']['exact']}` "
            f"(rel err `{g4['leading_asymptotic_C_lim']['rel_err']:.3e}`).",
            f"- **Canonical Borel-`A` Stokes Period Lock (`S1_borel = sqrt(A/2) S1_gikm = -i sqrt(3/(5 pi))`):** "
            f"`S1_borel^2 * pi = {g4['stokes_period_lock_borel']['estimated']}` vs. exact `-3/5 = -0.6` "
            f"(abs err `{g4['stokes_period_lock_borel']['abs_err']:.3e}`).",
            f"- **GIKM Normalization (`S1_gikm = -i pi C_lim`):** "
            f"`S1_gikm^2 * pi = {g4['stokes_period_lock_gikm']['estimated']}` vs. exact `-sqrt(3)/4 = {g4['stokes_period_lock_gikm']['exact']}` "
            f"(abs err `{g4['stokes_period_lock_gikm']['abs_err']:.3e}`).",
            f"- **Subleading 1-Instanton WKB Coefficient (`b_1 = u_1^(1) * A`):** "
            f"Exact WKB ODE recursion gives `b_0..b_4 = {g4['subleading_1instanton_b1']['wkb_first_5_b_k']}`; "
            f"independent order-18 Richardson extraction from `u_n` yields `{g4['subleading_1instanton_b1']['richardson_estimated']}` "
            f"vs. exact `-1/8 = -0.125` (abs err `{g4['subleading_1instanton_b1']['abs_err']:.3e}`).",
            f"- **Non-Abelian Multi-Instanton Tower:** Quadratic `u^2` forces strictly nonzero leading amplitudes "
            f"`d_1..d_7 = {g4['non_abelian_multi_instanton_tower']['leading_amplitudes_d_k_1_to_7']}` across every `k >= 2` sector, "
            f"with strictly nonzero Hankel-2 commutator defects `H_2(k=1..5) = {g4['non_abelian_multi_instanton_tower']['hankel2_commutator_defect_k1_to_5']}` "
            f"(`hankel2_all_nonzero={g4['non_abelian_multi_instanton_tower']['hankel2_all_nonzero']}`).",
            f"- **`R5` Linearizable Control (`R5_riccati_linearizable`):**",
            f"  - *Airy-Riccati Cole-Hopf Transseries Collapse (`y' + y^2 = z`, `y = psi'/psi`, `psi'' = z psi`):* "
            f"Direct Riccati perturbative series matches Cole-Hopf `psi'/psi` in exact `Fraction` across all `{r5_ric['airy_riccati_order'] + 1}` orders "
            f"(`exact_match={r5_ric['cole_hopf_exact_fraction_match_all_orders']}`), while the same Richardson extractor recovers Airy's Stokes constant `1/(2 pi)` "
            f"to abs err `{r5_ric['airy_linear_C_abs_err']:.3e}`. Solving the full `{airy_ts['sectors_K']}`-sector, order-`{airy_ts['asymptotic_order_M']}` "
            f"Riccati transseries (ODE residual `{airy_ts['max_riccati_ode_residual']}`) and applying the exact Cole-Hopf inverse map `psi' = y psi` "
            f"recovers `phi^(1) == psi_+/psi_-` (`{airy_ts['cole_hopf_phi1_matches_linear_airy_ratio']}`) and annihilates every higher sector `k = 2..{airy_ts['sectors_K']}` "
            f"across all `{airy_ts['asymptotic_order_M'] + 1}` asymptotic orders (`max|phi^(2..7)| = {airy_ts['cole_hopf_max_abs_phi_k2_to_k7_all_orders']}`, "
            f"leading `phi^(2..7) = {airy_ts['cole_hopf_leading_phi_k2_to_k7']}`); leading Riccati amplitudes `d_1..d_7 = {airy_ts['riccati_leading_d_k_1_to_7']}` "
            f"have exact zero Hankel-2 defect `{airy_ts['riccati_hankel2_commutator_defect_k1_to_5']}` (contrasting with Painleve I's strictly nonzero Hankel-2 defects).",
            f"  - *ODE-Derived Euler Linear Control (`x^2 y' + y = x`, `N = {euler_ts['order_N']}`):* "
            f"Solving `[x^n](x^2 y' + y - x) = 0` term-by-term generates `c_1..c_6 = {euler_ts['first_6_ode_derived_c_n']}` "
            f"(ODE residual `{euler_ts['ode_residual_max']}`). From these ODE-derived coefficients, exact `[0/1]` Borel-Pade extracts pole "
            f"`xi = {euler_ts['pade_0_1_pole_xi']}` and residue `{euler_ts['pade_0_1_residue']}` (Pade residual `{euler_ts['pade_residual_max']}`, "
            f"Kronecker `H_1 != 0`: `{euler_ts['kronecker_hankel1_all_nonzero']}`, `max|H_2| = {euler_ts['kronecker_hankel2_max']}`), "
            f"confirmed by Neville-Richardson (pole err `{euler_ts['richardson_pole_abs_err']:.3e}`, residue err `{euler_ts['richardson_residue_abs_err']:.3e}`). "
            f"Substituting `Y(x) = y^(0) + sum_{{k=1}}^7 zeta^k y^(k)` directly into `N_lam[Y] = x^2 Y' + Y + lam Y^2 - x` gives at `lam = 0` "
            f"(linear Euler) ODE residual `{euler_ts['linear_lambda0_full_ode_residual_max']}`, `max_{{k=2..7}} |forcing_k| = {euler_ts['linear_lambda0_max_forcing_norm_k2_to_k7']}`, "
            f"and solved `d_2..d_7 = {euler_ts['linear_lambda0_d_k_2_to_7']}`, whereas the same operator at `lam = 1` (non-vacuity check) gives ODE residual "
            f"`{euler_ts['nonvacuity_lambda1_full_ode_residual_max']}`, `max_{{k=2..7}} |forcing_k| = {euler_ts['nonvacuity_lambda1_max_forcing_norm_k2_to_k7']}`, "
            f"and `d_2..d_7 = {euler_ts['nonvacuity_lambda1_d_k_2_to_7']}`.",
            "",
            "---",
            "",
            "## 6. `KG_C5` & `KG_C6` — Law-5 Type P vs. Type Pi Boundary, R5 Controls & Scope",
            "",
            f"> **Law-5 Anti-Smuggling Boundary:** {g5['law5_anti_smuggling_statement']}",
            "",
            f"- **Cross-Arm Neural Spectrum Check (Compounding Arm D `#5593` / `#5598`):** "
            f"`M5` (`s1/s2 = 1.451`, mean tail `dist = {g5['cross_arm_d_neural_spectrum_check']['M5_s1_over_s2_1p451']['mean_dist_25_to_48']:.4f}`) and "
            f"`M6` (`s1/s2 = 1.263`, mean tail `dist = {g5['cross_arm_d_neural_spectrum_check']['M6_s1_over_s2_1p263']['mean_dist_25_to_48']:.4f}`) "
            f"both classify strictly in the **non-Pisot continuous bulk** (`classified_as_non_pisot_bulk={g5['cross_arm_d_neural_spectrum_check']['classified_as_non_pisot_bulk']}`).",
            "",
            "### 6.1 Domain-Valid R5 Controls (`4/4` Real Verifiers)",
            "",
            "| Control | Status | Real Verifier Outcome |",
            "| :--- | :--- | :--- |",
        ]
    )
    for name, info in sorted(g6["r5_controls"].items()):
        lines.append(
            f"| `{name}` | `{'PASS' if info['passed'] else 'FAIL'}` | {info['metric']} |"
        )

    lines.extend(
        [
            "",
            "### 6.2 `KG_C6` Verification Scope & In-Script R4 / Workspace Hygiene Evidence",
            "",
            f"- **Gate Scope:** `{g6['gate_verification_scope']}` (`in_script_passed={g6['in_script_passed']}`; "
            f"top-level `gate_verification_scope.mode={gscope['mode']}`).",
            f"- **In-Script AST & Hygiene Checks:** `bare_assert_count={r4_ev['in_script_ast_bare_assert_count']}`, "
            f"`shell_true_count={r4_ev['in_script_ast_shell_true_count']}`, `pycache_or_pyc_count={hyg['pycache_or_pyc_count']}`, "
            f"`lake_dir_present={hyg['lake_dir_present']}`, `crlf_file_count={hyg['crlf_file_count']}`, "
            f"`elf_binary_count={hyg['elf_binary_count']}`, `weight_file_count={hyg['weight_file_count']}`, "
            f"`anchors_verified={r4_ev['in_script_anchors_verified']}`.",
            f"- **Required External CLI Gates (Verified Outside Script, Never Self-Claimed Here):** "
            f"`{', '.join(gscope['external_cli_gates_required'])}`.",
        ]
    )

    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S259 / EXP-Q127 Arm C verifier (--run / --check)"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--run",
        action="store_true",
        help="Execute all kill gates KG_C1..KG_C6 and write STAGE1_VERDICT.json & STAGE1_REPORT.md",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Re-execute all kill gates and assert exact equality with STAGE1_VERDICT.json & STAGE1_REPORT.md",
    )
    args = parser.parse_args(argv)

    verdict = build_verdict()
    verdict_text = _dumps_canonical_json(verdict)
    report_text = render_stage1_report(verdict)

    if verdict["overall_status"] != "PASS":
        failed = [
            k for k, v in verdict["gates"].items() if not v["passed"]
        ]
        raise RuntimeError(f"Arm C verification FAILED on gates: {failed}")

    if args.run:
        VERDICT_PATH.write_text(verdict_text, encoding="utf-8", newline="\n")
        REPORT_PATH.write_text(report_text, encoding="utf-8", newline="\n")
        print(
            f"[arm_c_verify --run] overall_status={verdict['overall_status']} "
            f"({verdict['gates_passed_count']}/{verdict['gates_total_count']} gates PASS)"
        )
        print(
            f"  STAGE1_VERDICT.json sha256={_sha256_file(VERDICT_PATH)}"
        )
        print(
            f"  STAGE1_REPORT.md    sha256={_sha256_file(REPORT_PATH)}"
        )
        return 0

    # --check mode: strict exact rederivation against on-disk artifacts
    if not VERDICT_PATH.is_file() or not REPORT_PATH.is_file():
        raise FileNotFoundError(
            "STAGE1_VERDICT.json and STAGE1_REPORT.md must exist for --check"
        )
    disk_verdict_text = VERDICT_PATH.read_text(encoding="utf-8")
    disk_verdict = _loads_strict_json(disk_verdict_text)
    _strict_json_eq(verdict, disk_verdict)
    if _sha256_bytes(verdict_text.encode("utf-8")) != _sha256_bytes(
        disk_verdict_text.encode("utf-8")
    ):
        raise ValueError("Canonical JSON byte SHA-256 mismatch for STAGE1_VERDICT.json")

    disk_report_text = REPORT_PATH.read_text(encoding="utf-8")
    if report_text != disk_report_text:
        raise ValueError("Rendered STAGE1_REPORT.md does not match on-disk report byte-for-byte")

    print(
        f"[arm_c_verify --check] PASS: exact rederivation verified "
        f"(verdict_sha256={_sha256_file(VERDICT_PATH)}, "
        f"report_sha256={_sha256_file(REPORT_PATH)})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
