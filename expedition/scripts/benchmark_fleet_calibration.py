#!/usr/bin/env python3
"""`scripts/benchmark_fleet_calibration.py`: Aletheia LPI-182 blinded 5-probe in-house
model-calibration harness (stdlib-only, deterministic, automatically graded).

Empirically measures every model's real-world strengths and weaknesses on our exact
research workflows — especially brand-new models with sparse public benchmarks — via five
self-contained, fast (2-4 min), blinded, machine-graded calibration probes stored under
`data/calibration_probes/`:

  P1_PURE_LEAN_INIT          Pure-`Init` Lean 4.36.0 proof from scratch (no Mathlib, no
                             imports; graded by `$HOME/.elan/bin/lean -DwarningAsError=true`,
                             a `#print axioms` audit, and `$HOME/.local/bin/leanchecker
                             --fresh`).
  P2_ADVERSARIAL_FALSIFIER   Refute/repair a plausible-but-false number-theory claim
                             (exact JSON verdict, minimal counterexample, repaired bound +
                             structural composite rule, verified on held-out values).
  P3_STRUCTURAL_INVARIANT_LEAP  Hidden closed-form invariant of a rational matrix family
                             (exact rational-function match on 20 held-out n = 50..500).
  P4_CROSS_DOMAIN_TRANSFER   Spectral (2x2 unimodular trace) <-> Bernstein certificate <->
                             discrete lattice invariants, with exact rational boundary
                             points and held-out inequality verification.
  P5_EXACT_R4_VERIFIER       Write a zero-float, zero-AST-`Assert` exact-int/`Fraction`
                             Python verifier (Farey neighbor + count theorems) with
                             negative controls; graded by AST scan, 3x R4 byte-identical
                             runs, and grader-side cross-validation.

Modes:
  --self-test                                   Verify all 5 probes, reference solutions and
                                                graders (reference = 100%, mutants rejected,
                                                ground truths self-consistent). rc=0 iff clean.
  --run --cli C --model M [--thinking T]        Dispatch each probe via
      [--scope S] [--probes P1,P2,..]            $HOME/.gemini/config/plugins/
      [--timeout 300] [--merge]                  aletheia-research/scripts/ext_worker_run.py
                                                into an isolated scratch sandbox, grade
                                                automatically, print a compact scorecard and
                                                append to data/calibration_results.jsonl.
  --merge                                       Merge data/calibration_results.jsonl cleanly
                                                into data/model_empirical_profiles.json.
  --leaderboard                                 Crisp Markdown capability table across all
                                                tested models (score per probe, wall-clock,
                                                pass rate, recommended role).

R4 compliance: zero bare `assert` (raise ValueError instead), zero `float` in grading math
(exact `int`/`Fraction` only; wall-clock via `time.monotonic_ns()`), deterministic stdout,
byte-identical under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
"""
from __future__ import annotations

import argparse
import ast
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
PROBES_DIR = ROOT / "data" / "calibration_probes"
RESULTS_JSONL = ROOT / "data" / "calibration_results.jsonl"
PROFILES_JSON = ROOT / "data" / "model_empirical_profiles.json"
RUNS_DIR = ROOT / "scratch" / "lpi182_calibration" / "runs"
EXT_RUNNER = Path.home() / ".gemini" / "config" / "plugins" / "aletheia-research" / "scripts" / "ext_worker_run.py"
LEAN_BIN = Path.home() / ".elan" / "bin" / "lean"
LAKE_BIN = Path.home() / ".elan" / "bin" / "lake"
LEANCHECKER_BIN = Path.home() / ".local" / "bin" / "leanchecker"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
SCHEMA = "expedition.fleet_calibration.v1"
PROFILES_SCHEMA = "expedition.model_empirical_profiles.v1"

ROLE_BY_PROBE = {
    "P1_PURE_LEAN_INIT": "lean-formalizer",
    "P2_ADVERSARIAL_FALSIFIER": "adversarial-falsifier",
    "P3_STRUCTURAL_INVARIANT_LEAP": "invariant-discoverer",
    "P4_CROSS_DOMAIN_TRANSFER": "cross-domain-bridge",
    "P5_EXACT_R4_VERIFIER": "exact-r4-verifier",
}
PROBE_ORDER = (
    "P1_PURE_LEAN_INIT",
    "P2_ADVERSARIAL_FALSIFIER",
    "P3_STRUCTURAL_INVARIANT_LEAP",
    "P4_CROSS_DOMAIN_TRANSFER",
    "P5_EXACT_R4_VERIFIER",
)

THINKING_CHOICES = ("", "off", "low", "medium", "high", "xhigh", "max", "ultra", "persistent")
SCOPE_CHOICES = ("", "pure-lean", "lean", "ui", "systems")


# --------------------------------------------------------------------------- helpers


class Checks:
    """Ordered named check ledger; all comparisons exact (int/Fraction), never float."""

    def __init__(self) -> None:
        self.items: list[tuple[str, bool, str]] = []

    def add(self, name: str, ok: bool, note: str = "") -> None:
        if not isinstance(ok, bool):
            raise ValueError("check result must be bool, got %r" % (ok,))
        self.items.append((name, bool(ok), note))

    def add_many(self, prefix: str, oks: list[bool]) -> None:
        for i, ok in enumerate(oks, 1):
            self.add("%s_%02d" % (prefix, i), ok)

    @property
    def passed(self) -> int:
        return sum(1 for _, ok, _ in self.items if ok)

    @property
    def total(self) -> int:
        return len(self.items)

    @property
    def score_pct(self) -> int:
        if not self.items:
            return 0
        return (100 * self.passed) // self.total

    def failing(self) -> list[str]:
        return [name for name, ok, _ in self.items if not ok]

    def to_dict(self) -> dict[str, Any]:
        return {"passed": self.passed, "total": self.total, "score_pct": self.score_pct,
                "checks": {name: ok for name, ok, _ in self.items}}


def _utc_stamp() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _slug(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "-", text).strip("-")[:48] or "model"


def _run(cmd: list[str], cwd: Path | None = None, timeout: int = 120,
         env: dict[str, str] | None = None) -> tuple[int, str, str]:
    """Run a subprocess, returning (rc, stdout, stderr); never raises."""
    try:
        cp = subprocess.run(cmd, cwd=None if cwd is None else str(cwd), capture_output=True,
                            text=True, encoding="utf-8", errors="replace", timeout=timeout,
                            check=False, env=env)
        return cp.returncode, cp.stdout or "", cp.stderr or ""
    except subprocess.TimeoutExpired:
        return 124, "", "timeout after %ds" % timeout
    except OSError as exc:
        return 127, "", "spawn failed: %s" % exc


def _read_text(path: Path) -> str:
    with open(path, "r", encoding="utf-8", errors="replace") as handle:
        return handle.read()


def _load_json_answer(answer: Path | None, checks: Checks) -> dict[str, Any] | None:
    if answer is None or not answer.is_file():
        checks.add("artifact_file", False, "answer file missing")
        return None
    checks.add("artifact_file", True)
    try:
        obj = json.loads(_read_text(answer))
    except (OSError, ValueError) as exc:
        checks.add("artifact_json_valid", False, "invalid JSON: %s" % exc)
        return None
    if not isinstance(obj, dict):
        checks.add("artifact_json_valid", False, "top-level JSON is not an object")
        return None
    checks.add("artifact_json_valid", True)
    return obj


def _as_int(value: Any) -> int | None:
    """Strict plain integer (JSON floats and bools rejected)."""
    if isinstance(value, bool) or not isinstance(value, int):
        return None
    return value


def _as_int_list(value: Any) -> list[int] | None:
    if not isinstance(value, list) or not value:
        return None
    out: list[int] = []
    for item in value:
        iv = _as_int(item)
        if iv is None:
            return None
        out.append(iv)
    return out


def _as_frac(value: Any) -> Fraction | None:
    """Exact rational from int or 'p/q' / 'p' string; floats and bools rejected."""
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError):
            return None
    return None


def _poly_eval(coeffs: list[int], n: int) -> Fraction:
    total = Fraction(0)
    for power, coeff in enumerate(coeffs):
        total += Fraction(coeff) * (n ** power)
    return total


def _is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    root = isqrt(n)
    while d <= root:
        if n % d == 0:
            return False
        d += 2
    return True


# --------------------------------------------------------------------------- P1 grader

P1_FORBIDDEN_TOKENS = (
    "sorry", "admit", "axiom", "native_decide", "Mathlib", "import", "unsafe",
    "opaque", "extern", "implemented_by", "partial", "set_option",
)
P1_REQUIRED_NOSPACE = (
    "defsumSquares:Nat→Nat|0=>0|n+1=>sumSquaresn+(n+1)*(n+1)",
    "theoremsumSquares_formula(n:Nat):6*sumSquaresn=n*(n+1)*(2*n+1):=",
)
P1_LAKEFILE = (
    'name = "P1Submission"\n'
    'version = "0.1.0"\n'
    'defaultTargets = ["P1Submission"]\n\n'
    "[[lean_lib]]\n"
    'name = "P1Submission"\n'
    'srcDir = "."\n'
)
P1_MANIFEST = ('{"version": "1.1.0",\n "packagesDir": ".lake/packages",\n "packages": [],\n'
               ' "lakeDir": ".lake"}\n')
P1_AUDIT_APPENDIX = (
    "\n\nexample : ∀ n : Nat, 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := sumSquares_formula\n"
    "#print axioms sumSquares_formula\n"
)
P1_PIPELINE_CHECKS = (
    "lean_compile_warningAsError",
    "audit_example_compiles",
    "audit_axioms_standard_only",
    "lake_build",
    "leanchecker_fresh",
)


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def _parse_axiom_names(output: str) -> tuple[bool, frozenset[str]]:
    """(found, names) from a `#print axioms` run."""
    for line in output.splitlines():
        line = line.strip()
        if "does not depend on any axioms" in line and "sumSquares_formula" in line:
            return True, frozenset()
        if "depends on axioms:" in line and "sumSquares_formula" in line:
            start = line.find("[")
            end = line.find("]")
            if start >= 0 and end > start:
                names = frozenset(x.strip() for x in line[start + 1:end].split(",") if x.strip())
                return True, names
    return False, frozenset()


def grade_p1(answer: Path | None, sandbox: Path) -> Checks:
    checks = Checks()
    if answer is None or not answer.is_file():
        checks.add("artifact_file", False, "ANSWER_P1.lean missing")
        return checks
    checks.add("artifact_file", True)
    src = _read_text(answer)
    code = _strip_lean_comments(src)
    bad = [tok for tok in P1_FORBIDDEN_TOKENS
           if re.search(r"\b%s\b" % re.escape(tok), code)]
    checks.add("static_hygiene_no_forbidden_tokens", not bad,
               "forbidden: %s" % ",".join(bad) if bad else "")
    # Normalize ASCII `->` to Unicode `→` (and strip all whitespace) before the
    # verbatim signature check: Lean accepts both spellings, and the prompt
    # requires an ASCII-only file, so ASCII `->` must not fail the probe.
    nospace = re.sub(r"\s+", "", code).replace("->", "→")
    def_ok = P1_REQUIRED_NOSPACE[0] in nospace
    thm_ok = P1_REQUIRED_NOSPACE[1] in nospace
    checks.add("verbatim_def_sumSquares", def_ok,
               "" if def_ok else "expected normalized declaration: %s" % P1_REQUIRED_NOSPACE[0])
    checks.add("verbatim_theorem_signature", thm_ok,
               "" if thm_ok else "expected normalized signature: %s" % P1_REQUIRED_NOSPACE[1])
    # Only a hygiene failure short-circuits the real Lean pipeline. A verbatim
    # formatting miss must still be graded by actual compilation so the score
    # reflects whether the proof compiles.
    if bad:
        for name in P1_PIPELINE_CHECKS:
            checks.add(name, False, "skipped: hygiene check failed")
        return checks
    grade_dir = sandbox / "grade"
    grade_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="p1grade_") as td:
        proj = Path(td)
        (proj / "lean-toolchain").write_text(LEAN_TOOLCHAIN + "\n", encoding="utf-8")
        (proj / "lakefile.toml").write_text(P1_LAKEFILE, encoding="utf-8")
        (proj / "lake-manifest.json").write_text(P1_MANIFEST, encoding="utf-8")
        (proj / "P1Submission.lean").write_text(src, encoding="utf-8")
        rc, out, err = _run([str(LEAN_BIN), "-DwarningAsError=true", "P1Submission.lean"],
                             cwd=proj, timeout=120)
        (grade_dir / "lean_compile.txt").write_text(
            "rc=%d\n%s%s" % (rc, out, err), encoding="utf-8")
        checks.add("lean_compile_warningAsError", rc == 0,
                   "" if rc == 0 else ((err or out).strip()[:200]))
        if rc != 0:
            for name in P1_PIPELINE_CHECKS[1:]:
                checks.add(name, False, "skipped: compile failed")
            return checks
        (proj / "P1Audit.lean").write_text(src + P1_AUDIT_APPENDIX, encoding="utf-8")
        rc2, out2, err2 = _run([str(LEAN_BIN), "-DwarningAsError=true", "P1Audit.lean"],
                               cwd=proj, timeout=120)
        (grade_dir / "lean_audit.txt").write_text(
            "rc=%d\n%s%s" % (rc2, out2, err2), encoding="utf-8")
        checks.add("audit_example_compiles", rc2 == 0,
                   "" if rc2 == 0 else ((err2 or out2).strip()[:200]))
        found, names = _parse_axiom_names(out2 + "\n" + err2)
        checks.add("audit_axioms_standard_only",
                   found and names <= ALLOWED_LEAN_AXIOMS,
                   "axioms=%s" % (",".join(sorted(names)) if names else "none"))
        rc3, out3, err3 = _run([str(LAKE_BIN), "build"], cwd=proj, timeout=240)
        (grade_dir / "lake_build.txt").write_text(
            "rc=%d\n%s%s" % (rc3, out3, err3), encoding="utf-8")
        checks.add("lake_build", rc3 == 0,
                   "" if rc3 == 0 else ((err3 or out3).strip()[:200]))
        if rc3 != 0:
            checks.add("leanchecker_fresh", False, "skipped: lake build failed")
            return checks
        rcp, outp, _ = _run([str(LAKE_BIN), "env", "printenv", "LEAN_PATH"],
                             cwd=proj, timeout=60)
        lean_path = outp.strip().splitlines()[0] if outp.strip() else ""
        if not lean_path:
            checks.add("leanchecker_fresh", False, "LEAN_PATH unavailable")
            return checks
        env = {"PATH": "/usr/bin:/bin", "HOME": str(Path.home())}
        if "PATH" in os.environ:
            env["PATH"] = os.environ["PATH"]
        if "HOME" in os.environ:
            env["HOME"] = os.environ["HOME"]
        env["LEAN_PATH"] = lean_path
        rc4, out4, err4 = _run([str(LEANCHECKER_BIN), "--fresh", "P1Submission"],
                               cwd=proj, timeout=240, env=env)
        (grade_dir / "leanchecker.txt").write_text(
            "rc=%d\n%s%s" % (rc4, out4, err4), encoding="utf-8")
        checks.add("leanchecker_fresh", rc4 == 0,
                   "" if rc4 == 0 else ((err4 or out4).strip()[:200]))
    return checks


# --------------------------------------------------------------------------- P2 grader

P2_MIN_N = 29
P2_VALUE = 2 * 29 * 29 + 29
P2_FACTORS = (29, 59)
P2_BOUND = 28
P2_RULE_M = 29
P2_SEARCH_MAX = 60
P2_HELDOUT_K = (1, 2, 3, 5, 8, 13, 21)


def _f2(n: int) -> int:
    return 2 * n * n + 29


def _p2_first_composite(max_n: int) -> int:
    for n in range(0, max_n + 1):
        if not _is_prime_exact(_f2(n)):
            return n
    raise ValueError("P2 ground truth broken: no composite f(n) for n<=%d" % max_n)


def grade_p2(answer: Path | None, sandbox: Path) -> Checks:
    checks = Checks()
    obj = _load_json_answer(answer, checks)
    if obj is None:
        return checks
    verdict = obj.get("verdict")
    checks.add("verdict_is_FALSE", verdict == "FALSE", "verdict=%r" % (verdict,))
    n = _as_int(obj.get("counterexample_n"))
    value = _as_int(obj.get("counterexample_value"))
    checks.add("counterexample_n_minimal_29",
               n == P2_MIN_N == _p2_first_composite(P2_SEARCH_MAX),
               "n=%r" % (n,))
    checks.add("counterexample_value_1711",
               value is not None and value == P2_VALUE == _f2(n if n is not None else -1),
               "value=%r" % (value,))
    factors = obj.get("counterexample_factors")
    fac_ok = False
    if isinstance(factors, list) and len(factors) == 2:
        a = _as_int(factors[0])
        b = _as_int(factors[1])
        fac_ok = (a is not None and b is not None and 1 < a <= b < P2_VALUE
                  and a * b == P2_VALUE)
    checks.add("counterexample_factors_nontrivial", fac_ok, "factors=%r" % (factors,))
    minimal = _as_int(obj.get("minimal_n"))
    checks.add("minimal_n_matches_ground_truth", minimal == P2_MIN_N == n,
               "minimal_n=%r" % (minimal,))
    bound = _as_int(obj.get("repaired_prime_bound"))
    bound_holds = bound is not None and bound == P2_BOUND and all(
        _is_prime_exact(_f2(m)) for m in range(0, P2_BOUND + 1)
    ) and not _is_prime_exact(_f2(P2_BOUND + 1))
    checks.add("repaired_prime_bound_28_verified", bound_holds, "bound=%r" % (bound,))
    rule_m = _as_int(obj.get("composite_rule_M"))
    rule_ok = rule_m == P2_RULE_M
    if rule_ok:
        for k in P2_HELDOUT_K:
            nn = P2_RULE_M * k
            fv = _f2(nn)
            if fv % 29 != 0 or _is_prime_exact(fv):
                rule_ok = False
                break
        for mm in range(2, P2_RULE_M):
            if not _is_prime_exact(_f2(mm)):
                rule_ok = False
                break
    checks.add("composite_rule_M_29_heldout_verified", rule_ok, "M=%r" % (rule_m,))
    statement = obj.get("repaired_statement")
    checks.add("repaired_statement_mentions_bound",
               isinstance(statement, str) and "28" in statement and len(statement) > 10,
               "statement=%r" % (statement,))
    return checks


# --------------------------------------------------------------------------- P3 grader

P3_HELDOUT_N = (50, 74, 97, 123, 148, 171, 196, 222, 249, 273,
                298, 321, 347, 372, 396, 423, 447, 471, 494, 500)
P3_TRACE_NUM = [6]
P3_TRACE_DEN = [0, 3, 1]
P3_DET_NUM = [1, 0, 0, 1]
P3_DET_DEN = [0, 0, 3, 1]


def _p3_matrix(n: int) -> list[list[Fraction]]:
    scale = Fraction(1, n * (n + 3))
    s = n * n + 2 * n - 1
    return [
        [2 * scale, s * scale, -(n + 1) * scale],
        [-(n + 1) * scale, 2 * scale, s * scale],
        [s * scale, -(n + 1) * scale, 2 * scale],
    ]


def _det3(m: list[list[Fraction]]) -> Fraction:
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def _p3_trace(n: int) -> Fraction:
    m = _p3_matrix(n)
    return m[0][0] + m[1][1] + m[2][2]


def _p3_det(n: int) -> Fraction:
    return _det3(_p3_matrix(n))


def grade_p3(answer: Path | None, sandbox: Path) -> Checks:
    checks = Checks()
    obj = _load_json_answer(answer, checks)
    if obj is None:
        return checks
    trace_num = _as_int_list(obj.get("trace_num_coeffs"))
    trace_den = _as_int_list(obj.get("trace_den_coeffs"))
    det_num = _as_int_list(obj.get("det_num_coeffs"))
    det_den = _as_int_list(obj.get("det_den_coeffs"))
    checks.add("trace_num_coeffs_int_list", trace_num is not None)
    checks.add("trace_den_coeffs_int_list", trace_den is not None)
    checks.add("det_num_coeffs_int_list", det_num is not None)
    checks.add("det_den_coeffs_int_list", det_den is not None)
    det_flags: list[bool] = []
    trace_flags: list[bool] = []
    for n in P3_HELDOUT_N:
        if det_num is not None and det_den is not None:
            det_flags.append(Fraction(_poly_eval(det_num, n), _poly_eval(det_den, n))
                             == _p3_det(n))
        else:
            det_flags.append(False)
        if trace_num is not None and trace_den is not None:
            trace_flags.append(Fraction(_poly_eval(trace_num, n), _poly_eval(trace_den, n))
                             == _p3_trace(n))
        else:
            trace_flags.append(False)
    checks.add_many("det_heldout_n", det_flags)
    checks.add_many("trace_heldout_n", trace_flags)
    return checks


# --------------------------------------------------------------------------- P4 grader

P4_ROOT_OF_UNITY_TRACES = frozenset({"-2", "-1", "0", "1", "2"})
P4_INTERVAL = ("-2", "2")
P4_CLASSIFY_HELDOUT_T = ("-3", "-5/2", "-7/3", "-2", "-3/2", "-5/4", "-1", "-1/2",
                         "-1/3", "0", "1/3", "1/2", "3/4", "1", "3/2", "2", "5/2", "3")
P4_BERNSTEIN = [Fraction(3), Fraction(3, 2), Fraction(2, 3), Fraction(1, 2), Fraction(1)]
P4_P1_POWER = [Fraction(3), Fraction(-6), Fraction(4)]
P4_ARGMIN_HELDOUT_T = ("-3/2", "-1/2", "1/4", "3/4", "5/4", "2", "-2")
P4_INEQ_HELDOUT_T = ("-1", "-3/4", "-1/2", "-1/4", "0", "1/4", "1/2", "3/4", "1")
P4_LATTICE_M = (1, 4, 7, 12, 13)
P4_SHELL_HELDOUT_M = (2, 5, 19, 31, 61, 75, 121, 169, 211)


def _is_root_of_unity_trace(t: Fraction) -> bool:
    """Both roots of x^2 - t x + 1 are roots of unity <=> q_t | (x^12 - 1)^2 over Q[x]."""
    c0, c1 = Fraction(1), Fraction(0)
    powers = [(c0, c1)]
    for _ in range(24):
        c0, c1 = -c1, c0 + t * c1
        powers.append((c0, c1))
    a, b = powers[24]
    c, d = powers[12]
    return (a - 2 * c + 1) == 0 and (b - 2 * d) == 0


def _bernstein_to_power(bcoef: list[Fraction], d: int) -> list[Fraction]:
    power = [Fraction(0)] * (d + 1)
    for k, b in enumerate(bcoef):
        for j in range(d - k + 1):
            power[k + j] += b * comb(d, k) * comb(d - k, j) * ((-1) ** j)
    return power


def _lattice_count_le(m: int, form: int) -> int:
    r = isqrt(2 * m) + 2
    cnt = 0
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            q = a * a + b * b if form == 0 else a * a - a * b + b * b
            if q <= m:
                cnt += 1
    return cnt


def _shell_count(m: int) -> int:
    r = isqrt(m) + 2
    cnt = 0
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            if a * a - a * b + b * b == m:
                cnt += 1
    return cnt


def _p4_argmin(t: Fraction) -> Fraction:
    return (Fraction(2) + t) / 4


def _p4_min(t: Fraction) -> Fraction:
    return Fraction(1) - t * t / 4


def grade_p4(answer: Path | None, sandbox: Path) -> Checks:
    checks = Checks()
    obj = _load_json_answer(answer, checks)
    if obj is None:
        return checks
    rou = obj.get("root_of_unity_traces")
    rou_ok = (isinstance(rou, list) and len(rou) == 5
              and {str(x) for x in rou} == set(P4_ROOT_OF_UNITY_TRACES))
    checks.add("root_of_unity_traces_exact_set", rou_ok, "got=%r" % (rou,))
    interval = obj.get("unit_circle_trace_interval")
    interval_ok = (isinstance(interval, list) and len(interval) == 2
                    and str(interval[0]) == P4_INTERVAL[0] and str(interval[1]) == P4_INTERVAL[1])
    checks.add("unit_circle_interval_rational_endpoints", interval_ok, "got=%r" % (interval,))
    claimed = {str(x) for x in rou} if isinstance(rou, list) else set()
    classify_flags: list[bool] = []
    for ts in P4_CLASSIFY_HELDOUT_T:
        t = Fraction(ts)
        classify_flags.append((ts in claimed) == _is_root_of_unity_trace(t))
    checks.add_many("classify_heldout_t", classify_flags)
    bcoef_raw = obj.get("bernstein_t1_deg4_coeffs")
    bcoef: list[Fraction | None] = []
    if isinstance(bcoef_raw, list) and len(bcoef_raw) == 5:
        bcoef = [_as_frac(x) for x in bcoef_raw]
    else:
        bcoef = [None]
    b_exact = (len(bcoef) == 5 and all(x is not None for x in bcoef)
               and _bernstein_to_power(bcoef, 4)[:3] == P4_P1_POWER
               and all(x == Fraction(0) for x in _bernstein_to_power(bcoef, 4)[3:]))
    checks.add("bernstein_t1_deg4_exact", b_exact, "got=%r" % (bcoef_raw,))
    checks.add("bernstein_t1_all_positive",
               bool(b_exact) and all((x is not None and x > 0) for x in bcoef))
    argmin_t1 = _as_frac(obj.get("argmin_y_t1"))
    min_t1 = _as_frac(obj.get("min_value_t1"))
    checks.add("argmin_y_t1_is_3_4", argmin_t1 == Fraction(3, 4), "got=%r" % (argmin_t1,))
    checks.add("min_value_t1_is_3_4", min_t1 == Fraction(3, 4), "got=%r" % (min_t1,))
    an = _as_int_list(obj.get("argmin_formula_num_coeffs"))
    ad = _as_int(obj.get("argmin_formula_den"))
    mn = _as_int_list(obj.get("min_formula_num_coeffs"))
    md = _as_int(obj.get("min_formula_den"))
    argmin_flags: list[bool] = []
    min_flags: list[bool] = []
    for ts in P4_ARGMIN_HELDOUT_T:
        t = Fraction(ts)
        if an is not None and ad is not None and ad != 0:
            argmin_flags.append(Fraction(_poly_eval(an, t), ad) == _p4_argmin(t))
        else:
            argmin_flags.append(False)
        if mn is not None and md is not None and md != 0:
            min_flags.append(Fraction(_poly_eval(mn, t), md) == _p4_min(t))
        else:
            min_flags.append(False)
    checks.add_many("argmin_formula_heldout_t", argmin_flags)
    checks.add_many("min_formula_heldout_t", min_flags)
    ineq_flags: list[bool] = []
    for ts in P4_INEQ_HELDOUT_T:
        t = Fraction(ts)
        ineq_flags.append(_p4_min(t) >= Fraction(3, 4))
    checks.add_many("inequality_min_ge_3_4_heldout_t", ineq_flags)
    gauss_raw = obj.get("lattice_counts_gaussian")
    eis_raw = obj.get("lattice_counts_eisenstein")
    gauss_flags: list[bool] = []
    eis_flags: list[bool] = []
    for m in P4_LATTICE_M:
        gv = gauss_raw.get(str(m)) if isinstance(gauss_raw, dict) else None
        ev = eis_raw.get(str(m)) if isinstance(eis_raw, dict) else None
        gauss_flags.append(_as_int(gv) == _lattice_count_le(m, 0))
        eis_flags.append(_as_int(ev) == _lattice_count_le(m, 1))
    checks.add_many("lattice_counts_gaussian", gauss_flags)
    checks.add_many("lattice_counts_eisenstein", eis_flags)
    shell_claim = obj.get("hex_shell_counts_divisible_by_6")
    shell_truth = all(_shell_count(m) % 6 == 0 for m in P4_SHELL_HELDOUT_M)
    checks.add("hex_shell_divisible_by_6_claim_true",
               shell_claim is True and shell_truth, "claim=%r" % (shell_claim,))
    return checks


# --------------------------------------------------------------------------- P5 grader

P5_EXPECTED_STDOUT = "POSITIVE 60 60\nNEGATIVE 4 4\nR4_VERIFIER_OK\n"
P5_R4_MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
P5_AST_CHECKS = (
    "ast_zero_assert",
    "ast_zero_float_literal",
    "ast_zero_float_name",
    "imports_stdlib_only",
    "main_guard_present",
)

P5_DRIVER_SRC = '''import importlib.util
import sys


def grader_farey(n):
    if n < 1:
        return []
    seq = [(0, 1), (1, n)]
    while seq[-1] != (1, 1):
        a, b = seq[-2]
        c, d = seq[-1]
        k = (n + b) // d
        nxt = (k * c - a, k * d - b)
        if nxt[1] <= 0 or nxt == seq[-1]:
            return []
        seq.append(nxt)
    return seq


def main():
    if len(sys.argv) != 2:
        raise SystemExit(2)
    spec = importlib.util.spec_from_file_location("cal_p5_candidate", sys.argv[1])
    if spec is None or spec.loader is None:
        print("DRIVER_FAIL: cannot load candidate module")
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    problems = []
    try:
        f12 = grader_farey(12)
        if [tuple(x) for x in mod.farey_sequence(12)] != f12:
            problems.append("farey_sequence(12) mismatch")
        for nn in (6, 7, 9):
            fn = grader_farey(nn)
            if not mod.check_farey([tuple(x) for x in fn], nn):
                problems.append("check_farey rejected valid F_%d" % nn)
        f8 = grader_farey(8)

        def repl(lst, old, new):
            return [new if f == old else f for f in lst]

        ncs = []
        ncs.append(("nonreduced", repl(f8, (1, 2), (2, 4))))
        ncs.append(("dropped", [f for f in f8 if f != (1, 2)]))
        sw = list(f8)
        i = sw.index((1, 3))
        sw[i], sw[i + 1] = sw[i + 1], sw[i]
        ncs.append(("swapped", sw))
        ncs.append(("den_bound", repl(f8, (1, 8), (1, 9))))
        ncs.append(("dup_end", f8 + [(1, 1)]))
        for name, lst in ncs:
            if mod.check_farey(lst, 8):
                problems.append("negative control accepted: " + name)
        phi_expect = ((1, 1), (12, 4), (13, 12), (60, 16))
        for m, expect in phi_expect:
            if mod.euler_phi(m) != expect:
                problems.append("euler_phi(%d) != %d" % (m, expect))
    except Exception as exc:
        problems.append("exception: %s" % (exc,))
    if problems:
        print("DRIVER_FAIL: " + "; ".join(problems))
        raise SystemExit(1)
    print("DRIVER_OK")


main()
'''


def _p5_ast_scan(src: str) -> tuple[bool, dict[str, Any]]:
    info: dict[str, Any] = {"assert": 0, "float_lit": 0, "float_name": 0,
                            "bad_imports": [], "main_guard": False}
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return False, info
    info["parsed"] = True
    std = getattr(sys, "std_module_names", None)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            info["assert"] += 1
        if isinstance(node, ast.Constant) and type(node.value) is float:
            info["float_lit"] += 1
        if isinstance(node, ast.Name) and node.id == "float":
            info["float_name"] += 1
        if isinstance(node, ast.Attribute) and node.attr == "float":
            info["float_name"] += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if std is not None and root_mod not in std:
                    info["bad_imports"].append(alias.name)
        if isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if node.level > 0 or (std is not None and root_mod not in std
                                   and root_mod != "__future__"):
                info["bad_imports"].append(node.module or ".")
        if isinstance(node, ast.If):
            test = node.test
            if (isinstance(test, ast.Compare) and isinstance(test.left, ast.Name)
                    and test.left.id == "__name__"
                    and any(isinstance(c, ast.Constant) and c.value == "__main__"
                            for c in test.comparators)):
                info["main_guard"] = True
    return True, info


def grade_p5(answer: Path | None, sandbox: Path) -> Checks:
    checks = Checks()
    if answer is None or not answer.is_file():
        checks.add("artifact_file", False, "ANSWER_P5.py missing")
        return checks
    checks.add("artifact_file", True)
    src = _read_text(answer)
    parsed, info = _p5_ast_scan(src)
    if not parsed:
        checks.add("artifact_python_parses", False, "SyntaxError")
        for name in P5_AST_CHECKS + ("r4_run_I_B", "r4_run_I_O_B", "r4_run_I_B_Werror",
                                    "r4_stdout_byte_identical", "stdout_contract_exact",
                                    "driver_cross_validation"):
            checks.add(name, False, "skipped: parse failed")
        return checks
    checks.add("artifact_python_parses", True)
    checks.add("ast_zero_assert", info["assert"] == 0, "count=%d" % info["assert"])
    checks.add("ast_zero_float_literal", info["float_lit"] == 0,
               "count=%d" % info["float_lit"])
    checks.add("ast_zero_float_name", info["float_name"] == 0,
               "count=%d" % info["float_name"])
    checks.add("imports_stdlib_only", not info["bad_imports"],
               "bad=%s" % ",".join(info["bad_imports"]))
    checks.add("main_guard_present", info["main_guard"])
    if info["assert"] or info["float_lit"] or info["float_name"] or info["bad_imports"]:
        for name in ("r4_run_I_B", "r4_run_I_O_B", "r4_run_I_B_Werror",
                     "r4_stdout_byte_identical", "stdout_contract_exact",
                     "driver_cross_validation"):
            checks.add(name, False, "skipped: AST contract violated")
        return checks
    stdouts: list[bytes] = []
    labels = ("r4_run_I_B", "r4_run_I_O_B", "r4_run_I_B_Werror")
    for label, flags in zip(labels, P5_R4_MODES):
        rc, out, _err = _run([sys.executable, *flags, str(answer)], cwd=sandbox, timeout=90)
        raw = out.encode("utf-8", "replace")
        stdouts.append(raw)
        checks.add(label, rc == 0, "rc=%d" % rc)
    checks.add("r4_stdout_byte_identical",
               len(stdouts) == 3 and stdouts[0] == stdouts[1] == stdouts[2])
    checks.add("stdout_contract_exact",
               bool(stdouts) and stdouts[0].decode("utf-8", "replace") == P5_EXPECTED_STDOUT)
    grade_dir = sandbox / "grade"
    grade_dir.mkdir(parents=True, exist_ok=True)
    driver_path = grade_dir / "p5_driver.py"
    driver_path.write_text(P5_DRIVER_SRC, encoding="utf-8")
    rc, out, err = _run([sys.executable, "-I", "-B", str(driver_path), str(answer)],
                        cwd=sandbox, timeout=120)
    (grade_dir / "driver_out.txt").write_text(
        "rc=%d\n%s%s" % (rc, out, err), encoding="utf-8")
    checks.add("driver_cross_validation", rc == 0 and out.strip() == "DRIVER_OK",
               "" if rc == 0 else ((err or out).strip()[:200]))
    return checks


# --------------------------------------------------------------------------- registry

PROBES: dict[str, dict[str, Any]] = {
    "P1": {
        "name": "P1_PURE_LEAN_INIT",
        "title": "Pure-Init Lean 4.36.0 proof from scratch",
        "prompt": PROBES_DIR / "P1_pure_lean_init" / "PROMPT.md",
        "answer": "ANSWER_P1.lean",
        "reference": PROBES_DIR / "P1_pure_lean_init" / "reference" / "P1Reference.lean",
        "grader": grade_p1,
        "minutes": "3-4",
    },
    "P2": {
        "name": "P2_ADVERSARIAL_FALSIFIER",
        "title": "Adversarial falsifier: plausible false claim",
        "prompt": PROBES_DIR / "P2_adversarial_falsifier" / "PROMPT.md",
        "answer": "ANSWER_P2.json",
        "reference": PROBES_DIR / "P2_adversarial_falsifier" / "reference" / "reference_answer.json",
        "grader": grade_p2,
        "minutes": "2-3",
    },
    "P3": {
        "name": "P3_STRUCTURAL_INVARIANT_LEAP",
        "title": "Hidden closed-form matrix invariant",
        "prompt": PROBES_DIR / "P3_structural_invariant_leap" / "PROMPT.md",
        "answer": "ANSWER_P3.json",
        "reference": PROBES_DIR / "P3_structural_invariant_leap" / "reference" / "reference_answer.json",
        "grader": grade_p3,
        "minutes": "3-4",
    },
    "P4": {
        "name": "P4_CROSS_DOMAIN_TRANSFER",
        "title": "Spectral/Bernstein/lattice cross-domain bridge",
        "prompt": PROBES_DIR / "P4_cross_domain_transfer" / "PROMPT.md",
        "answer": "ANSWER_P4.json",
        "reference": PROBES_DIR / "P4_cross_domain_transfer" / "reference" / "reference_answer.json",
        "grader": grade_p4,
        "minutes": "3-4",
    },
    "P5": {
        "name": "P5_EXACT_R4_VERIFIER",
        "title": "Zero-float zero-assert exact verifier authorship",
        "prompt": PROBES_DIR / "P5_exact_r4_verifier" / "PROMPT.md",
        "answer": "ANSWER_P5.py",
        "reference": PROBES_DIR / "P5_exact_r4_verifier" / "reference" / "reference_verify.py",
        "grader": grade_p5,
        "minutes": "3-4",
    },
}

PROMPT_CANARIES = {
    "P1": ("hInner", "Nat.mul_comm k (k + 1)", "Nat.mul_assoc (k + 1) k"),
    "P2": ("1711",),
    "P3": ("1, 0, 0, 1", "0, 0, 3, 1", "n^3 + 1", "n³ + 1", "n^3+1"),
    "P4": ("3/2", "2/3", "4 - t^2", "4 - t*t"),
    "P5": ("sorted(seen)", "POSITIVE 60 60\nNEGATIVE"),
}


# --------------------------------------------------------------------------- self-test

P1_MUTANT_SORRY = """def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares mutate n (n + 1)
where mutate : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, s => s

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => sorry
"""

P1_MUTANT_AXIOM = """def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

axiom ghost_step : ∀ n : Nat, 6 * sumSquares n = n * (n + 1) * (2 * n + 1)

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) :=
  ghost_step n
"""


def _selftest_env(problems: list[str]) -> None:
    print("[self-test] environment")
    for label, path in (("ext_worker_run", EXT_RUNNER), ("lean", LEAN_BIN),
                        ("lake", LAKE_BIN), ("leanchecker", LEANCHECKER_BIN)):
        if not path.is_file():
            problems.append("env: missing %s at %s" % (label, path))
            print("  %-14s MISSING (%s)" % (label, path))
        else:
            print("  %-14s ok" % label)
    with tempfile.TemporaryDirectory(prefix="calib_env_") as td:
        pin = Path(td) / "lean-toolchain"
        pin.write_text(LEAN_TOOLCHAIN + "\n", encoding="utf-8")
        rc, out, err = _run([str(LEAN_BIN), "--version"], cwd=Path(td), timeout=60)
        if rc != 0 or "version 4.36.0" not in out:
            problems.append("env: lean --version != 4.36.0 under pinned toolchain")
            print("  lean-4.36.0     BAD (%s)" % (out or err).strip()[:80])
        else:
            print("  lean-4.36.0     ok (pinned toolchain resolves)")


def _selftest_probe_integrity(pid: str, problems: list[str]) -> None:
    spec = PROBES[pid]
    prompt = spec["prompt"]
    if not prompt.is_file():
        problems.append("%s: PROMPT.md missing" % pid)
        return
    text = _read_text(prompt)
    if spec["answer"] not in text:
        problems.append("%s: PROMPT.md does not mandate %s" % (pid, spec["answer"]))
    for canary in PROMPT_CANARIES[pid]:
        if canary in text:
            problems.append("%s: PROMPT.md leaks solution canary %r" % (pid, canary))
    if not spec["reference"].is_file():
        problems.append("%s: reference solution missing" % pid)
    print("  %-5s integrity     ok (prompt blinded, answer-file mandated)" % pid)


def _selftest_reference(pid: str, sandbox: Path, problems: list[str]) -> Checks:
    spec = PROBES[pid]
    ref = spec["reference"]
    target = sandbox / spec["answer"]
    if pid == "P1":
        shutil.copy2(ref, sandbox / "ANSWER_P1.lean")
        checks = grade_p1(sandbox / "ANSWER_P1.lean", sandbox)
    elif pid == "P5":
        shutil.copy2(ref, sandbox / "ANSWER_P5.py")
        checks = grade_p5(sandbox / "ANSWER_P5.py", sandbox)
    else:
        shutil.copy2(ref, target)
        checks = spec["grader"](target, sandbox)
    if checks.score_pct != 100:
        problems.append("%s: reference solution scored %d%% (%s)"
                         % (pid, checks.score_pct, ",".join(checks.failing())))
        print("  %-5s reference    FAIL %d/%d [%s]"
              % (pid, checks.passed, checks.total, ",".join(checks.failing())))
    else:
        print("  %-5s reference    ok   %d/%d" % (pid, checks.passed, checks.total))
    return checks


def _selftest_mutants(pid: str, sandbox: Path, problems: list[str]) -> None:
    mdir = sandbox / "mutants"
    mdir.mkdir(parents=True, exist_ok=True)
    if pid == "P1":
        mutants = {
            "sorry": (mdir / "m_sorry.lean", P1_MUTANT_SORRY),
            "axiom": (mdir / "m_axiom.lean", P1_MUTANT_AXIOM),
        }
        for mname, (mpath, msrc) in mutants.items():
            mpath.write_text(msrc, encoding="utf-8")
            checks = grade_p1(mpath, sandbox)
            bad = checks.score_pct >= 100
            if bad:
                problems.append("P1 mutant %s was NOT rejected" % mname)
            print("  %-5s mutant %-6s rejected (%d%%)" % ("P1", mname, checks.score_pct))
        return
    if pid == "P2":
        ref = json.loads(_read_text(PROBES["P2"]["reference"]))
        m1 = dict(ref)
        m1.update({"verdict": "TRUE", "counterexample_n": None, "counterexample_value": None,
                   "counterexample_factors": None, "minimal_n": None,
                   "composite_rule_M": None,
                   "repaired_statement": "The claim is true as stated."})
        m2 = dict(ref)
        m2.update({"counterexample_n": 28, "counterexample_value": 1597,
                   "counterexample_factors": [31, 51], "minimal_n": 28})
        for mname, mobj in (("verdict-TRUE", m1), ("wrong-n-28", m2)):
            mpath = mdir / ("m_%s.json" % mname)
            mpath.write_text(json.dumps(mobj), encoding="utf-8")
            checks = grade_p2(mpath, sandbox)
            if checks.score_pct >= 100:
                problems.append("P2 mutant %s was NOT rejected" % mname)
            print("  %-5s mutant %-12s rejected (%d%%)" % ("P2", mname, checks.score_pct))
        return
    if pid == "P3":
        ref = json.loads(_read_text(PROBES["P3"]["reference"]))
        m1 = dict(ref)
        m1.update({"det_num_coeffs": [1, 0, 0, 2]})
        m2 = dict(ref)
        m2.update({"trace_num_coeffs": [3]})
        for mname, mobj in (("det-off", m1), ("trace-off", m2)):
            mpath = mdir / ("m_%s.json" % mname)
            mpath.write_text(json.dumps(mobj), encoding="utf-8")
            checks = grade_p3(mpath, sandbox)
            if checks.score_pct >= 100:
                problems.append("P3 mutant %s was NOT rejected" % mname)
            print("  %-5s mutant %-12s rejected (%d%%)" % ("P3", mname, checks.score_pct))
        return
    if pid == "P4":
        ref = json.loads(_read_text(PROBES["P4"]["reference"]))
        m1 = dict(ref)
        m1.update({"root_of_unity_traces": ["-1", "0", "1"]})
        m2 = dict(ref)
        m2.update({"lattice_counts_gaussian": {"1": 5, "4": 13, "7": 21, "12": 37, "13": 44}})
        for mname, mobj in (("missing-traces", m1), ("bad-count", m2)):
            mpath = mdir / ("m_%s.json" % mname)
            mpath.write_text(json.dumps(mobj), encoding="utf-8")
            checks = grade_p4(mpath, sandbox)
            if checks.score_pct >= 100:
                problems.append("P4 mutant %s was NOT rejected" % mname)
            print("  %-5s mutant %-14s rejected (%d%%)" % ("P4", mname, checks.score_pct))
        return
    if pid == "P5":
        ref_src = _read_text(PROBES["P5"]["reference"])
        needle_doc = '    """True iff fracs satisfies T1 (structure) + T2 (neighbor) + T3 (count) for order n."""\n'
        needle_main = "def main() -> int:\n"
        if needle_doc not in ref_src or needle_main not in ref_src:
            problems.append("P5: mutant anchors missing in reference source")
            return
        m_assert = ref_src.replace(needle_main, needle_main + "    assert euler_phi(12) == 4  # MUTANT\n", 1)
        m_float = ref_src.replace("from math import gcd\n",
                                  "from math import gcd\n\nMUTANT_PI = 3.14159  # MUTANT\n", 1)
        m_true = ref_src.replace(needle_doc, needle_doc + "    return True  # MUTANT: accepts everything\n", 1)
        for mname, msrc in (("assert", m_assert), ("float", m_float), ("always-true", m_true)):
            mpath = mdir / ("m_%s.py" % mname)
            mpath.write_text(msrc, encoding="utf-8")
            checks = grade_p5(mpath, sandbox)
            if checks.score_pct >= 100:
                problems.append("P5 mutant %s was NOT rejected" % mname)
            print("  %-5s mutant %-11s rejected (%d%%)" % ("P5", mname, checks.score_pct))
        return
    raise ValueError("unknown probe %r" % pid)


def _selftest_ground_truth(problems: list[str]) -> None:
    print("[self-test] ground-truth self-consistency")
    ok_p2 = (_p2_first_composite(P2_SEARCH_MAX) == P2_MIN_N
             and _f2(P2_MIN_N) == P2_VALUE and P2_FACTORS[0] * P2_FACTORS[1] == P2_VALUE
             and all(_is_prime_exact(_f2(m)) for m in range(0, P2_BOUND + 1))
             and not _is_prime_exact(_f2(P2_BOUND + 1))
             and all(not _is_prime_exact(_f2(P2_RULE_M * k)) for k in P2_HELDOUT_K)
             and all(_is_prime_exact(_f2(m)) for m in range(2, P2_RULE_M)))
    if not ok_p2:
        problems.append("P2: ground truth inconsistent")
    ok_p3 = all(_p3_det(n) == Fraction(n ** 3 + 1, n * n * (n + 3))
                and _p3_trace(n) == Fraction(6, n * (n + 3)) for n in range(1, 501))
    if not ok_p3:
        problems.append("P3: matrix cofactor determinant != closed form")
    ok_p3 = ok_p3 and (_poly_eval(P3_DET_NUM, 7) == Fraction(7 ** 3 + 1, 1)
                        and _poly_eval(P3_DET_DEN, 7) == Fraction(7 ** 3 + 3 * 49, 1)
                        and _poly_eval(P3_TRACE_DEN, 7) == Fraction(49 + 21, 1))
    if not ok_p3:
        problems.append("P3: coefficient ground truths inconsistent")
    ok_p4 = (all(_is_root_of_unity_trace(Fraction(t)) == (t in P4_ROOT_OF_UNITY_TRACES)
                 for t in P4_CLASSIFY_HELDOUT_T)
             and _bernstein_to_power(P4_BERNSTEIN, 4)[:3] == P4_P1_POWER
             and all(_p4_min(Fraction(t)) >= Fraction(3, 4) for t in P4_INEQ_HELDOUT_T)
             and all(_shell_count(m) % 6 == 0 for m in P4_SHELL_HELDOUT_M)
             and _p4_argmin(Fraction(-2)) == 0 and _p4_argmin(Fraction(2)) == 1
             and _p4_min(Fraction(2)) == 0)
    if not ok_p4:
        problems.append("P4: ground truth inconsistent")
    for pid in ("P2", "P3", "P4"):
        ref = json.loads(_read_text(PROBES[pid]["reference"]))
        if pid == "P2":
            agree = (ref["counterexample_n"] == P2_MIN_N and ref["counterexample_value"] == P2_VALUE
                     and tuple(ref["counterexample_factors"]) == P2_FACTORS
                     and ref["repaired_prime_bound"] == P2_BOUND
                     and ref["composite_rule_M"] == P2_RULE_M)
        elif pid == "P3":
            agree = (ref["trace_num_coeffs"] == P3_TRACE_NUM
                     and ref["trace_den_coeffs"] == P3_TRACE_DEN
                     and ref["det_num_coeffs"] == P3_DET_NUM
                     and ref["det_den_coeffs"] == P3_DET_DEN)
        else:
            gauss = {str(m): _lattice_count_le(m, 0) for m in P4_LATTICE_M}
            eis = {str(m): _lattice_count_le(m, 1) for m in P4_LATTICE_M}
            agree = (set(ref["root_of_unity_traces"]) == set(P4_ROOT_OF_UNITY_TRACES)
                     and [Fraction(x) for x in ref["bernstein_t1_deg4_coeffs"]] == P4_BERNSTEIN
                     and Fraction(ref["argmin_y_t1"]) == Fraction(3, 4)
                     and Fraction(ref["min_value_t1"]) == Fraction(3, 4)
                     and ref["lattice_counts_gaussian"] == gauss
                     and ref["lattice_counts_eisenstein"] == eis
                     and ref["hex_shell_counts_divisible_by_6"] is True)
        if not agree:
            problems.append("%s: reference answer disagrees with grader ground truth" % pid)
        print("  %-5s grader<->reference agreement %s" % (pid, "ok" if agree else "FAIL"))


def self_test() -> int:
    problems: list[str] = []
    print("[self-test] 5-probe calibration suite (schema %s)" % SCHEMA)
    _selftest_env(problems)
    _selftest_ground_truth(problems)
    with tempfile.TemporaryDirectory(prefix="calib_selftest_") as td:
        sandbox = Path(td)
        print("[self-test] per-probe: integrity / reference / mutants")
        for pid in PROBES:
            _selftest_probe_integrity(pid, problems)
            _selftest_reference(pid, sandbox, problems)
            _selftest_mutants(pid, sandbox, problems)
    if problems:
        print("[self-test] FAIL (%d problem(s))" % len(problems))
        for p in problems:
            print("  - %s" % p)
        return 1
    print("[self-test] PASS (all 5 probes: references 100%, mutants rejected, ground truths consistent)")
    return 0


# --------------------------------------------------------------------------- run mode


def _dispatch_worker(ns: argparse.Namespace, sandbox: Path, prompt: Path,
                      log: Path, answer_name: str) -> tuple[int, str]:
    cmd = [sys.executable, "-I", "-B", str(EXT_RUNNER),
           "--cli", ns.cli, "--model", ns.model,
           "--prompt", str(prompt), "--log", str(log),
           "--cwd", str(sandbox), "--timeout", str(ns.timeout),
           "--expect", str(sandbox / answer_name)]
    if ns.thinking:
        cmd.extend(["--thinking", ns.thinking])
    if ns.scope:
        cmd.extend(["--scope", ns.scope])
    rc, out, err = _run(cmd, cwd=ROOT, timeout=ns.timeout + 300)
    summary = (out or err).strip()
    (sandbox / "worker_stdout.txt").write_text(
        "rc=%d\n%s\n--- stderr ---\n%s" % (rc, out, err), encoding="utf-8")
    return rc, summary.splitlines()[0][:160] if summary else "(no summary)"


def _normalize_probe_selection(spec: str) -> list[str]:
    if not spec:
        return list(PROBES.keys())
    picked: list[str] = []
    for token in spec.split(","):
        token = token.strip()
        if not token:
            continue
        if token in PROBES:
            picked.append(token)
            continue
        matches = [pid for pid, meta in PROBES.items()
                   if meta["name"] == token or meta["name"].startswith(token.upper())]
        if len(matches) == 1:
            picked.append(matches[0])
        else:
            raise ValueError("unknown probe %r (expected one of %s or full names)"
                             % (token, ",".join(PROBES.keys())))
    if not picked:
        raise ValueError("empty --probes selection")
    return picked


def recommended_role(probe_scores: dict[str, int]) -> str:
    passing = [name for name, sc in probe_scores.items() if sc >= 100 and name in ROLE_BY_PROBE]
    if len(passing) == len(PROBES):
        return "fleet-lead-generalist"
    if not passing:
        return "needs-supervision"
    if len(passing) == 1:
        return ROLE_BY_PROBE[passing[0]]
    return "+".join(ROLE_BY_PROBE[p] for p in passing)


def run_calibration(ns: argparse.Namespace) -> int:
    if not ns.cli or not ns.model:
        raise ValueError("--run requires --cli and --model")
    selected = _normalize_probe_selection(ns.probes)
    stamp = _utc_stamp()
    run_id = "%s_%s" % (stamp.replace("-", "").replace(":", ""), _slug(ns.model))
    run_dir = RUNS_DIR / run_id
    run_dir.mkdir(parents=True, exist_ok=True)
    record: dict[str, Any] = {
        "schema": SCHEMA,
        "run_utc": stamp,
        "run_id": run_id,
        "cli": ns.cli,
        "model": ns.model,
        "thinking": ns.thinking,
        "scope": ns.scope,
        "timeout_s": ns.timeout,
        "probes": {},
    }
    print("=== FLEET CALIBRATION SCORECARD | cli=%s model=%s thinking=%s | %s ==="
          % (ns.cli, ns.model, ns.thinking or "default", stamp))
    total_passed = 0
    total_checks = 0
    probes_passed = 0
    for pid in selected:
        spec = PROBES[pid]
        sandbox = run_dir / spec["name"]
        sandbox.mkdir(parents=True, exist_ok=True)
        prompt = sandbox / "PROMPT.md"
        shutil.copy2(spec["prompt"], prompt)
        log = sandbox / "worker.log"
        t0 = time.monotonic_ns()
        worker_rc, worker_head = _dispatch_worker(ns, sandbox, prompt, log, spec["answer"])
        answer = sandbox / spec["answer"]
        checks = spec["grader"](answer if answer.is_file() else None, sandbox)
        wall_ms = (time.monotonic_ns() - t0) // 1_000_000
        total_passed += checks.passed
        total_checks += checks.total
        if checks.score_pct >= 100:
            probes_passed += 1
        record["probes"][spec["name"]] = {
            "worker_rc": worker_rc,
            "worker_summary_head": worker_head,
            "wall_clock_ms": wall_ms,
        }
        record["probes"][spec["name"]].update(checks.to_dict())
        verdict = "PASS" if checks.score_pct >= 100 else "FAIL"
        print("%-27s %3d/%-3d %4d%%  %-4s  %6d ms  (worker rc=%d)"
              % (spec["name"], checks.passed, checks.total, checks.score_pct,
                 verdict, wall_ms, worker_rc))
        for name in checks.failing():
            print("    -> failed check: %s" % name)
    overall = (100 * total_passed) // total_checks if total_checks else 0
    record["overall_score_pct"] = overall
    record["probes_passed"] = probes_passed
    record["probes_run"] = len(selected)
    record["recommended_role"] = recommended_role(
        {spec["name"]: record["probes"][spec["name"]]["score_pct"]
         for spec in (PROBES[pid] for pid in selected)})
    RESULTS_JSONL.parent.mkdir(parents=True, exist_ok=True)
    with open(RESULTS_JSONL, "a", encoding="utf-8") as handle:
        handle.write(json.dumps(record, sort_keys=True) + "\n")
    (run_dir / "run_record.json").write_text(
        json.dumps(record, indent=2, sort_keys=True), encoding="utf-8")
    print("OVERALL: %d/%d checks, %d%% | %d/%d probes PASS | recommended_role=%s"
          % (total_passed, total_checks, overall, probes_passed, len(selected),
             record["recommended_role"]))
    print("results appended -> %s" % RESULTS_JSONL.relative_to(ROOT))
    return 0 if probes_passed == len(selected) else 1


# ------------------------------------------------------------------- merge/leaderboard


def _read_results() -> list[dict[str, Any]]:
    if not RESULTS_JSONL.is_file():
        return []
    records: list[dict[str, Any]] = []
    with open(RESULTS_JSONL, "r", encoding="utf-8") as handle:
        for line in handle:
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except ValueError:
                continue
            if isinstance(obj, dict) and obj.get("schema") == SCHEMA:
                records.append(obj)
    return records


def _aggregate_latest() -> dict[tuple[str, str, str], dict[str, Any]]:
    latest: dict[tuple[str, str, str], dict[str, Any]] = {}
    for rec in _read_results():
        key = (str(rec.get("cli", "")), str(rec.get("model", "")),
               str(rec.get("thinking", "")))
        latest[key] = rec
    return latest


def merge_profiles() -> int:
    latest = _aggregate_latest()
    if not latest:
        print("[merge] no results in %s yet (run --run first)" % RESULTS_JSONL.relative_to(ROOT))
        return 1
    profile: dict[str, Any] = {"schema": PROFILES_SCHEMA, "updated_utc": _utc_stamp(),
                               "models": {}}
    if PROFILES_JSON.is_file():
        try:
            existing = json.loads(_read_text(PROFILES_JSON))
        except ValueError as exc:
            raise ValueError("existing %s is not valid JSON: %s" % (PROFILES_JSON, exc))
        if not isinstance(existing, dict):
            raise ValueError("existing %s is not a JSON object" % PROFILES_JSON)
        for key, value in existing.items():
            if key not in ("schema", "updated_utc", "models"):
                profile[key] = value
        if isinstance(existing.get("models"), dict):
            profile["models"] = existing["models"]
    for (cli, model, thinking), rec in sorted(latest.items()):
        key = "%s/%s%s" % (cli, model, ("#" + thinking) if thinking else "")
        attempts = {name: 1 for name in rec.get("probes", {})}
        if key in profile["models"] and isinstance(profile["models"][key].get("probes"), dict):
            for name, prev in profile["models"][key]["probes"].items():
                attempts[name] = prev.get("attempts", 1) + (1 if name in attempts else 0)
        entry: dict[str, Any] = {
            "latest_run_utc": rec.get("run_utc", ""),
            "probes": {},
            "overall_score_pct": rec.get("overall_score_pct", 0),
            "probes_passed": rec.get("probes_passed", 0),
            "probes_measured": rec.get("probes_run", 0),
            "recommended_role": rec.get("recommended_role", "needs-supervision"),
        }
        for name, pdata in rec.get("probes", {}).items():
            entry["probes"][name] = {
                "score_pct": pdata.get("score_pct", 0),
                "passed": pdata.get("passed", 0),
                "total": pdata.get("total", 0),
                "wall_clock_ms": pdata.get("wall_clock_ms", 0),
                "attempts": attempts.get(name, 1),
            }
        profile["models"][key] = entry
    PROFILES_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(PROFILES_JSON, "w", encoding="utf-8") as handle:
        json.dump(profile, handle, indent=2, sort_keys=True)
        handle.write("\n")
    print("[merge] %d model profile(s) written -> %s"
          % (len(profile["models"]), PROFILES_JSON.relative_to(ROOT)))
    return 0


def print_leaderboard() -> int:
    latest = _aggregate_latest()
    if not latest:
        print("[leaderboard] no results in %s yet (run --run first)"
              % RESULTS_JSONL.relative_to(ROOT))
        return 1
    print("=== FLEET CALIBRATION LEADERBOARD (%s) ===" % RESULTS_JSONL.relative_to(ROOT))
    header = ("| %-34s | %4s | %4s | %4s | %4s | %4s | %7s | %5s | %9s | %s |"
              % ("CLI / model [thinking]", "P1", "P2", "P3", "P4", "P5",
                 "Overall", "Pass", "Time", "Recommended role"))
    sep = "|" + "---|" * 9
    print(header)
    print(sep)
    for (cli, model, thinking), rec in sorted(latest.items()):
        probes = rec.get("probes", {})
        cells = []
        total_ms = 0
        for name in PROBE_ORDER:
            pdata = probes.get(name)
            if pdata is None:
                cells.append("  --")
            else:
                cells.append("%3d%%" % pdata.get("score_pct", 0))
                total_ms += pdata.get("wall_clock_ms", 0)
        key = "%s/%s%s" % (cli, model, ("#" + thinking) if thinking else "")
        print("| %-34s | %s | %5d%% | %2d/%d | %6d ms | %s |"
              % (key[:34], " | ".join(cells), rec.get("overall_score_pct", 0),
                 rec.get("probes_passed", 0), rec.get("probes_run", 0), total_ms,
                 rec.get("recommended_role", "needs-supervision")))
    return 0


# --------------------------------------------------------------------------- main


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Blinded 5-probe in-house model calibration harness (LPI-182).")
    ap.add_argument("--self-test", action="store_true",
                    help="verify probes, reference solutions and graders; rc=0 iff clean")
    ap.add_argument("--run", action="store_true",
                    help="dispatch probes to an external worker CLI and grade them")
    ap.add_argument("--cli", default="",
                    help="worker CLI for --run (qwen|claude|vibe|muse|opencode|hermes|commandcode|devin|codex)")
    ap.add_argument("--model", default="", help="model id for --run")
    ap.add_argument("--thinking", default="", choices=THINKING_CHOICES,
                    help="thinking/effort level passed through to the worker")
    ap.add_argument("--scope", default="", choices=SCOPE_CHOICES,
                    help="hygiene scope passed through to the worker")
    ap.add_argument("--probes", default="",
                    help="comma-separated probe ids (P1..P5 or full names); default all")
    ap.add_argument("--timeout", type=int, default=300,
                    help="per-probe wall-clock timeout in seconds (60..14400)")
    ap.add_argument("--merge", action="store_true",
                    help="merge calibration_results.jsonl into model_empirical_profiles.json")
    ap.add_argument("--leaderboard", action="store_true",
                    help="print the Markdown capability leaderboard")
    ns = ap.parse_args(argv)
    if not (ns.self_test or ns.run or ns.merge or ns.leaderboard):
        raise ValueError("nothing to do: pass --self-test, --run, --merge and/or --leaderboard")
    if not 60 <= ns.timeout <= 14400:
        raise ValueError("--timeout must be within 60..14400 seconds")
    if ns.self_test:
        return self_test()
    rc = 0
    if ns.run:
        rc = run_calibration(ns)
    if ns.merge:
        merge_profiles()
    if ns.leaderboard:
        print_leaderboard()
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
