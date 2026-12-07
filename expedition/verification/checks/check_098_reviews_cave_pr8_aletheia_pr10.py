"""Independent clean-room verification of #642/#645 pre-post technical reviews:
  1. symbiosis/stream/reviews/CAVE_PR8_REVIEW.md
     (Foundation-0/cave-expedition#8 @ 71142c18383467f14c6da4dd17528afb3a9e7f2c)
  2. symbiosis/stream/reviews/ALETHEIA_PR10_TECHNICAL_REVIEW.md
     (Foundation-0/aletheia#10 @ 5028b26ae4cd62a245f4fc9abd3b7d359ad06d37)

Reproduces all CAVE8-01..08 findings, MANIFEST.sha256 (57/57), k6/x1 3-mode parity &
0-exit on FAIL, EMPIRICAL_CLAIMS.md (217 lines) gate line anchors, review SHA-256s,
zero /home/ leaks, and zero repo dirt/pycache.

Zero floats in emitted JSON. Zero bare asserts. Strictly read-only.
"""

from fractions import Fraction
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import warnings

import numpy as np

CAVE_REPO = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/cave-pr8")
STUDY = CAVE_REPO / "verification" / "outside" / "continuum-four-transformations"
REVIEWS = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/reviews")
CAVE_REV = REVIEWS / "CAVE_PR8_REVIEW.md"
ALETHEIA_REV = REVIEWS / "ALETHEIA_PR10_TECHNICAL_REVIEW.md"
EMPIRICAL_MD = REVIEWS / "aletheia_pr10_EMPIRICAL_CLAIMS.md"

EXPECTED_CAVE_HEAD = "71142c18383467f14c6da4dd17528afb3a9e7f2c"
EXPECTED_CAVE_REV_SHA = "201aa6adb99b8dec64b2254ff4c1dd42cc7603d6f77a719ea66436ab9eee0663"
EXPECTED_ALETHEIA_REV_SHA = "9e3929cdfeaee295e63605c63dcd64b8879f9859e4e056a19af228b8ab86d31a"
EXPECTED_EMPIRICAL_SHA = "20afdf28bcdb920f9952dd4732b9d2138301aed1262da0d161437c80a8eac260"

LEAK_RE = re.compile(r"/home/|file:///|/Users/")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_out(repo: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. Pinned SHAs, git cleanliness, and zero leaks in review drafts
    checks["cave_pr8_head_clean"] = (
        git_out(CAVE_REPO, "rev-parse", "HEAD") == EXPECTED_CAVE_HEAD
        and git_out(CAVE_REPO, "status", "--porcelain") == ""
    )
    checks["cave_review_sha_match"] = sha256_file(CAVE_REV) == EXPECTED_CAVE_REV_SHA
    checks["aletheia_review_sha_match"] = sha256_file(ALETHEIA_REV) == EXPECTED_ALETHEIA_REV_SHA
    checks["empirical_proposal_sha_and_217_lines"] = (
        sha256_file(EMPIRICAL_MD) == EXPECTED_EMPIRICAL_SHA
        and len(EMPIRICAL_MD.read_text(encoding="utf-8").splitlines()) == 217
    )
    checks["zero_local_path_leaks_reviews"] = (
        LEAK_RE.search(CAVE_REV.read_text(encoding="utf-8")) is None
        and LEAK_RE.search(ALETHEIA_REV.read_text(encoding="utf-8")) is None
    )

    # 2. MANIFEST.sha256 57/57 verification
    manifest_lines = [
        ln.strip()
        for ln in (STUDY / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    manifest_ok = len(manifest_lines) == 57
    for ln in manifest_lines:
        parts = ln.split(None, 1)
        if len(parts) != 2:
            manifest_ok = False
            break
        expected_h, rel = parts[0], parts[1].lstrip("*")
        if sha256_file(STUDY / rel) != expected_h:
            manifest_ok = False
            break
    checks["manifest_57_of_57_ok"] = manifest_ok

    # 3. CAVE8-01: x1 prints FAIL and exits 0; disabled=GATE_NUMERIC returns None
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    p_x1 = subprocess.run(
        [sys.executable, "-I", "-B", "known_answer/x1_plan_arithmetic.py"],
        cwd=str(STUDY),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    p_k6 = subprocess.run(
        [sys.executable, "-I", "-B", "known_answer/k6_gate_checks.py"],
        cwd=str(STUDY),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    checks["cave8_01_x1_fail_exits_0"] = (
        p_x1.returncode == 0 and "SUMMARY X1 FAIL | 29 of 30 checks pass" in p_x1.stdout
    )
    checks["cave8_01_k6_exits_0"] = (
        p_k6.returncode == 0 and "SUMMARY K6 PASS" in p_k6.stdout
    )

    # Import study src modules read-only (PYTHONDONTWRITEBYTECODE=1 / -B)
    sys.path.insert(0, str(STUDY / "src"))
    import calibration
    import flow
    import gates
    import nets
    import pipeline
    import presence
    import segments
    import stats43
    import transfer

    checks["cave8_01_disabled_gate_numeric_returns_none"] = (
        gates.validate_series(["a", "b"], 4096, disabled=frozenset(["GATE_NUMERIC"])) is None
    )

    # 4. CAVE8-02: stable-sort tie-breaking injects fake time arrow & flat tau0=512 & len-1 ZeroDivisionError
    q_tied = np.array([0, 0, 1, 2, 2, 1, 0, 0] * 512, dtype=np.float64)
    r_raw = stats43.analyse(q_tied, ("t", "s", "raw", 0), [0, 1, 2, 3, 4], M=19)
    q_rank = nets.increasing_maps()["rank"](q_tied)
    r_rank = stats43.analyse(q_rank, ("t", "s", "rank", 0), [0, 1, 2, 3, 4], M=19)
    len1_zde = False
    try:
        transfer.tau0_segment(np.array([1.0]))
    except ZeroDivisionError:
        len1_zde = True
    checks["cave8_02_rank_tie_arrow_and_flat_tau0"] = (
        int(r_raw["ties"][0][0]) == 3070
        and float(r_raw["sigma"][0, 0]) == 0.0
        and int(r_rank["ties"][0][0]) == 0
        and abs(float(r_rank["sigma"][0, 0]) - 2.535645681822825) < 1e-12
        and transfer.tau0_segment(np.full(4096, 5.0)) == 512
        and len1_zde
    )

    # 5. CAVE8-03: presence.holm float 0.05 precision trap & bool acceptance
    checks["cave8_03_presence_float_trap_and_bool"] = (
        presence.holm({"t1": 0.05}, m=1, alpha=Fraction(1, 20)) == {"t1": (False, Fraction(1, 20))}
        and presence.holm({"t1": Fraction(1, 20)}, m=1, alpha=Fraction(1, 20)) == {"t1": (True, Fraction(1, 20))}
        and presence.presence_p(True, True) == Fraction(1, 20)
    )

    # 6. CAVE8-04: validate_series accepts bool & truncates complex
    b_arr = gates.validate_series([True, False] * 2500, 4096)
    with warnings.catch_warnings(record=True) as w_cplx:
        warnings.simplefilter("always")
        c_arr = gates.validate_series(np.array([1 + 2j, 2 + 3j] * 2500), 4096)
    checks["cave8_04_gates_accepts_bool_and_complex"] = (
        b_arr.dtype == np.float64
        and b_arr.shape == (5000,)
        and c_arr.dtype == np.float64
        and any("ComplexWarning" in x.category.__name__ for x in w_cplx)
    )

    # 7. CAVE8-05: best_offset drift, per-segment flatline downstream crash, valid=[True] IndexError
    xs = np.array([10, 10, 0, 1, 11, 11, 2, 2], dtype=np.float64)
    bo_ok = (
        segments.best_offset(xs, 6, 2) == 0
        and segments.best_offset(np.exp(xs), 6, 2) == 2
        and segments.best_offset(xs ** 3 + xs, 6, 2) == 2
    )
    mixed = np.concatenate([np.arange(4096, dtype=np.float64), np.full(4096, 7.0)])
    segs = segments.cut_segments(mixed, 4096, pad=0)
    q_err = ""
    try:
        nets.quantize(segs[1]["seg"], 8)
    except ValueError as e:
        q_err = str(e)
    w_err = ""
    try:
        nets.whiten(segs[1]["seg"])
    except ValueError as e:
        w_err = str(e)
    idx_err = False
    try:
        segments.cut_segments(mixed, 4096, pad=0, valid=[True])
    except IndexError:
        idx_err = True
    checks["cave8_05_segments_drift_flatline_and_valid_len"] = (
        bo_ok
        and len(segs) == 2
        and q_err == "quantization range is empty"
        and w_err == "whitening needs a positive running median at every bin"
        and idx_err
    )

    # 8. CAVE8-06 & CAVE8-08 verbatim source anchors
    pipe_txt = (STUDY / "src" / "pipeline.py").read_text(encoding="utf-8")
    st_txt = (STUDY / "src" / "stats43.py").read_text(encoding="utf-8")
    tr_txt = (STUDY / "src" / "transfer.py").read_text(encoding="utf-8")
    checks["cave8_06_and_08_source_anchors"] = (
        "for r in results if r is not None]" in pipe_txt
        and '"reject": (not tie_excluded) and pn * 20 <= (M + 1)' in st_txt
        and '"degenerate": bool(deg.any())' in st_txt
        and "(2 * (real > sur).sum(axis=1) + (real == sur).sum(axis=1)).sum(axis=0)" in tr_txt
        and "den = 2 * M * S" in tr_txt
    )

    # 9. CAVE8-07: flow_pool_features 0/0 & loglog_slope log10(0)
    with warnings.catch_warnings(record=True) as w_flow:
        warnings.simplefilter("always")
        _ = flow.flow_pool_features(np.zeros((5, 24), dtype=np.int64))
    with warnings.catch_warnings(record=True) as w_cal:
        warnings.simplefilter("always")
        pg = np.ones(2049, dtype=np.float64)
        pg[100] = 0.0
        sl = calibration.loglog_slope(pg, 4096)
    checks["cave8_07_divzero_and_log10_zero"] = (
        any(x.category is RuntimeWarning and "invalid value encountered in divide" in str(x.message) for x in w_flow)
        and np.isnan(sl)
        and any(x.category is RuntimeWarning and "divide by zero encountered in log10" in str(x.message) for x in w_cal)
    )

    # 10. ALETHEIA_PR10_TECHNICAL_REVIEW.md verbatim line anchors in EMPIRICAL_CLAIMS.md
    emp_lines = EMPIRICAL_MD.read_text(encoding="utf-8").splitlines()
    expected_headings = {
        30: "The open review of the v2 pull request",
        61: "### 1. Plan before data",
        73: "### 2. Calibrate the instrument before data",
        84: "### 3. Bytes, not summaries",
        93: "### 4. A holdout that is really unseen",
        105: "### 5. Exact error accounting",
        119: "### 6. Invariance and controls on the real data",
        127: "### 7. Second implementation",
        135: "### 8. Replication on independent data",
        143: "### 9. Mutation testing of the safeguards",
        151: "### 10. The full denominator",
        160: "### 11. An advocate before any adverse or narrowing verdict",
        168: "### 12. Scope",
        176: "## Grades for Part I",
        192: "- A grade drops when a later run fails.",
        217: "Each certifier should come as its own small pull request",
    }
    checks["aletheia_pr10_verbatim_line_anchors"] = all(
        substr in emp_lines[lineno - 1] for lineno, substr in expected_headings.items()
    )

    checks["cave_pr8_pycache_zero"] = not any(CAVE_REPO.rglob("__pycache__"))

    overall = all(checks.values())
    out = {
        "check_id": "check_098_reviews_cave_pr8_aletheia_pr10",
        "audit_id": "AUDIT-REVIEWS-CAVE8-ALETHEIA10",
        "checks": checks,
        "passed_count": sum(1 for v in checks.values() if v),
        "total_checks": len(checks),
        "overall_clean": overall,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
