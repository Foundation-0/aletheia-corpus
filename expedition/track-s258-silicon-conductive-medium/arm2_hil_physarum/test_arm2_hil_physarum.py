#!/usr/bin/env python3
"""EXP-Q126 (Track S258) Arm 2 Verification Suite (zero bare asserts, pure stdlib, 3x -I deterministic)."""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import exact_q_hil_oracle as q_oracle
import run_arm2_hil_physarum as arm2


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _strict_no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        check(k not in out, f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _check_all_finite_json(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        check(math.isfinite(obj), f"non-finite float at {path}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_all_finite_json(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_all_finite_json(v, f"{path}[{i}]")


def test_exact_q_oracle_zero_floats_and_theorems() -> None:
    # AST check: ZERO float literals or float() calls in exact_q_hil_oracle.py
    src = (HERE / "exact_q_hil_oracle.py").read_text(encoding="utf-8")
    tree = ast.parse(src, filename="exact_q_hil_oracle.py")
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), "bare assert found in exact_q_hil_oracle.py")
        if isinstance(node, ast.Constant):
            check(not isinstance(node.value, float), f"float literal in exact_q_hil_oracle.py: {node.value}")
        if isinstance(node, ast.Name):
            check(node.id != "float", "float() reference found in exact_q_hil_oracle.py")

    ora = q_oracle.run_exact_q_hil_oracle()
    check(ora["all_passed"] is True, f"exact-Q oracle failed: {ora}")
    pc = ora["pareto_cliff_theorem"]
    check(pc["flop_selects_spilling"] is True, "FLOP proxy did not select spilling point")
    check(pc["real_selects_l1d_aligned"] is True, "true impedance did not select L1d aligned point")
    check(pc["hil_more_flops_yet_faster"] is True, "FLOP inversion theorem failed")
    check(pc["hil_strictly_pareto_dominates_flop_opt"] is True, "Pareto dominance theorem failed")
    check(pc["simd_nonmonotonic_inversion"] is True, "SIMD non-monotonic inversion theorem failed")

    cb = ora["conductance_backpressure"]
    check(cb["trace_residual_zero_all_steps"] is True, "exact-Q trace residual non-zero")
    check(cb["strictly_positive_all_steps"] is True, "non-positive conductance")
    check(cb["valley_strictly_grows"] is True and cb["cliff_strictly_shrinks"] is True, "back-pressure shift failed")
    check(cb["r5_inv_reverses_valley_cliff"] is True, "R5 inversion ordering failed")

    bc = ora["budget_conservation"]
    check(bc["passed"] is True and bc["unbudgeted_evals"] == 0, "exact-Z budget conservation failed")


def test_projection_float_vs_exact_q_parity() -> None:
    d_min = Fraction(1, 10)
    d_max = Fraction(4, 1)
    cases = [
        [Fraction(1, 1)] * 8,
        [Fraction(50, 1), Fraction(1, 50), Fraction(1, 50), Fraction(1, 50),
         Fraction(1, 50), Fraction(1, 50), Fraction(1, 50), Fraction(1, 50)],
        [Fraction(7, 2), Fraction(3, 4), Fraction(11, 5), Fraction(1, 6),
         Fraction(9, 4), Fraction(2, 7), Fraction(5, 3), Fraction(1, 9)],
    ]
    for raw in cases:
        pq, s_star = q_oracle.project_trace_box_q(raw, d_min, d_max)
        check(s_star > Fraction(0, 1), "non-positive s_star")
        check(sum(pq, Fraction(0, 1)) == Fraction(len(raw), 1), "exact-Q trace drift")
        pf = arm2.project_trace_box_f([float(v) for v in raw], d_min=float(d_min), d_max=float(d_max))
        max_err = max(abs(float(q) - f) for q, f in zip(pq, pf))
        check(max_err < 1e-10, f"float vs exact-Q projection drift too large: {max_err}")


def test_c11_avx2_parity_and_asan_ubsan() -> None:
    arm2.pin_to_core_1()
    bin_dir = Path.home() / "hf-releases" / "s258-silicon-conductive-medium" / "arm2"
    san_res = arm2.run_asan_ubsan_check(bin_dir / "hil_silicon_san")
    check(san_res["returncode"] == 0, f"ASan/UBSan nonzero rc={san_res['returncode']}")
    check(san_res["stderr_empty"] is True, f"ASan/UBSan non-empty stderr (len={san_res['stderr_len']})")
    check(san_res["passed"] is True, f"ASan/UBSan verification failed: {san_res}")

    eng = arm2.HilSiliconBinding(bin_dir / "libhil_silicon.so")
    try:
        meta = eng.load_m5_task(Path.home() / "hf-releases", train_batch=64)
        check(meta["avx2_scalar_int_diff"] == 0, f"AVX2<->scalar int diff != 0: {meta['avx2_scalar_int_diff']}")
        check(meta["avx2_scalar_logit_diff"] == 0.0, f"AVX2<->scalar logit diff != 0: {meta['avx2_scalar_logit_diff']}")
    finally:
        eng.close()


def test_budgeted_objective_hard_cap_and_live_spy() -> None:
    # 1) Unit test hard cap
    calls = {"n": 0}

    def toy_fn(x: list[float]) -> tuple[float, dict[str, float]]:
        calls["n"] += 1
        return sum(v * v for v in x), {"nll": 0.5}

    obj = arm2.BudgetedObjective(toy_fn, max_evals=5, target_j=0.5)
    for k in range(5):
        obj([float(5 - k) * 0.2])
    check(obj.evals == 5 and calls["n"] == 5, "hard-cap eval counter mismatch")
    raised = False
    try:
        obj([0.0])
    except arm2.BudgetExhausted:
        raised = True
    check(raised and calls["n"] == 5, "BudgetedObjective failed to block post-budget call")

    # 2) Live C11 mini-suite spy across ALL 5 optimization arms (B1, B2, M, R5_inv, R5_shuf)
    arm2.pin_to_core_1()
    bin_dir = Path.home() / "hf-releases" / "s258-silicon-conductive-medium" / "arm2"
    eng = arm2.HilSiliconBinding(bin_dir / "libhil_silicon.so")
    try:
        eng.load_m5_task(Path.home() / "hf-releases", train_batch=64)
        spy = {"raw_calls": 0}
        mini_evals = 30
        mini_seeds = (42, 137)
        suite = arm2.run_hil_suite(
            eng,
            max_evals=mini_evals,
            seeds=mini_seeds,
            n_trials_opt=3,
            reps_opt=12,
            n_trials_final=5,
            reps_final=16,
            spy_counter=spy,
        )
        budgeted_sum = sum(
            int(rec["evals_used"])
            for rows in suite["per_seed"].values()
            for rec in rows
        )
        expected = len(mini_seeds) * 5 * mini_evals
        check(budgeted_sum == expected, f"mini budgeted_sum {budgeted_sum} != {expected}")
        check(spy["raw_calls"] == budgeted_sum,
              f"UNBUDGETED raw eval detected in live suite! raw={spy['raw_calls']} != budgeted={budgeted_sum}")
    finally:
        eng.close()


def test_disk_artifacts_r5_and_programmatic_parity() -> None:
    res_path = HERE / "ARM2_RESULTS.json"
    ver_path = HERE / "ARM2_VERDICT.json"
    rep_path = HERE / "ARM2_REPORT.md"
    for p in (res_path, ver_path, rep_path):
        check(p.is_file(), f"missing artifact: {p.name}")

    res_raw = res_path.read_bytes()
    ver_raw = ver_path.read_bytes()
    res = json.loads(res_raw.decode("utf-8"), object_pairs_hook=_strict_no_dup_pairs)
    ver = json.loads(ver_raw.decode("utf-8"), object_pairs_hook=_strict_no_dup_pairs)
    _check_all_finite_json(res, "ARM2_RESULTS")
    _check_all_finite_json(ver, "ARM2_VERDICT")

    check(ver.get("results_sha256") == hashlib.sha256(res_raw).hexdigest(),
          "ARM2_VERDICT results_sha256 mismatch")

    check(ver.get("novelty_tag") == "N0", f"expected Law-4 default novelty_tag N0, got {ver.get('novelty_tag')!r}")
    rederived = arm2.derive_verdict(res)
    ver_cmp = dict(ver)
    ver_cmp.pop("results_sha256", None)
    check(rederived == ver_cmp, "programmatic derive_verdict(results) != ARM2_VERDICT.json")
    check(rep_path.read_bytes().decode("utf-8") == arm2.render_report_md(res, ver),
          "ARM2_REPORT.md != render_report_md(results, verdict)")
    bin_dir = Path.home() / "hf-releases" / "s258-silicon-conductive-medium" / "arm2"
    check(res["c11_engine"]["library_sha256"] == arm2.sha256_bytes(arm2.safe_read_bytes(bin_dir / "libhil_silicon.so")),
          "ARM2_RESULTS library_sha256 != libhil_silicon.so on disk")
    check(res["c11_engine"]["asan_ubsan"]["binary_sha256"] == arm2.sha256_bytes(arm2.safe_read_bytes(bin_dir / "hil_silicon_san")),
          "ARM2_RESULTS binary_sha256 != hil_silicon_san on disk")

    # Zero unbudgeted evals recorded in main run
    audit = res["budget_spy_audit"]
    check(audit["unbudgeted_evals"] == 0 and audit["raw_calls"] == audit["budgeted_sum"],
          f"unbudgeted evals in ARM2_RESULTS: {audit}")

    # Matched eval budget across all 5 seeds & all 5 optimizer arms
    bench = res["hil_benchmark"]
    max_ev = bench["max_evals"]
    for m in ("B1_flop_proxy_es", "B2_hil_isotropic_es", "M_hil_physarum_es",
              "R5_inverted_conductance", "R5_shuffled_latency"):
        rows = bench["per_seed"][m]
        check(len(rows) == 5, f"{m} expected 5 seeds, got {len(rows)}")
        for r in rows:
            check(r["evals_used"] == max_ev, f"eval budget mismatch on {m}/seed={r['seed']}")

    # Verify non-vacuous R5 controls & C11 parity recorded in results
    check(res["c11_engine"]["avx2_scalar_int_diff"] == 0, "C11 int_diff != 0")
    check(res["c11_engine"]["asan_ubsan"]["passed"] is True, "ASan/UBSan failed in results")
    check(ver["kill_gates"]["KG2_7_r5_inverted_and_shuffled_degrade"] is True, "R5 controls failed")
    check(ver["key_deltas"]["r5_inv_j_degradation"] > 0.0, "R5 inverted did not degrade J")
    check(ver["key_deltas"]["r5_shuf_j_degradation"] > 0.0, "R5 shuffled did not degrade J")


def test_zero_bare_asserts_and_workspace_hygiene() -> None:
    bad_ext = {".pyc", ".pyo", ".npy", ".npz", ".pt", ".pth", ".bin", ".so", ".safetensors", ".pkl", ".o", ".a"}
    home_re = re.compile(r"/home/[A-Za-z0-9_.-]+")
    for root, dirs, files in os.walk(HERE):
        check("__pycache__" not in dirs, f"__pycache__ found in {root}")
        for fn in files:
            p = Path(root) / fn
            check(p.suffix.lower() not in bad_ext, f"forbidden artifact in expedition: {p.name}")
            raw = p.read_bytes()
            check(not raw.startswith(b"\x7fELF"), f"ELF binary found in expedition: {p.name}")
            check(b"\r" not in raw, f"CR byte found in {p.name}")
            if p.suffix.lower() in {".py", ".json", ".md", ".c", ".h"}:
                txt = raw.decode("utf-8")
                check(home_re.search(txt) is None, f"personal home path leak in {p.name}")
            if p.suffix.lower() == ".py":
                tree = ast.parse(raw.decode("utf-8"), filename=p.name)
                for node in ast.walk(tree):
                    check(not isinstance(node, ast.Assert), f"bare assert found in {p.name}")


def main() -> int:
    tests = [
        test_exact_q_oracle_zero_floats_and_theorems,
        test_projection_float_vs_exact_q_parity,
        test_c11_avx2_parity_and_asan_ubsan,
        test_budgeted_objective_hard_cap_and_live_spy,
        test_disk_artifacts_r5_and_programmatic_parity,
        test_zero_bare_asserts_and_workspace_hygiene,
    ]
    for fn in tests:
        fn()
        print(f"PASS {fn.__name__}")
    print(f"ARM2_TEST_SUITE_OK count={len(tests)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
