#!/usr/bin/env python3
"""EXP-Q125 (Track S257) Arm 3 Verification Suite (zero bare asserts, 3x -I deterministic)."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import numpy as np

import physarum_es as arm3


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _strict_no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        check(k not in out, f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _assert_all_finite_json(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        check(math.isfinite(obj), f"non-finite float at {path}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _assert_all_finite_json(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_all_finite_json(v, f"{path}[{i}]")


def test_exact_q_trace_box_projection_and_float_parity() -> None:
    d_min = Fraction(1, 10)
    d_max = Fraction(7, 2)
    cases = [
        [Fraction(1, 1)] * 6,
        [Fraction(100, 1), Fraction(1, 100), Fraction(1, 100), Fraction(1, 100), Fraction(1, 100), Fraction(1, 100)],
        [Fraction(5, 1), Fraction(3, 2), Fraction(7, 3), Fraction(1, 4), Fraction(1, 9), Fraction(11, 6)],
    ]
    for raw in cases:
        proj_q, s_star = arm3.project_trace_box_q(raw, d_min, d_max)
        check(s_star > Fraction(0, 1), "scale s_star must be positive")
        check(sum(proj_q, Fraction(0, 1)) == Fraction(len(raw), 1), "exact-Q trace conservation failed")
        check(all(d_min <= v <= d_max for v in proj_q), "exact-Q box bounds violated")
        # Check float bisection parity against exact-Q rational oracle
        proj_np = arm3.project_trace_box_np(
            np.array([float(v) for v in raw], dtype=np.float64),
            d_min=float(d_min),
            d_max=float(d_max),
        )
        max_diff = max(abs(float(q) - float(f)) for q, f in zip(proj_q, proj_np))
        check(max_diff < 1e-10, f"float-vs-Q projection drift too large: {max_diff}")


def test_exact_q_physarum_oracle_lyapunov() -> None:
    ora = arm3.run_exact_q_physarum_oracle()
    check(ora["all_passed"] is True, f"exact-Q Physarum oracle failed: {ora}")
    check(ora["trace_exact_zero_all_steps"] is True, "trace drift detected")
    check(ora["strictly_positive_all_steps"] is True, "non-positive conductance detected")
    check(ora["lyapunov_strict_early_growth"] is True, "Lyapunov concentration failed")
    check(ora["aniso_wall_resistance_monotone"] is True, "anisotropic wall differentiation failed")
    check(ora["r5_inversion_reverses_active"] is True, "R5 inversion ordering failed")


def test_budgeted_objective_hard_cap() -> None:
    calls = {"n": 0}

    def fn(x: np.ndarray) -> float:
        calls["n"] += 1
        return float(np.dot(x, x))

    obj = arm3.BudgetedObjective(fn, max_evals=5, target_loss=0.5)
    for k in range(5):
        obj(np.array([float(5 - k) * 0.25]))
    check(obj.evals == 5 and calls["n"] == 5, "eval counter mismatch")
    check(obj.evals_to_target is not None and obj.evals_to_target <= 5, "evals_to_target not recorded")
    raised = False
    try:
        obj(np.array([0.0]))
    except arm3.BudgetExhausted:
        raised = True
    check(raised and calls["n"] == 5, "BudgetedObjective failed to enforce hard cap")


def test_live_small_anisotropic_smoke_and_r5() -> None:
    fn, x0 = arm3.make_rotated_anisotropic_quadratic(d=16, kappa=1e3, seed=42)
    raw_calls = {"n": 0}

    def spy_fn(x: np.ndarray) -> float:
        raw_calls["n"] += 1
        return fn(x)

    o_m = arm3.BudgetedObjective(spy_fn, max_evals=420)
    r_m = arm3.run_physarum_es(o_m, x0, seed=42, sigma=0.02, lr=0.06, pop_pairs=8, invert_conductance=False)
    o_r5 = arm3.BudgetedObjective(spy_fn, max_evals=420)
    r_r5 = arm3.run_physarum_es(o_r5, x0, seed=42, sigma=0.02, lr=0.06, pop_pairs=8, invert_conductance=True)

    check(r_m["evals_used"] == 420 and r_r5["evals_used"] == 420, "smoke query budget mismatch")
    check(raw_calls["n"] == r_m["evals_used"] + r_r5["evals_used"],
          f"unbudgeted raw fn call in smoke: {raw_calls['n']} != {r_m['evals_used'] + r_r5['evals_used']}")
    check(abs(r_m["init_loss"] - r_r5["init_loss"]) <= 1e-12, "budgeted init_loss mismatch on smoke")
    init_loss = r_m["init_loss"]
    check(r_m["max_trace_error"] < 1e-9, f"trace error too large: {r_m['max_trace_error']}")
    check(r_m["best_loss"] < init_loss * 0.5, f"M_physarum_es failed to converge: {r_m['best_loss']} vs {init_loss}")
    check(r_m["best_loss"] < r_r5["best_loss"], f"R5_inverted did not degrade on smoke: {r_r5['best_loss']} vs {r_m['best_loss']}")


def test_zero_unbudgeted_evals_spy_across_suite() -> None:
    """Explicit spy/counter wrapper around raw fn across run_benchmark_suite:
    proves raw_fn_call_count == sum(budgeted_eval_counts) across EVERY benchmark,
    method (B0, B1, M_physarum_es, R5_inverted_conductance), and seed (0 unbudgeted evals!).
    Covers both SPD (d <= 96) and diagonal/block (d > 96) optimizer paths.
    """
    def make_highdim_block_task(seed: int):
        rng = np.random.default_rng(seed + 8800)
        d = 128
        scales = np.geomspace(100.0, 1.0, d)
        x0 = rng.normal(0.0, 0.5, size=d).astype(np.float64)

        def fn(x: np.ndarray) -> float:
            return float(0.5 * np.dot(scales, x * x))

        return fn, x0

    benchmarks = (
        ("spy_a1_spd", lambda s: arm3.make_rotated_anisotropic_quadratic(d=16, kappa=1e3, seed=s), 120),
        ("spy_a2_rosenbrock_spd", lambda s: arm3.make_rosenbrock_canyon(d=12, seed=s), 120),
        ("spy_b_highdim_block", make_highdim_block_task, 120),
    )

    for bname, base_make_task, max_evals in benchmarks:
        raw_calls = {"n": 0}

        def make_spy_task(seed: int, _mk=base_make_task, _rc=raw_calls):
            raw_fn, x0 = _mk(seed)

            def spy_fn(x: np.ndarray) -> float:
                _rc["n"] += 1
                return raw_fn(x)

            return spy_fn, x0

        suite = arm3.run_benchmark_suite(
            name=bname,
            make_task=make_spy_task,
            max_evals=max_evals,
            target_loss=0.0,
            sigma=0.02,
            lr_b0=0.04,
            lr_b1=0.02,
            lr_phys=0.04,
            pop_pairs=4,
        )
        budgeted_sum = sum(
            int(rec["evals_used"])
            for rows in suite["per_seed"].values()
            for rec in rows
        )
        expected_total = len(arm3.SEEDS) * 4 * max_evals
        check(budgeted_sum == expected_total,
              f"{bname}: budgeted_sum ({budgeted_sum}) != expected ({expected_total})")
        check(raw_calls["n"] == budgeted_sum,
              f"{bname}: UNBUDGETED raw fn calls detected! raw={raw_calls['n']} != budgeted={budgeted_sum}")
        # Verify every method recorded identical budgeted init_loss per seed
        methods = tuple(suite["per_seed"].keys())
        for idx in range(len(arm3.SEEDS)):
            ref_init = suite["per_seed"][methods[0]][idx]["init_loss"]
            check(math.isfinite(ref_init), f"{bname}: non-finite init_loss")
            for m in methods[1:]:
                got_init = suite["per_seed"][m][idx]["init_loss"]
                check(abs(got_init - ref_init) <= 1e-12,
                      f"{bname}: init_loss drift across methods: {got_init} vs {ref_init}")


def test_disk_artifacts_and_programmatic_rederivation() -> None:
    res_path = HERE / "ARM3_RESULTS.json"
    ver_path = HERE / "ARM3_VERDICT.json"
    rep_path = HERE / "ARM3_REPORT.md"
    for p in (res_path, ver_path, rep_path):
        check(p.is_file(), f"missing artifact: {p.name}")

    res_raw = res_path.read_bytes()
    ver_raw = ver_path.read_bytes()
    res = json.loads(res_raw.decode("utf-8"), object_pairs_hook=_strict_no_dup_pairs)
    ver = json.loads(ver_raw.decode("utf-8"), object_pairs_hook=_strict_no_dup_pairs)
    _assert_all_finite_json(res, "ARM3_RESULTS")
    _assert_all_finite_json(ver, "ARM3_VERDICT")

    check(ver.get("results_sha256") == hashlib.sha256(res_raw).hexdigest(),
          "ARM3_VERDICT results_sha256 does not match ARM3_RESULTS.json on disk")

    rederived = arm3.derive_verdict(res)
    ver_cmp = dict(ver)
    ver_cmp.pop("results_sha256", None)
    check(rederived == ver_cmp, "programmatic derive_verdict(results) != ARM3_VERDICT.json")
    check(rep_path.read_bytes().decode("utf-8") == arm3.render_report_md(res, ver),
          "ARM3_REPORT.md on disk does not match render_report_md(results, verdict)")

    # Verify exact matched query budget across every single benchmark, method, and seed
    for bkey in ("benchmark_a1_rotated_quadratic", "benchmark_a2_rosenbrock", "benchmark_b_m6_lora_es"):
        b = res[bkey]
        max_ev = b["max_evals"]
        for m, rows in b["per_seed"].items():
            check(len(rows) == 5, f"{bkey}/{m} expected 5 seeds")
            for r in rows:
                check(r["evals_used"] == max_ev, f"eval budget drift on {bkey}/{m}/seed={r['seed']}")

    # Non-vacuous R5 controls
    check(res["r5_noise_objective"]["passed"] is True, "R5 noise objective failed")
    check(ver["key_deltas"]["r5_inv_a1_ratio_over_m"] > 1.5, "R5 inverted A1 ratio too small")
    check(ver["key_deltas"]["r5_inv_a2_ratio_over_m"] > 5.0, "R5 inverted A2 ratio too small")


def test_workspace_hygiene_and_zero_leaks() -> None:
    bad_ext = {".pyc", ".pyo", ".npy", ".npz", ".pt", ".pth", ".bin", ".so", ".safetensors", ".pkl"}
    home_re = re.compile(r"/home/[A-Za-z0-9_.-]+")
    for root, dirs, files in os.walk(HERE):
        check("__pycache__" not in dirs, f"__pycache__ found in {root}")
        for fn in files:
            p = Path(root) / fn
            check(p.suffix.lower() not in bad_ext, f"forbidden artifact file in expedition: {p.name}")
            raw = p.read_bytes()
            check(not raw.startswith(b"\x7fELF"), f"ELF binary found: {p.name}")
            check(b"\r" not in raw, f"CR byte found in {p.name}")
            if p.suffix.lower() in {".py", ".json", ".md"}:
                txt = raw.decode("utf-8")
                check(home_re.search(txt) is None, f"personal home path leak in {p.name}")


def main() -> int:
    tests = [
        test_exact_q_trace_box_projection_and_float_parity,
        test_exact_q_physarum_oracle_lyapunov,
        test_budgeted_objective_hard_cap,
        test_live_small_anisotropic_smoke_and_r5,
        test_zero_unbudgeted_evals_spy_across_suite,
        test_disk_artifacts_and_programmatic_rederivation,
        test_workspace_hygiene_and_zero_leaks,
    ]
    for fn in tests:
        fn()
        print(f"PASS {fn.__name__}")
    print(f"ARM3_TEST_SUITE_OK count={len(tests)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
