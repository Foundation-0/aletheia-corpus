#!/usr/bin/env python3
"""EXP-Q125 (Track S257) Arm 2 Verification Suite (zero bare asserts, 3x -I deterministic)."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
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

import impedance_sp_quant as arm2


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


def test_exact_q_series_parallel_laws() -> None:
    # Build a 3-level nested SP circuit and verify exact rational resistance, current division,
    # Rayleigh-Tellegen power conservation, and Rayleigh monotonicity with 0 float drift.
    a = arm2.SPLeaf("a", Fraction(3, 2), 100, Fraction(5, 1), Fraction(1, 1))
    b = arm2.SPLeaf("b", Fraction(5, 3), 200, Fraction(4, 1), Fraction(2, 1))
    c = arm2.SPLeaf("c", Fraction(7, 4), 200, Fraction(3, 1), Fraction(2, 1))
    d = arm2.SPLeaf("d", Fraction(11, 5), 100, Fraction(2, 1), Fraction(1, 1))
    par_bc = arm2.SPParallel("par_bc", (b, c))
    ser_top = arm2.SPSeries("ser_top", (a, par_bc))
    root = arm2.SPParallel("root", (ser_top, d))

    r_bc = arm2.sp_effective_resistance_q(par_bc)
    r_bc_expected = Fraction(1, 1) / (Fraction(3, 5) + Fraction(4, 7))
    check(r_bc == r_bc_expected, f"R_parallel mismatch: {r_bc} != {r_bc_expected}")

    r_ser = arm2.sp_effective_resistance_q(ser_top)
    check(r_ser == Fraction(3, 2) + r_bc_expected, "R_series mismatch")

    r_root = arm2.sp_effective_resistance_q(root)
    r_root_expected = Fraction(1, 1) / (Fraction(1, 1) / r_ser + Fraction(5, 11))
    check(r_root == r_root_expected, "nested R_parallel mismatch")

    currents, sens, j_checks = arm2.sp_currents_and_sensitivities_q(root)
    check(all(diff == Fraction(0, 1) for _, diff in j_checks), "Kirchhoff current conservation failed")
    leaves = arm2.sp_collect_leaves_q(root)
    tellegen = sum((lf.resistance * sens[lf.name] for lf in leaves), Fraction(0, 1))
    check(tellegen == r_root, f"Rayleigh-Tellegen mismatch: {tellegen} != {r_root}")

    # Strict Rayleigh monotonicity on every single leaf
    delta = Fraction(1, 500)
    for lf in leaves:
        pert = arm2.sp_replace_leaf_resistance_q(root, lf.name, lf.resistance + delta)
        r_pert = arm2.sp_effective_resistance_q(pert)
        check(r_pert > r_root, f"Rayleigh monotonicity failed on leaf {lf.name}")


def test_exact_q_kkt_waterfilling_and_optimality() -> None:
    ora = arm2.run_exact_q_oracle()
    check(ora["all_passed"] is True, f"exact-Q oracle failed: {ora}")
    check(ora["budget_residual_exact"] == "0", "non-zero budget residual")
    check(ora["tellegen_residual_exact_zero"] is True, "Tellegen residual non-zero")
    check(ora["mobius_derivative_residual_exact_zero"] is True, "Mobius derivative residual non-zero")

    # Test saturated & interior KKT water-filling + strict optimality vs feasible rational perturbation
    names = ["s0", "p0", "p1", "p2"]
    weights = [Fraction(20, 1), Fraction(4, 1), Fraction(2, 1), Fraction(1, 1)]
    costs = [Fraction(1, 1), Fraction(3, 1), Fraction(3, 1), Fraction(3, 1)]
    b_min = Fraction(2, 1)
    b_max = Fraction(8, 1)
    for avg_b in (Fraction(5, 2), Fraction(4, 1), Fraction(6, 1)):
        budget = sum(costs, Fraction(0, 1)) * avg_b
        sol = arm2.solve_exact_q_kkt_waterfilling(names, weights, costs, budget, b_min, b_max)
        check(sol["all_kkt_exact"] is True, f"KKT failed for avg_b={avg_b}")
        check(sol["budget_residual"] == Fraction(0, 1), "budget not conserved exactly")
        # Construct an explicit feasible zero-cost perturbation between two interior/non-equal leaves
        b_star = list(sol["b_star"])
        eps = Fraction(1, 1000)
        for i in range(len(names)):
            for j in range(len(names)):
                if i == j:
                    continue
                di = eps / costs[i]
                dj = -eps / costs[j]
                if b_min <= b_star[i] + di <= b_max and b_min <= b_star[j] + dj <= b_max:
                    cand = list(b_star)
                    cand[i] = cand[i] + di
                    cand[j] = cand[j] + dj
                    obj_cand = sum(
                        (Fraction(1, 2) * weights[k] * (b_max - cand[k]) * (b_max - cand[k]) for k in range(len(names))),
                        Fraction(0, 1),
                    )
                    check(obj_cand > sol["objective_q"], "feasible perturbation beat KKT optimum!")


def test_mckp_exact_vs_bruteforce() -> None:
    rng = np.random.default_rng(2026)
    names = [f"t{i}" for i in range(5)]
    bits = (2, 3, 4, 6, 8)
    sizes = [16, 32, 24, 48, 8]
    costs = {nm: {b: b * sz for b in bits} for nm, sz in zip(names, sizes)}
    # Monotone decreasing distortion with bit-width
    dist = {}
    for nm in names:
        base = float(rng.uniform(0.5, 5.0))
        dist[nm] = {b: base * (4.0 ** (-b / 2.0)) for b in bits}
    total_w = sum(sizes)
    budget = int(3.5 * total_w)

    dp_alloc = arm2.solve_mckp_exact_dp(names, costs, dist, budget, bits)
    dp_cost = sum(costs[nm][dp_alloc[nm]] for nm in names)
    dp_dist = sum(dist[nm][dp_alloc[nm]] for nm in names)
    check(dp_cost <= budget, f"MCKP exceeded budget: {dp_cost} > {budget}")

    # Exhaustive brute force over all 5^5 = 3125 allocations
    best_bf = float("inf")
    for combo in itertools.product(bits, repeat=len(names)):
        c_tot = sum(costs[nm][b] for nm, b in zip(names, combo))
        if c_tot <= budget:
            d_tot = sum(dist[nm][b] for nm, b in zip(names, combo))
            if d_tot < best_bf:
                best_bf = d_tot
    check(abs(dp_dist - best_bf) <= 1e-12, f"MCKP DP not optimal: {dp_dist} vs {best_bf}")


def test_exp_q124_hardware_and_cache_tiers() -> None:
    s255_path = HERE.parents[1] / "track-s255-silicon-impedance" / "STAGE1_VERDICT.json"
    hw = arm2.load_exp_q124_hardware(s255_path)
    check(hw["cache_bytes"]["L1d"] == 49152, "unexpected L1d size")
    check(hw["cache_bytes"]["L2"] == 1310720, "unexpected L2 size")
    check(hw["bw_gbs"]["L1d"] > hw["bw_gbs"]["L2"] > hw["bw_gbs"]["L3"] > hw["bw_gbs"]["DRAM"],
          "cache bandwidth hierarchy not strictly monotone")
    t1, bw1, _ = arm2.classify_cache_tier(49152, hw)
    t2, bw2, _ = arm2.classify_cache_tier(49153, hw)
    check(t1 == "L1d" and t2 == "L2" and bw1 > 1.8 * bw2, "L1d->L2 cache cliff misclassified")


def test_disk_artifacts_and_programmatic_rederivation() -> None:
    res_path = HERE / "ARM2_RESULTS.json"
    ver_path = HERE / "ARM2_VERDICT.json"
    rep_path = HERE / "ARM2_REPORT.md"
    for p in (res_path, ver_path, rep_path):
        check(p.is_file(), f"missing artifact: {p.name}")

    res_raw = res_path.read_bytes()
    ver_raw = ver_path.read_bytes()
    res = json.loads(res_raw.decode("utf-8"), object_pairs_hook=_strict_no_dup_pairs)
    ver = json.loads(ver_raw.decode("utf-8"), object_pairs_hook=_strict_no_dup_pairs)
    _assert_all_finite_json(res, "ARM2_RESULTS")
    _assert_all_finite_json(ver, "ARM2_VERDICT")

    check(ver.get("results_sha256") == hashlib.sha256(res_raw).hexdigest(),
          "ARM2_VERDICT results_sha256 does not match ARM2_RESULTS.json on disk")

    rederived = arm2.derive_verdict(res)
    ver_cmp = dict(ver)
    ver_cmp.pop("results_sha256", None)
    check(rederived == ver_cmp, "programmatic derive_verdict(results) != ARM2_VERDICT.json")

    # Regression checks: ARM2_REPORT.md must match exact measured n_test and total_working_set_bytes
    # from ARM2_RESULTS.json (zero hardcoded stale literals).
    rep_txt = rep_path.read_bytes().decode("utf-8")
    check(rep_txt == arm2.render_report_md(res, ver),
          "ARM2_REPORT.md on disk does not match render_report_md(results, verdict)")

    pa_sum = res["part_a_sp_resnet"]["summary"]
    n_test_a = int(pa_sum["n_test"])
    n_test_m5 = int(res["part_b_exported_banks"]["m5_lean_triage"]["n_test"])
    check(n_test_a == n_test_m5, f"Part A n_test ({n_test_a}) != M5 bank n_test ({n_test_m5})")
    check(f"{n_test_a:,} Test Theorems" in rep_txt,
          f"ARM2_REPORT.md missing exact measured '{n_test_a:,} Test Theorems'")
    check("3,115 Test Theorems" not in rep_txt,
          "ARM2_REPORT.md still contains hardcoded stale '3,115 Test Theorems'")

    b0_ws_max = int(max(
        s["regimes"]["bpw_3"]["B0_uniform"]["impedance"]["total_working_set_bytes"]
        for s in res["part_a_sp_resnet"]["per_seed"]
    ))
    a3_b0_sum = pa_sum["regimes"]["bpw_3"]["B0_uniform"]
    check(b0_ws_max == int(a3_b0_sum["ws_bytes_max"]),
          f"summary ws_bytes_max ({a3_b0_sum['ws_bytes_max']}) != per_seed max ({b0_ws_max})")
    check(f"| `B0_uniform (3-bit)` | `{a3_b0_sum['ws_cache_tier']}` | {b0_ws_max:,} |" in rep_txt,
          f"ARM2_REPORT.md missing exact measured B0_uniform 3-bit working-set bytes {b0_ws_max:,}")
    check("50752+" not in rep_txt,
          "ARM2_REPORT.md still contains hardcoded stale '50752+'")

    for pol_key in ("B1_l1d_fisher", "M_impedance_sp_l1pin"):
        pol_ws = int(max(
            s["regimes"]["l1d_cache_pinned"][pol_key]["impedance"]["total_working_set_bytes"]
            for s in res["part_a_sp_resnet"]["per_seed"]
        ))
        pol_sum = pa_sum["regimes"]["l1d_cache_pinned"][pol_key]
        check(pol_ws == int(pol_sum["ws_bytes_max"]),
              f"{pol_key} summary ws_bytes_max mismatch: {pol_sum['ws_bytes_max']} != {pol_ws}")
        pol_tier = "L1d" if pol_sum["all_l1d_resident"] else "L2"
        check(f"| `{pol_key}` | `{pol_tier}` | {pol_ws:,} |" in rep_txt,
              f"ARM2_REPORT.md missing exact measured {pol_key} working-set bytes {pol_ws:,}")

    # Domain-valid non-vacuous R5 checks
    kd = ver["key_deltas"]
    check(kd["r5_part_a_bpw3_kl_ratio_vs_sp"] > 5.0, "R5 Part A did not collapse strongly")
    check(kd["r5_m5_bpw3_kl_ratio_vs_sp"] > 5.0, "R5 M5 did not collapse strongly")
    check(kd["r5_m6_bpw3_kl_ratio_vs_sp"] > 5.0, "R5 M6 did not collapse strongly")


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
        test_exact_q_series_parallel_laws,
        test_exact_q_kkt_waterfilling_and_optimality,
        test_mckp_exact_vs_bruteforce,
        test_exp_q124_hardware_and_cache_tiers,
        test_disk_artifacts_and_programmatic_rederivation,
        test_workspace_hygiene_and_zero_leaks,
    ]
    for fn in tests:
        fn()
        print(f"PASS {fn.__name__}")
    print(f"ARM2_TEST_SUITE_OK count={len(tests)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
