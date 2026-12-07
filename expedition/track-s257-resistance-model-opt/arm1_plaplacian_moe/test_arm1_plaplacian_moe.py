#!/usr/bin/env python3
"""Comprehensive verification suite for EXP-Q125 (Track S257) Arm 1.

Pure Python standard library ONLY. Zero bare asserts (strict unittest assertions).
Run 3x -I parity:
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_arm1_plaplacian_moe.py
  PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_arm1_plaplacian_moe.py
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_arm1_plaplacian_moe.py
"""
from __future__ import annotations

import copy
from fractions import Fraction
import json
import math
import os
import sys
import unittest

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
TRACK_DIR = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exact_q_oracle  # noqa: E402
import plaplacian_moe_sim as sim  # noqa: E402


def _reject_dup_keys(pairs: list[tuple[str, object]]) -> dict:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _parse_finite_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite float in JSON: {token}")
    return val


def _reject_json_constant(token: str) -> None:
    raise ValueError(f"Invalid JSON constant: {token}")


def _strict_load_json(path: str) -> dict:
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    obj = json.loads(
        raw,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_finite_float,
        parse_constant=_reject_json_constant,
    )
    if not isinstance(obj, dict):
        raise ValueError("Top-level JSON must be an object")
    return obj


def _strict_json_eq(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        return a == b and math.copysign(1.0, a) == math.copysign(1.0, b)
    return a == b


def _total_loss_for_fd(
    model: sim.MicroMoE,
    bx: list[list[float]],
    by: list[int],
    aux_alpha: float,
) -> float:
    """Scalar batch objective matching compute_batch_gradients (CE + optional B1 aux loss)."""
    bsz = len(bx)
    mults = model.resistance_factors()
    ce = 0.0
    counts = [0] * model.n_experts
    probs_sum = [0.0] * model.n_experts
    for x, y in zip(bx, by):
        e0, e1, w0, w1, aux_v = model.route_sample(x, mults)
        counts[e0] += 1
        counts[e1] += 1
        if model.router_kind == "softmax_aux":
            for e in range(model.n_experts):
                probs_sum[e] += aux_v[e]
        _, _, y0 = model.forward_expert(e0, x)
        _, _, y1 = model.forward_expert(e1, x)
        logits = [w0 * y0[c] + w1 * y1[c] for c in range(model.n_classes)]
        probs = sim._softmax(logits)
        ce -= math.log(probs[y] if probs[y] > 1e-15 else 1e-15)
    loss = ce / bsz
    if model.router_kind == "softmax_aux":
        tot_assign = sim.TOP_K * bsz
        aux = 0.0
        for e in range(model.n_experts):
            aux += (counts[e] / tot_assign) * (probs_sum[e] / bsz)
        loss += aux_alpha * model.n_experts * aux
    return loss


class TestArm1PLaplacianMoE(unittest.TestCase):
    def test_exact_q_oracle_theorems(self) -> None:
        rep = exact_q_oracle.run_exact_q_oracle()
        self.assertTrue(rep["all_passed"])
        self.assertEqual(rep["arithmetic"], "exact_fractions_Fraction_zero_float")
        self.assertTrue(rep["q1a_turbulent_p3_relaxation"]["passed"])
        self.assertTrue(rep["q1b_turbulent_p3_discrete_tokens"]["passed"])
        self.assertTrue(rep["q1c_integral_wall_resistance"]["passed"])
        self.assertTrue(rep["q2_physarum_conductance_erosion"]["passed"])

        # Independent exact-Q spot verification of turbulent p=3 back-pressure
        u = [Fraction(3, 4), Fraction(1, 12), Fraction(1, 12), Fraction(1, 12)]
        c = Fraction(16, 1)
        one = Fraction(1, 1)
        scores = [one / (one + c * val * val) for val in u]
        denom = sum(scores, Fraction(0, 1))
        q = [s / denom for s in scores]
        u_next = [Fraction(3, 4) * old + Fraction(1, 4) * new for old, new in zip(u, q)]
        self.assertEqual(sum(u_next, Fraction(0, 1)), one)
        self.assertLess(max(u_next), max(u))
        self.assertLess(sum(v ** 3 for v in u_next), sum(v ** 3 for v in u))

    def test_exact_gradients_finite_difference(self) -> None:
        ds = sim.build_zipf_regime8_dataset(dataset_seed=777)
        bx = ds["splits"]["train"][0][:6]
        by = ds["splits"]["train"][1][:6]
        eps = 1e-6

        for kind in ("softmax_naive", "softmax_aux", "router_bias", "turbulent", "turbulent_prop", "r5_inverted"):
            model = sim.MicroMoE(d_in=ds["d_in"], n_classes=ds["n_classes"], seed=137, router_kind=kind, p_exp=3.0)
            model.router_bias = [0.05 * (e - 3.5) for e in range(model.n_experts)]
            model.wall_resistance = [0.7 + 0.1 * e for e in range(model.n_experts)]
            model.ema_load = [0.05 + 0.02 * e for e in range(model.n_experts)]

            _, grads, counts = sim.compute_batch_gradients(model, bx, by, aux_alpha=sim.B1_AUX_ALPHA)
            gw_r, gb_r, gw1, gb1, gw2, gb2 = grads
            active_e = [e for e, c in enumerate(counts) if c > 0]
            self.assertGreater(len(active_e), 0)
            e0 = active_e[0]

            # Check router weights and active expert weights against central finite differences
            checks = [
                (model.b_r, e0, gb_r[e0]),
                (model.w_r[e0], 0, gw_r[e0][0]),
                (model.w_r[e0], 5, gw_r[e0][5]),
                (model.b1[e0], 0, gb1[e0][0]),
                (model.w1[e0][0], 0, gw1[e0][0][0]),
                (model.b2[e0], 0, gb2[e0][0]),
                (model.w2[e0][0], 0, gw2[e0][0][0]),
            ]
            for container, idx, ana in checks:
                orig = container[idx]
                container[idx] = orig + eps
                lp = _total_loss_for_fd(model, bx, by, sim.B1_AUX_ALPHA)
                container[idx] = orig - eps
                lm = _total_loss_for_fd(model, bx, by, sim.B1_AUX_ALPHA)
                container[idx] = orig
                num = (lp - lm) / (2.0 * eps)
                scale = max(1.0, abs(ana), abs(num))
                self.assertLess(
                    abs(ana - num) / scale,
                    1e-4,
                    f"Gradient mismatch for {kind} idx={idx}: ana={ana} num={num}",
                )

    def test_param_count_and_bit_identical_determinism(self) -> None:
        ds = sim.build_zipf_regime8_dataset(dataset_seed=202601)
        counts = {
            sim.MicroMoE(ds["d_in"], ds["n_classes"], seed=42, router_kind=k).param_count()
            for k in ("softmax_naive", "softmax_aux", "router_bias", "turbulent", "turbulent_prop", "r5_inverted")
        }
        self.assertEqual(len(counts), 1)

        _, r1 = sim.train_moe(ds, seed=42, router_kind="turbulent", p_exp=3.0, epochs=3)
        _, r2 = sim.train_moe(ds, seed=42, router_kind="turbulent", p_exp=3.0, epochs=3)
        self.assertTrue(_strict_json_eq(r1, r2))

    def test_m6_dataset_integrity_and_zero_leakage(self) -> None:
        ds = sim.load_m6_dataset()
        self.assertEqual(ds["corpus_sha256"], sim.M6_EXPECTED_SHA256)
        self.assertTrue(ds["group_disjoint_verified"])
        self.assertEqual(ds["d_in"], 48)
        self.assertEqual(ds["n_classes"], 5)
        self.assertEqual(ds["split_sizes"], {"train": 593, "val": 137, "test": 182})
        for sp in ("train", "val", "test"):
            xs, ys = ds["splits"][sp]
            self.assertEqual(len(xs), len(ys))
            for vec in xs:
                self.assertEqual(len(vec), 48)
                for val in vec:
                    self.assertTrue(math.isfinite(val))

    def test_live_domain_valid_r5_controls(self) -> None:
        ds = sim.build_zipf_regime8_dataset(dataset_seed=202601)
        m_turb, r_turb = sim.train_moe(ds, seed=42, router_kind="turbulent", p_exp=3.0, epochs=8)
        _, r_inv = sim.train_moe(ds, seed=42, router_kind="r5_inverted", p_exp=3.0, epochs=8)
        _, r_shuf = sim.train_moe(ds, seed=42, router_kind="turbulent", p_exp=3.0, epochs=8, shuffle_labels=True)
        pr = sim.run_physarum_pruning_benchmark(m_turb, ds, seed=42, physarum_steps=8)

        # R5 inverted pressure strictly collapses routing
        self.assertGreater(r_inv["test_load_cv"], r_turb["test_load_cv"])
        self.assertGreater(r_inv["test_max_expert_share"], r_turb["test_max_expert_share"])
        # R5 shuffled labels collapses F1 near chance
        self.assertLessEqual(r_shuf["test_macro_f1"], 0.35)
        self.assertGreater(r_turb["test_macro_f1"], 0.65)
        # R5 random pruning at 75% sparsity trails Physarum pruning
        self.assertLess(
            pr["B1_random_prune"]["75pct"]["test_macro_f1"],
            pr["M_physarum_prune"]["75pct"]["test_macro_f1"],
        )

    def test_on_disk_artifacts_verdict_consistency_and_zero_hardcoding(self) -> None:
        res_path = os.path.join(SCRIPT_DIR, "ARM1_RESULTS.json")
        ver_path = os.path.join(SCRIPT_DIR, "ARM1_VERDICT.json")
        rep_path = os.path.join(SCRIPT_DIR, "ARM1_REPORT.md")
        prereg_path = os.path.join(TRACK_DIR, "PREREG_Q125.md")
        interp_path = os.path.join(TRACK_DIR, "INTERPOSE_Q125.json")

        for p in (res_path, ver_path, rep_path, prereg_path, interp_path):
            self.assertTrue(os.path.isfile(p), f"Missing required artifact: {os.path.basename(p)}")

        saved_res = _strict_load_json(res_path)
        saved_ver = _strict_load_json(ver_path)

        # Full 3-seed run check
        self.assertEqual(saved_res["schema"], sim.SCHEMA_RESULTS)
        self.assertEqual(saved_ver["schema"], sim.SCHEMA_VERDICT)
        self.assertEqual(saved_res["mode"], "full")
        self.assertEqual(saved_res["benchmarks"]["m6_harness_oracle"]["config"]["seeds"], [42, 137, 2026])
        self.assertEqual(saved_res["benchmarks"]["zipf_regime8"]["config"]["seeds"], [42, 137, 2026])

        # Exact SHA-256 provenance verification
        disk_res_sha = sim.sha256_file(res_path)
        disk_prereg_sha = sim.sha256_file(prereg_path)
        disk_interp_sha = sim.sha256_file(interp_path)
        self.assertEqual(saved_ver["provenance"]["results_sha256"], disk_res_sha)
        self.assertEqual(saved_ver["provenance"]["prereg_sha256"], disk_prereg_sha)
        self.assertEqual(saved_ver["provenance"]["interpose_sha256"], disk_interp_sha)

        # Re-derive verdict strictly from disk ARM1_RESULTS.json (zero hardcoding check)
        rederived = sim.derive_verdict(
            results=saved_res,
            results_sha256=disk_res_sha,
            prereg_sha256=disk_prereg_sha,
            interpose_sha256=disk_interp_sha,
        )
        self.assertTrue(_strict_json_eq(rederived, saved_ver))

        # Re-render report and confirm bit-for-bit parity with ARM1_REPORT.md
        with open(rep_path, "r", encoding="utf-8") as fh:
            disk_report = fh.read()
        self.assertEqual(sim.render_report(saved_res, saved_ver), disk_report)

        # Adversarial mutation checks proving zero hardcoded booleans in derive_verdict
        mut_eq = copy.deepcopy(saved_res)
        mut_eq["exact_q_oracle"]["all_passed"] = False
        v_eq = sim.derive_verdict(mut_eq, disk_res_sha, disk_prereg_sha, disk_interp_sha)
        self.assertFalse(v_eq["kill_gates"]["KG_0_exact_q_oracle"]["passed"])
        self.assertEqual(v_eq["overall_verdict"], "FALSIFIED")

        mut_r5 = copy.deepcopy(saved_res)
        mut_r5["benchmarks"]["m6_harness_oracle"]["routers_summary"]["R5_inverted_pressure"]["test_load_cv_mean"] = 0.0
        v_r5 = sim.derive_verdict(mut_r5, disk_res_sha, disk_prereg_sha, disk_interp_sha)
        self.assertFalse(v_r5["kill_gates"]["KG_3_r5_falsification_controls"]["passed"])
        self.assertEqual(v_r5["overall_verdict"], "FALSIFIED")

        mut_kg1 = copy.deepcopy(saved_res)
        for bk in ("m6_harness_oracle", "zipf_regime8"):
            mut_kg1["benchmarks"][bk]["routers_summary"]["M_turbulent_p3"]["test_load_cv_mean"] = 9.9
        v_kg1 = sim.derive_verdict(mut_kg1, disk_res_sha, disk_prereg_sha, disk_interp_sha)
        self.assertEqual(v_kg1["kill_gates"]["KG_1_arm1a_turbulent_routing"]["status"], "FALSIFIED")

        mut_kg2 = copy.deepcopy(saved_res)
        for bk in ("m6_harness_oracle", "zipf_regime8"):
            mut_kg2["benchmarks"][bk]["phase1b_pruning_on_M_turbulent_p3"]["summary"]["M_physarum_prune"]["75pct"]["test_macro_f1_mean"] = 0.0
        v_kg2 = sim.derive_verdict(mut_kg2, disk_res_sha, disk_prereg_sha, disk_interp_sha)
        self.assertEqual(v_kg2["kill_gates"]["KG_2_arm1b_physarum_pruning"]["status"], "FALSIFIED")

    def test_workspace_hygiene_zero_weights_zero_home_leaks(self) -> None:
        banned_exts = {".pyc", ".pyo", ".npy", ".npz", ".pt", ".pth", ".bin", ".so", ".pkl", ".safetensors"}
        home_str = os.path.expanduser("~")
        for root, dirs, files in os.walk(TRACK_DIR):
            self.assertNotIn("__pycache__", dirs, f"Unexpected __pycache__ in {root}")
            for fname in files:
                fpath = os.path.join(root, fname)
                _, ext = os.path.splitext(fname)
                self.assertNotIn(ext.lower(), banned_exts, f"Banned artifact extension found: {fname}")
                with open(fpath, "rb") as fh:
                    head = fh.read(4)
                self.assertNotEqual(head, b"\x7fELF", f"ELF binary found in track dir: {fname}")
                if ext.lower() in {".py", ".md", ".json"}:
                    with open(fpath, "r", encoding="utf-8") as fh:
                        txt = fh.read()
                    self.assertNotIn(home_str, txt, f"Raw unix home path leak in {fname}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
