# SPDX-License-Identifier: Apache-2.0
"""Adversarial & R5 Negative-Control Unittest Suite for EXP-VEHICLE-OPERATORS-V1.

Covers all 16 preregistered R5 controls (`R5-01`..`R5-16`) plus strict JSON,
AST anti-bypass, symlink/FIFO refusal, Lean injection rejection, and fail-closed
`--static-lean` enforcement. Runs cleanly under `-I -B`, `-I -O -B`, `-I -B -W error`.
Zero bare `assert`s; zero dependency on persisted `STAGE1_VERDICT.json` parity.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import run_vehicle_operators_v1 as runner  # noqa: E402
import vehicle_oracle as oracle  # noqa: E402


class TestVehicleOperatorsR5Controls(unittest.TestCase):
    """All 16 preregistered R5 negative & adversarial controls for EXP-VEHICLE-OPERATORS-V1."""

    def test_r5_01_p1_zero_damping_destabilizes_all_gains(self) -> None:
        exact_v1 = oracle.verify_v1_routh_hurwitz_droop()
        p1 = runner.run_bench_p1(exact_v1)
        self.assertTrue(exact_v1["zero_damping_all_unstable"])
        self.assertTrue(p1["zero_damping_all_unstable"])
        self.assertGreater(p1["zero_damping_min_pos_re_eig"], 0.0)

    def test_r5_02_p1_finite_gain_droop_obstruction_nonzero(self) -> None:
        exact_v1 = oracle.verify_v1_routh_hurwitz_droop()
        self.assertTrue(exact_v1["droop_all_pos"])
        self.assertTrue(exact_v1["droop_monotone_decreasing"])
        for row in exact_v1["rows"]:
            num_str, den_str = row["droop_exact"].split("/")
            self.assertGreater(int(num_str), 0)
            self.assertEqual(int(den_str), 1 + row["gain_k"])

    def test_r5_03_p2_inline4_k2_secondary_force_obstruction(self) -> None:
        exact_v2 = oracle.verify_v2_crank_harmonics_and_lanchester()
        p2 = runner.run_bench_p2(exact_v2)
        self.assertTrue(exact_v2["i4_k2_obstruction_nonzero"])
        self.assertEqual(exact_v2["i4_k2_force"], [8, 0])
        self.assertGreaterEqual(p2["i4_k2_obstruction_retention"], 0.999999)
        self.assertLessEqual(p2["lanchester_2x_max_residual"], 1e-12)

    def test_r5_04_p2_nonmirror_cyclic6_breaks_rocking_moments(self) -> None:
        exact_v2 = oracle.verify_v2_crank_harmonics_and_lanchester()
        p2 = runner.run_bench_p2(exact_v2)
        self.assertEqual(exact_v2["nonmirror6_k1_force"], [0, 0])
        self.assertEqual(exact_v2["nonmirror6_k2_force"], [0, 0])
        self.assertTrue(exact_v2["nonmirror6_moment_obstruction_nonzero"])
        self.assertEqual(exact_v2["nonmirror6_k1_moment"], [-12, -4])
        self.assertGreaterEqual(p2["nonmirror6_k1_moment_norm"], 0.5)
        self.assertGreater(p2["es_mse_nonmirror6"], p2["es_mse_inline6"] * 10.0)

    def test_r5_05_p2_inline6_k3_tertiary_resonance_obstruction(self) -> None:
        exact_v2 = oracle.verify_v2_crank_harmonics_and_lanchester()
        p2 = runner.run_bench_p2(exact_v2)
        self.assertTrue(exact_v2["i6_k3_obstruction_nonzero"])
        self.assertEqual(exact_v2["i6_k3_force"], [12, 0])
        self.assertGreaterEqual(p2["i6_k3_obstruction_retention"], 0.999999)

    def test_r5_06_p3_skewed_update_cauchy_schwarz_penalty(self) -> None:
        exact_v3 = oracle.verify_v3_froude_cauchy_schwarz_and_betz()
        p3 = runner.run_bench_p3(exact_v3)
        self.assertTrue(exact_v3["skew_strict_penalty_all_b_ge_2"])
        self.assertTrue(p3["empirical_skew_kl_strictly_higher_all_b_ge_2"])
        for row in p3["kl_rows"]:
            if row["width_B"] >= 2:
                self.assertGreater(row["empirical_kl_skew"], row["empirical_kl_unif"])

    def test_r5_07_p3_betz_overextraction_choking_and_unphysical_domain(self) -> None:
        exact_v3 = oracle.verify_v3_froude_cauchy_schwarz_and_betz()
        self.assertTrue(exact_v3["betz_identity_all_zero_residual"])
        self.assertEqual(exact_v3["betz_max_cp_exact"], "16/27")
        self.assertEqual(exact_v3["betz_unique_argmax"], ["1/3"])
        self.assertEqual(exact_v3["betz_choking_a_two_thirds_exact"], "8/27")
        self.assertTrue(exact_v3["betz_choking_is_half_peak"])
        self.assertEqual(exact_v3["betz_unphysical_a2_exact"], "8/1")
        self.assertTrue(exact_v3["betz_unphysical_exceeds_ceiling"])

    def test_r5_08_p4_desynchronized_park_null_restores_leakage(self) -> None:
        exact_v4 = oracle.verify_v4_clarke_park_and_regen()
        exact_v5_v6 = oracle.verify_v5_v6_coaxial_cavitation_metacentric()
        p4 = runner.run_bench_p4(exact_v4, exact_v5_v6)
        cp = p4["clarke_park"]
        self.assertTrue(exact_v4["park_desync_leakage_nonzero"])
        self.assertLessEqual(cp["park_dq_leakage"], 1e-12)
        self.assertGreaterEqual(cp["desync_null_leakage"], 0.2)
        self.assertGreaterEqual(cp["static_frame_leakage"], 0.4)

    def test_r5_09_p4_permutation_shroud_null_zero_cavitation_lift(self) -> None:
        exact_v4 = oracle.verify_v4_clarke_park_and_regen()
        exact_v5_v6 = oracle.verify_v5_v6_coaxial_cavitation_metacentric()
        p4 = runner.run_bench_p4(exact_v4, exact_v5_v6)
        cc = p4["coaxial_and_cavitation"]
        self.assertLess(abs(cc["perm_null_cavitation_lift"] - 1.0), 1e-12)
        self.assertGreaterEqual(cc["shroud_cavitation_lift"], 10.0)
        self.assertGreaterEqual(cc["shroud_4bit_mse_gain"], 5.0)

    def test_r5_10_p4_top_heavy_gm_negative_capsizing_witness(self) -> None:
        exact_v4 = oracle.verify_v4_clarke_park_and_regen()
        exact_v5_v6 = oracle.verify_v5_v6_coaxial_cavitation_metacentric()
        p4 = runner.run_bench_p4(exact_v4, exact_v5_v6)
        mr = p4["metacentric_roll"]
        self.assertTrue(mr["exact_q_metacentric_separation_ok"])
        self.assertLessEqual(mr["stable_gm_pos"]["max_amplification"], 1.05)
        self.assertGreaterEqual(mr["capsize_gm_neg"]["final_amplification"], 10.0)

    def test_r5_11_oracle_float_and_alias_ast_injection_rejected(self) -> None:
        real_res = runner.audit_pure_q_oracle_ast(STUDY_DIR / "vehicle_oracle.py", STUDY_DIR)
        self.assertTrue(real_res["oracle_audited"])
        self.assertTrue(real_res["ok"])
        self.assertEqual(real_res["findings"], [])

        poison_cases = [
            "from fractions import Fraction\nx = 1.5\n",
            "from fractions import Fraction\nx = 1 / 2\n",
            "from fractions import Fraction as F\n",
            "import json\n",
            "from fractions import Fraction\ndef f():\n    return float(1)\n",
            "from fractions import Fraction\ndef f():\n    return f'{1}'\n",
            "from fractions import Fraction\ndef dup():\n    return 1\ndef dup():\n    return 2\n",
            "from fractions import Fraction\nx = (1).__class__\n",
        ]
        with tempfile.TemporaryDirectory(prefix="vo_r5_ast_") as tmp:
            root = Path(tmp)
            for idx, src in enumerate(poison_cases):
                p = root / ("poison_" + str(idx) + ".py")
                p.write_text(src, encoding="utf-8")
                res = runner.audit_pure_q_oracle_ast(p, root)
                self.assertFalse(res["ok"], "poison case " + str(idx) + " must fail")
                self.assertGreater(len(res["findings"]), 0)

    def test_r5_12_oracle_duplicate_json_key_and_nan_underflow_rejected(self) -> None:
        with self.assertRaises(ValueError):
            runner.strict_json_loads(b'{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            runner.strict_json_loads(b'{"a": NaN}')
        with self.assertRaises(ValueError):
            runner.strict_json_loads(b'{"a": 1e999}')
        with self.assertRaises(ValueError):
            runner.strict_json_loads(b'{"a": 1e-999}')
        with self.assertRaises(ValueError):
            runner.strict_json_loads(b'{"a": 1}\r\n')
        # Strict JSON eq rejects bool == int and -0.0 == 0.0
        self.assertFalse(runner._strict_json_eq(True, 1))
        self.assertFalse(runner._strict_json_eq(False, 0))
        self.assertFalse(runner._strict_json_eq(-0.0, 0.0))
        self.assertTrue(runner._strict_json_eq(1.5, 1.5))

    def test_r5_13_oracle_symlink_and_fifo_refused(self) -> None:
        with tempfile.TemporaryDirectory(prefix="vo_r5_sym_") as tmp:
            root = Path(tmp)
            real = root / "real.py"
            real.write_text("from fractions import Fraction\n", encoding="utf-8")
            sym = root / "sym_oracle.py"
            os.symlink(str(real), str(sym))
            res_sym = runner.audit_pure_q_oracle_ast(sym, root)
            self.assertFalse(res_sym["oracle_audited"])
            self.assertFalse(res_sym["ok"])

            fifo = root / "fifo_oracle.py"
            os.mkfifo(str(fifo))
            res_fifo = runner.audit_pure_q_oracle_ast(fifo, root)
            self.assertFalse(res_fifo["oracle_audited"])
            self.assertFalse(res_fifo["ok"])

            hyg = runner.audit_workspace_hygiene(root)
            self.assertFalse(hyg["ok"])

    def test_r5_14_stdlib_shadow_rogue_py_allowlist_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="vo_r5_rogue_") as tmp:
            root = Path(tmp)
            (root / "json.py").write_text("x = 1\n", encoding="utf-8")
            hyg = runner.audit_workspace_hygiene(root)
            self.assertFalse(hyg["ok"])
            self.assertIn("ROGUE_ROOT_PY:json.py", hyg["findings"])

    def test_r5_15_lean_sorry_axiom_propext_and_static_mode_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="vo_r5_lean_") as tmp:
            root = Path(tmp)
            lean_copy = root / "lean"
            shutil.copytree(STUDY_DIR / "lean", lean_copy)
            vo = lean_copy / "VehicleOperators.lean"
            orig = vo.read_text(encoding="utf-8")

            # Inject `sorry` -> static scan must catch it
            vo.write_text(orig + "\ntheorem bad_sorry : 1 = 1 := by sorry\n", encoding="utf-8")
            res1 = runner.audit_lean_package(lean_copy, root, run_live_lean=False, min_theorems=120, min_domain_theorems=120)
            self.assertFalse(res1["ok"])
            self.assertIn("SORRY:VehicleOperators.lean", res1["findings"])

            # Inject `axiom` -> static scan must catch it
            vo.write_text(orig + "\naxiom bad_ax : True\n", encoding="utf-8")
            res2 = runner.audit_lean_package(lean_copy, root, run_live_lean=False, min_theorems=120, min_domain_theorems=120)
            self.assertFalse(res2["ok"])
            self.assertIn("AXIOM_DECL:VehicleOperators.lean", res2["findings"])

            # Inject `simp` -> static scan must catch it
            vo.write_text(orig + "\ntheorem bad_simp : 1 = 1 := by simp\n", encoding="utf-8")
            res3 = runner.audit_lean_package(lean_copy, root, run_live_lean=False, min_theorems=120, min_domain_theorems=120)
            self.assertFalse(res3["ok"])
            self.assertIn("SIMP_TACTIC:VehicleOperators.lean", res3["findings"])

            # Clean copy in `--static-lean` CLI mode MUST fail closed with RC=1
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(STUDY_DIR / "run_vehicle_operators_v1.py"), "--static-lean", "--dry-run"],
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(proc.returncode, 1)
            out = json.loads(proc.stdout.strip())
            self.assertEqual(out["axiom_verification_mode"], "STATIC_SCAN_ONLY_UNVERIFIED")
            self.assertFalse(out["kill_gates"]["KG-VO-1"])

    def test_r5_16_prereg_gate_tamper_rejected(self) -> None:
        raw, _ = runner.read_regular_bytes_nofollow(STUDY_DIR / "prereg_vehicle_operators_v1.json", STUDY_DIR)
        prereg = runner.strict_json_loads(raw)
        # Tamper min_theorems upward past actual library count -> KG-VO-1 must flip False
        prereg_bad = json.loads(json.dumps(prereg))
        prereg_bad["kill_gates"]["KG-VO-1"]["min_theorems"] = 9999
        exact_q = oracle.run_all_exact_q_checks()
        p1 = runner.run_bench_p1(exact_q["v1_routh_droop"])
        p2 = runner.run_bench_p2(exact_q["v2_crank_harmonics"])
        p3 = runner.run_bench_p3(exact_q["v3_froude_betz"])
        p4 = runner.run_bench_p4(exact_q["v4_clarke_park_regen"], exact_q["v5_v6_coaxial_cavitation_metacentric"])
        oracle_ast = runner.audit_pure_q_oracle_ast(STUDY_DIR / "vehicle_oracle.py", STUDY_DIR)
        hygiene = runner.audit_workspace_hygiene(STUDY_DIR)
        fake_lean_ok = {
            "ok": True,
            "run_live_lean": True,
            "packages_count": 0,
            "total_theorems": 223,
            "domain_theorems": 130,
            "live": {
                "executed": True,
                "lake_build_rc": 0,
                "lake_build_warnings": 0,
                "leanchecker_vo_rc": 0,
                "literal_empty_axioms_count": 223,
                "nonempty_axiom_theorems": [],
            },
        }
        gates_bad, verdict_bad = runner.evaluate_kill_gates(
            prereg=prereg_bad,
            lean_audit=fake_lean_ok,
            p1=p1,
            p2=p2,
            p3=p3,
            p4=p4,
            oracle_ast=oracle_ast,
            exact_q=exact_q,
            hygiene=hygiene,
        )
        self.assertFalse(gates_bad["KG-VO-1"])
        self.assertEqual(verdict_bad, "FALSIFIED")


if __name__ == "__main__":
    unittest.main(verbosity=2)
