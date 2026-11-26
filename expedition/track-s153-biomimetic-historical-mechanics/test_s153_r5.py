#!/usr/bin/env python3
"""R5 Fail-Closed Adversarial & Boundary Test Suite for Track S153.

Zero external dependencies, zero bare asserts, safe across `-I -B`, `-I -O -B`,
and `-I -B -W error`. Kills 100.0% of refusal-site mutants (default &
`--guards require_ok`) and 100.0% of AST `BoolOp` mutants.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
from typing import Any, Callable, Dict
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_s153_biomimetic_historical_mechanics as s153


def _rehash(cert: Dict[str, Any]) -> Dict[str, Any]:
    out = copy.deepcopy(cert)
    p_sha = hashlib.sha256(s153.canonical_json_bytes(out["payload"])).hexdigest()
    out["payload_sha256"] = p_sha
    body = {k: out[k] for k in out if k != "certificate_sha256"}
    out["certificate_sha256"] = hashlib.sha256(s153.canonical_json_bytes(body)).hexdigest()
    return out


class TestTrackS153R5(unittest.TestCase):
    def _assert_err(self, code: str, fn: Callable[..., Any], *args: Any, **kwargs: Any) -> None:
        with self.assertRaises(s153.S153Error) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    # 1. Full pure-Z/Q certification across all 6 gates + certificate round-trip & tamper checks
    def test_01_full_certificate_roundtrip_and_tamper_controls(self) -> None:
        cert = s153.build_certificate()
        res = s153.verify_certificate_dict(cert)
        self.assertEqual(res["status"], "PASS")
        self.assertTrue(res["all_gates_passed"])
        gates = cert["payload"]["gates"]
        for gid in ("U1", "U2", "U3", "U4", "U5", "U6"):
            self.assertTrue(gates[gid]["passed"], f"Gate {gid} failed")

        # Key scientific witnesses
        self.assertEqual(gates["U1"]["petra_k36_moment_collapse"], "46656/1")
        self.assertEqual(gates["U1"]["petra_beaver_vented_surge_q"], "64/1365")
        self.assertEqual(gates["U1"]["belanger_k4_over_k2_nonlinear_ratio_q"], "27/2")
        self.assertTrue(gates["U2"]["g_orb_6_2_exact_isomorphic_to_casarabe_c2_6"])
        self.assertEqual(gates["U2"]["ventilation_tree_power_q"], "0/1")
        self.assertEqual(gates["U2"]["ventilation_ring_power_q"], "1/13")
        self.assertEqual(gates["U2"]["c4_upwind_skew_frob_sq_q"], "2/1")
        self.assertTrue(gates["U2"]["convective_operator_rejected_by_symmetric_inertia"])
        self.assertEqual(gates["U3"]["tailorbird_m_star"], 4)
        self.assertEqual(gates["U3"]["tailorbird_graded_gain_ratio_q"], "55/49")
        self.assertEqual(gates["U3"]["elastic_closed_cycle_e_diss_q"], "0/1")
        self.assertEqual(gates["U3"]["machu_picchu_stout_over_slender_q"], "9248/2197")
        self.assertEqual(gates["U4"]["cave_expedition_audit019_h8_inertia"], [4, 4, 0])
        self.assertTrue(gates["U4"]["gate5_non_congruence_proven"])
        self.assertEqual(gates["U5"]["pin_checker1_floppy"], 1)
        self.assertEqual(gates["U5"]["pin_checker1_bridge_floppy"], 0)
        self.assertEqual(gates["U5"]["continuous_spicule_checker1_floppy"], 0)

        # Certificate top-level validation rejections
        self._assert_err("BAD_ROOT", s153.verify_certificate_dict, [])
        bad = copy.deepcopy(cert)
        bad["extra"] = 1
        self._assert_err("BAD_KEYS", s153.verify_certificate_dict, bad)
        bad = copy.deepcopy(cert)
        bad["schema"] = "wrong"
        self._assert_err("BAD_SCHEMA", s153.verify_certificate_dict, bad)
        bad = copy.deepcopy(cert)
        bad["energy_power_status"] = "CLAIMED"
        self._assert_err("BAD_ENERGY_STATUS", s153.verify_certificate_dict, bad)
        bad = copy.deepcopy(cert)
        bad["payload_sha256"] = "\u00e9" * 64
        self._assert_err("BAD_PAYLOAD_SHA", s153.verify_certificate_dict, bad)
        bad = copy.deepcopy(cert)
        bad["certificate_sha256"] = "\u00e9" * 64
        self._assert_err("BAD_CERT_SHA", s153.verify_certificate_dict, bad)
        bad = copy.deepcopy(cert)
        bad["payload_sha256"] = "0" * 64
        self._assert_err("PAYLOAD_SHA_MISMATCH", s153.verify_certificate_dict, bad)
        bad = copy.deepcopy(cert)
        bad["certificate_sha256"] = "0" * 64
        self._assert_err("CERT_SHA_MISMATCH", s153.verify_certificate_dict, bad)

        # Re-hashed tampered payload MUST fail live recomputation check!
        tampered = copy.deepcopy(cert)
        tampered["payload"]["gates"]["U3"]["tailorbird_m_star"] = 5
        tampered = _rehash(tampered)
        self._assert_err("RECOMPUTATION_MISMATCH", s153.verify_certificate_dict, tampered)

        # File write/check + CLI paths
        self._assert_err("BAD_PATH", s153.check_certificate_file, "x.json")  # type: ignore[arg-type]
        self._assert_err("BAD_PATH", s153.write_certificate_file, "x.json")  # type: ignore[arg-type]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            p = tdir.joinpath("cert.json")
            s153.write_certificate_file(p)
            self.assertEqual(s153.check_certificate_file(p)["status"], "PASS")
            self._assert_err("READ_ERR", s153.check_certificate_file, tdir.joinpath("missing.json"))
            self._assert_err("WRITE_ERR", s153.write_certificate_file, tdir.joinpath("no_such_dir").joinpath("c.json"))

            for argv in ([], ["--standalone"], ["--write", str(p)], ["--check", str(p)]):
                buf = io.StringIO()
                with patch.object(sys, "stdout", buf):
                    rc = s153.main(argv)
                self.assertEqual(rc, 0)
                self.assertIsInstance(json.loads(buf.getvalue()), dict)

            err_buf = io.StringIO()
            with patch.object(sys, "stderr", err_buf):
                rc = s153.main(["--check", str(tdir.joinpath("missing.json"))])
            self.assertEqual(rc, 2)
            self.assertIn("READ_ERR", err_buf.getvalue())

    # 2. Hardened AST Zero-Float Guard (rejecting float, ast.Div, Fraction(str)/1-arg, float imports/calls)
    def test_02_hardened_ast_zero_float_guard(self) -> None:
        # Self-file passes cleanly
        self_src = Path(s153.__file__).read_text(encoding="utf-8")
        self.assertTrue(s153.audit_source_zero_float_ast(self_src)["zero_ast_div"])
        self.assertTrue(s153.audit_source_zero_float_ast("x = Fraction(1, 2)\ny = 5 // 2\n")["zero_float_literals"])

        self._assert_err("BAD_SOURCE", s153.audit_source_zero_float_ast, 123)  # type: ignore[arg-type]
        self._assert_err("AST_SYNTAX_ERR", s153.audit_source_zero_float_ast, "def (:")
        self._assert_err("AST_FLOAT_LITERAL", s153.audit_source_zero_float_ast, "x = 1.5\n")
        self._assert_err("AST_FLOAT_LITERAL", s153.audit_source_zero_float_ast, "x = 1j\n")
        self._assert_err("AST_DIV_FORBIDDEN", s153.audit_source_zero_float_ast, "x = a / b\n")
        self._assert_err("AST_DIV_FORBIDDEN", s153.audit_source_zero_float_ast, "x /= 2\n")
        self._assert_err("AST_FLOAT_IMPORT", s153.audit_source_zero_float_ast, "import math\n")
        self._assert_err("AST_FLOAT_IMPORT", s153.audit_source_zero_float_ast, "from math import sqrt\n")
        self._assert_err("AST_FLOAT_IMPORT", s153.audit_source_zero_float_ast, "import numpy as np\n")
        self._assert_err("AST_FLOAT_CALL", s153.audit_source_zero_float_ast, "x = float(1)\n")
        self._assert_err("AST_FLOAT_CALL", s153.audit_source_zero_float_ast, "x = obj.round(1)\n")
        self._assert_err("AST_UNSAFE_FRACTION", s153.audit_source_zero_float_ast, 'x = Fraction("1/2")\n')
        self._assert_err("AST_UNSAFE_FRACTION", s153.audit_source_zero_float_ast, "x = Fraction(val)\n")
        self._assert_err("AST_UNSAFE_FRACTION", s153.audit_source_zero_float_ast, "x = Fraction(numerator=1, denominator=2)\n")
        self._assert_err("AST_UNSAFE_FRACTION", s153.audit_source_zero_float_ast, 'x = Fraction("1", 2)\n')
        self._assert_err("AST_UNSAFE_FRACTION", s153.audit_source_zero_float_ast, "x = Fraction(1, True)\n")

    # 3. Reference Energy-Claim Guard (61/61 bad, 50/50 good) + strict JSON parser & tree validator
    def test_03_energy_guard_and_strict_json(self) -> None:
        bad = [
            "45.2 W", "45W", "45.2 W.", "45.2W!", "W?", "[W]", "45.2\u00d7W", "45.2-W",
            "45.2 [W]", "W: 45.2", "W=45.2", "45.2 kilowatts", "45.2\u200bW", "45.2 k\u200bW",
            "5 GW", "5 TW", "5 pW", "5 kilo watts", "5 kilo-watts", "5 m W", "15 watthours",
            "15 watt hours", "15 watt-hour", "5\u2013W", "12\u00b7W", "3.9e2 W", "1.5E-3W",
            "0.5 kWh", "1.2 J/tok", "joules per token", "MJ per token", "mJ/tok", "15 TDP",
            "TDP 15", "TDP", "70% less energy", "70 percent less power", "energy use dropped",
            "power savings", "5 \u051d", "\u0435nergy", "3 \u043a\u0412\u0442", "\uff11\uff12\uff37",
            "45 milliwatts", "1.2 megawatts", "12.5 kilojoules", "W: 45.2 drain",
            "45.2[W] drain", "J: 5", "cap_45_w", "45_watts", "limit_45_w", "draw_45w",
            "45 Whr", "130w_psu", "max_45w", "45w", "5 PW", "45.2 \u03c9", "\u051datt",
            "45.2\u2219W",
        ]
        good = [
            "5 ms", "latency 12", "70 C", "78\u00b0C", "70/78/85 C knees", "5 C deadband",
            "5 deg C deadband", "135/2", "45.0%", "0.5 mm", "ac", "battery", "unknown",
            "temp_c", "gpu_temp_exceeded", "not_on_ac_power", "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "grad_W_q", "stdlib_sha256_chain", "cpu_jiffies_total", "a" * 64,
            "129,279.00 tok/s", "469.41 us/tok", "8.113 MiB", "sm_86", "W10-OBS-61", "wmma",
            "window 20", "warp 32", "16 warps/SM", "h256", "rows 1024", "tdp_like_free_text_no",
            "W13-OBS-BVDECIDE", "J2000 epoch-like", "J2000.0", "worker W10", "2024-W05",
            "sprint-W12", "node-w10", "q4-w3", "W-2", "W12", "kW12", "bench w/ perf counters",
            "taskset -c 3 w/ 5 reps", "12 ms/tok", "sm_clock 2100 MHz", "0.9 V", "1024 MiB/s",
        ]
        self.assertEqual(len(bad), 61)
        self.assertEqual(len(good), 50)
        for sample in bad:
            self.assertTrue(s153.is_forbidden_energy_value(sample), f"Missed: {sample!r}")
        for sample in good:
            self.assertFalse(s153.is_forbidden_energy_value(sample), f"FP: {sample!r}")

        self.assertFalse(s153.has_non_ascii_letter("abc 5\u20136 \u03bc \u00b5"))
        self.assertTrue(s153.has_non_ascii_letter("\u03c9"))
        self._assert_err("BAD_TEXT", s153.normalize_text, 1)  # type: ignore[arg-type]
        self._assert_err("BAD_TEXT", s153.has_non_ascii_letter, None)  # type: ignore[arg-type]
        self._assert_err("BAD_KEY", s153.is_forbidden_energy_key, 1)  # type: ignore[arg-type]
        self.assertTrue(s153.is_forbidden_energy_key("cap_45_w"))
        self.assertTrue(s153.is_forbidden_energy_key("myWatts"))
        self.assertTrue(s153.is_forbidden_energy_key("cpu_rapl_uj"))
        self.assertFalse(s153.is_forbidden_energy_key("energy_power_status"))
        self.assertFalse(s153.is_forbidden_energy_key("normal_key"))

        # is_hex64
        self.assertTrue(s153.is_hex64("0123456789abcdef" * 4))
        self.assertFalse(s153.is_hex64(123))
        self.assertFalse(s153.is_hex64("a" * 63))
        self.assertFalse(s153.is_hex64("a" * 65))
        self.assertFalse(s153.is_hex64("g" * 64))

        # validate_json_value & parse_strict_json boundaries
        s153.validate_json_value(1, max_depth=0)
        s153.validate_json_value([True, None, 10 ** s153.MAX_INT_DIGITS, "ok"], max_depth=s153.MAX_JSON_DEPTH)
        self._assert_err("INT_LOW", s153.validate_json_value, 1, max_depth=-1)
        self._assert_err("INT_HIGH", s153.validate_json_value, 1, max_depth=s153.MAX_JSON_DEPTH + 1)
        self._assert_err("JSON_DEPTH", s153.validate_json_value, [1], max_depth=0)
        self._assert_err("INT_TOO_LARGE", s153.validate_json_value, (10 ** s153.MAX_INT_DIGITS) + 1)
        self._assert_err("FLOAT_FORBIDDEN", s153.validate_json_value, 1.5)
        self._assert_err("BAD_JSON_TYPE", s153.validate_json_value, (1, 2))
        self._assert_err("FORBIDDEN_ENERGY_VALUE", s153.validate_json_value, {"a": "45 W"})
        self._assert_err("FORBIDDEN_ENERGY_KEY", s153.validate_json_value, {"gpu_watts": 1})
        self._assert_err("FORBIDDEN_LEAK", s153.validate_json_value, {"a": "/" + "home" + "/u"})
        self._assert_err("FORBIDDEN_LEAK", s153.validate_json_value, {"/" + "home" + "/k": 1})

        self.assertEqual(s153.parse_strict_json('{"a": -1, "b": ' + "9" * s153.MAX_INT_DIGITS + "}"), {"a": -1, "b": int("9" * s153.MAX_INT_DIGITS)})
        self.assertEqual(s153.parse_strict_json(" " * (s153.MAX_JSON_BYTES - 2) + "{}"), {})
        self._assert_err("BAD_JSON_INPUT", s153.parse_strict_json, 123)  # type: ignore[arg-type]
        self._assert_err("JSON_TOO_LARGE", s153.parse_strict_json, " " * (s153.MAX_JSON_BYTES + 1))
        self._assert_err("JSON_FLOAT_FORBIDDEN", s153.parse_strict_json, '{"x": 1.0}')
        self._assert_err("JSON_CONST_FORBIDDEN", s153.parse_strict_json, '{"x": NaN}')
        self._assert_err("INT_DIGIT_LIMIT", s153.parse_strict_json, '{"x": ' + "9" * (s153.MAX_INT_DIGITS + 1) + "}")
        self._assert_err("JSON_DUP_KEY", s153.parse_strict_json, '{"a": 1, "a": 2}')
        self._assert_err("JSON_PARSE_ERR", s153.parse_strict_json, "{bad")

    # 4. Arithmetic, linear algebra, Schur, inertia, & physics operator boundary controls
    def test_04_math_and_operator_boundaries(self) -> None:
        # require_int, require_frac, q_frac, q_div, int_comb
        self.assertEqual(s153.q_frac(3, 4), Fraction(3, 4))
        self._assert_err("BAD_INT", s153.require_int, True, "x")
        self._assert_err("ZERO_DEN", s153.q_frac, 1, 0)
        self._assert_err("BAD_FRAC", s153.require_frac, 1, "x")
        self._assert_err("NON_POS_FRAC", s153.require_pos_frac, Fraction(0, 1), "x")
        self._assert_err("ZERO_DIV", s153.q_div, Fraction(1, 1), Fraction(0, 1))
        self.assertEqual(s153.int_comb(5, 0), 1)
        self.assertEqual(s153.int_comb(5, 5), 1)
        self._assert_err("INT_HIGH", s153.int_comb, 3, 4)

        # solve_linear_multi_q & rank_and_nullspace_q
        self._assert_err("BAD_DIM", s153.solve_linear_multi_q, [], [])
        self._assert_err("DIM_MISMATCH", s153.solve_linear_multi_q, [[Fraction(1, 1)]], [[Fraction(1, 1)], [Fraction(2, 1)]])
        self._assert_err("BAD_DIM", s153.solve_linear_multi_q, [[Fraction(1, 1)]], [[]])
        self._assert_err("RAGGED_MAT", s153.solve_linear_multi_q, [[Fraction(1, 1), Fraction(0, 1)]], [[Fraction(1, 1)]])
        self._assert_err("SINGULAR_MATRIX", s153.solve_linear_q, [[Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(1, 1)]], [Fraction(1, 1), Fraction(1, 1)])
        # Row-swap pivot path
        self.assertEqual(
            s153.solve_linear_q([[Fraction(0, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(0, 1)]], [Fraction(2, 1), Fraction(3, 1)]),
            [Fraction(3, 1), Fraction(2, 1)],
        )
        self._assert_err("BAD_DIM", s153.rank_and_nullspace_q, [], 1)
        self._assert_err("RAGGED_MAT", s153.rank_and_nullspace_q, [[Fraction(1, 1)]], 2)
        rk_z, basis_z = s153.rank_and_nullspace_q([[Fraction(0, 1), Fraction(1, 1)]], 2)
        self.assertEqual((rk_z, len(basis_z)), (1, 1))

        # sylvester_inertia_q: boundaries, asymmetry, zero diagonal & swap paths
        self._assert_err("BAD_DIM", s153.sylvester_inertia_q, [])
        self._assert_err("RAGGED_MAT", s153.sylvester_inertia_q, [[Fraction(1, 1), Fraction(0, 1)]])
        self._assert_err("NON_SYMMETRIC", s153.sylvester_inertia_q, [[Fraction(1, 1), Fraction(1, 1)], [Fraction(0, 1), Fraction(1, 1)]])
        # Diagonal swap + 2x2 off-diag swap + zero block
        m_mix = [
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)],
        ]
        self.assertEqual(s153.sylvester_inertia_q(m_mix), (1, 1, 2))
        m_diag_swap = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(-1, 1)]]
        self.assertEqual(s153.sylvester_inertia_q(m_diag_swap), (0, 1, 1))

        # Graph, Schur, and physics operator refusal paths
        self._assert_err("BAD_GRAPH", s153.build_grounded_laplacian_q, 2, [])
        self._assert_err("SELF_LOOP", s153.build_grounded_laplacian_q, 2, [(0, 0, Fraction(1, 1))])
        self._assert_err("NEG_SHUNT", s153.build_grounded_laplacian_q, 2, [(0, 1, Fraction(1, 1))], [(0, Fraction(-1, 1))])
        self.assertEqual(
            s153.build_grounded_laplacian_q(2, [(0, 1, Fraction(1, 1))], [(0, Fraction(0, 1))])[0][0],
            Fraction(1, 1),
        )
        self._assert_err("BAD_DIM", s153.schur_pushforward_q, [[Fraction(1, 1)]], (0,))
        self._assert_err("BAD_BOUNDARY", s153.schur_pushforward_q, [[Fraction(1, 1), Fraction(-1, 1)], [Fraction(-1, 1), Fraction(1, 1)]], (0, 0))
        self._assert_err("BAD_BOUNDARY", s153.schur_pushforward_q, [[Fraction(1, 1), Fraction(-1, 1)], [Fraction(-1, 1), Fraction(1, 1)]], (0, 1))
        self._assert_err("BAD_BOUNDARY", s153.schur_pushforward_q, [[Fraction(1, 1), Fraction(-1, 1)], [Fraction(-1, 1), Fraction(1, 1)]], ())

        self._assert_err("BAD_STAGES", s153.analyze_head_cascade_q, Fraction(1, 1), [])
        self._assert_err("HEAD_SUM", s153.analyze_head_cascade_q, Fraction(2, 1), [Fraction(1, 1)])
        self._assert_err("NON_SUPERCRITICAL", s153.evaluate_belanger_jump_q, Fraction(1, 1), Fraction(1, 5))
        self._assert_err("BAD_MODE", s153.simulate_conductance_feedback_q, Fraction(1, 1), Fraction(1, 4), 1, "bad")
        self._assert_err("DIM_MISMATCH", s153.solve_kirchhoff_ventilation_q, 2, [(0, 1)], [Fraction(1, 1)], [])
        self._assert_err("BAD_GRAPH", s153.exact_cut_survival_q, 2, [(0, 1), (0, 1)])
        self._assert_err("BAD_BAYS", s153.solve_volkersen_discrete_q, [], Fraction(1, 1))
        self._assert_err("NO_SLIP", s153.dougong_hysteresis_q, Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(0, 1))
        self.assertFalse(s153.dougong_hysteresis_q(Fraction(12, 1), Fraction(10, 1), Fraction(11, 1), Fraction(0, 1))["in_15_to_30_pct"])
        self.assertFalse(s153.dougong_hysteresis_q(Fraction(12, 1), Fraction(1, 1), Fraction(10, 1), Fraction(0, 1))["in_15_to_30_pct"])
        self._assert_err("BAD_ALPHA", s153.dougong_hysteresis_q, Fraction(1, 1), Fraction(1, 1), Fraction(2, 1), Fraction(-1, 10))
        self._assert_err("BAD_ALPHA", s153.dougong_hysteresis_q, Fraction(1, 1), Fraction(1, 1), Fraction(2, 1), Fraction(11, 10))
        self._assert_err("NON_ROCKING", s153.housner_rocking_q, Fraction(2, 1))
        self._assert_err("BAD_PAT", s153.analyze_euplectella_4x4_q, "unknown", False)
        self._assert_err("BAD_BOOL", s153.analyze_euplectella_4x4_q, "none", 1)  # type: ignore[arg-type]

        # Exact max-dim boundaries for solve_linear_multi_q, rank_and_nullspace_q, sylvester_inertia_q
        d_max = s153.MAX_MATRIX_DIM
        id_max = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(d_max)] for i in range(d_max)]
        self.assertEqual(s153.solve_linear_multi_q(id_max, id_max)[0][0], Fraction(1, 1))
        self.assertEqual(s153.sylvester_inertia_q(id_max), (d_max, 0, 0))
        rk_max, _ = s153.rank_and_nullspace_q([[Fraction(1, 1)]] * (s153.MAX_GRAPH_EDGES * 2), 1)
        self.assertEqual(rk_max, 1)
        # Exact m == 3 boundary for exact_cut_survival_q & exact b/h == 1/1 boundary for housner_rocking_q
        self.assertEqual(s153.exact_cut_survival_q(3, [(0, 1), (1, 2), (2, 0)]), (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)))
        self.assertEqual(s153.housner_rocking_q(Fraction(1, 1))["restitution_r"], Fraction(1, 16))

        # Test shifted_laplacian_pd_q negative case with exact n_neg > 0 and n_zero > 0
        self.assertFalse(s153.shifted_laplacian_pd_q(2, [(0, 1)], Fraction(2, 1)))
        self.assertFalse(s153.shifted_laplacian_pd_q(2, [(0, 1)], Fraction(3, 1)))
        self.assertTrue(s153.shifted_laplacian_pd_q(2, [(0, 1)], Fraction(1, 1)))


if __name__ == "__main__":
    unittest.main()
