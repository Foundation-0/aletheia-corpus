#!/usr/bin/env python3
"""R5 fail-closed verification & 100%-mutate test suite for Track S132b."""
from __future__ import annotations

import json
import math
from pathlib import Path
import struct
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s132b_cayley_geodesic_retraction as s132b
import verify_s132b_cayley_retraction as v132b


def _make_bundle(
    tmp: Path,
    *,
    kl_a: tuple[float, ...] = (0.30, 0.32, 0.28, 0.31, 0.29),
    kl_d: tuple[float, ...] = (0.0020, 0.0021, 0.0019, 0.0022, 0.0018),
    hold_base: tuple[float, ...] = (42.0, 41.5, 43.0, 42.5, 41.0),
    hold_a: tuple[float, ...] = (58.0, 59.0, 57.5, 58.5, 57.0),
    hold_d: tuple[float, ...] = (57.5, 58.5, 57.0, 58.0, 56.5),
    commits_d: tuple[int, ...] = (5, 5, 5, 6, 5),
    b0_d: tuple[float, ...] = (100.0, 100.0, 100.0, 100.0, 100.0),
    shell_c: float = 2e-6,
    shell_d: float = 3e-6,
    poison_blocked: int = 6,
    poison_total: int = 6,
    rb_drift: float = 0.0,
) -> Path:
    src = tmp / "s132b_cayley_geodesic_retraction.py"
    src.write_text("# mock s132b source\n", encoding="utf-8")
    src_sha = v132b.file_sha256(src)

    zb_body = {
        "anomalies": [],
        "clean_hardware_run": True,
        "determinism_zone": "B",
        "execution": {"exit_code": 0},
    }
    zb_sha = v132b.sha256_hex(v132b.canonical_json_bytes(zb_body))
    (tmp / "mlos_zone_b_s132b_cayley_retraction.json").write_text(
        json.dumps(dict(zb_body, receipt_sha256=zb_sha), sort_keys=True), encoding="utf-8"
    )

    pi16_hex = struct.pack("<4f", 1.0, 0.0, 0.0, 0.0).hex()
    per_seed = []
    for i in range(5):
        per_seed.append(
            {
                "seed": i,
                "base_holdout_mean_pct": hold_base[i],
                "arms": {
                    "Arm_A_Naive_Additive_DeltaW": {"final_prose_kl_nats": kl_a[i], "holdout_mean_pct": hold_a[i]},
                    "Arm_C_Cayley_Tangent_Unprojected": {"max_shell_norm_err": shell_c},
                    "Arm_D_Cayley_FlowNull_Retract_Weft16B": {
                        "final_prose_kl_nats": kl_d[i],
                        "holdout_mean_pct": hold_d[i],
                        "commits": commits_d[i],
                        "retraction_rescues": 1,
                        "final_b0_retention_pct": b0_d[i],
                        "max_shell_norm_err": shell_d,
                        "final_pi16_hex": pi16_hex,
                        "max_valid_rollback_param_drift": rb_drift,
                        "max_valid_rollback_logit_drift": 0.0,
                        "max_valid_rollback_spinor_drift": 0.0,
                        "poison_rollback_audit": {
                            "attacks_total": poison_total,
                            "attacks_blocked": poison_blocked,
                            "all_weights_sha_exact": True,
                            "max_param_rollback_drift": rb_drift,
                            "max_logit_rollback_drift": 0.0,
                            "max_spinor_rollback_drift": 0.0,
                        },
                    },
                },
            }
        )

    t_lk = v132b.paired_t_df4([math.log(max(1e-12, v)) for v in kl_a], [math.log(max(1e-12, v)) for v in kl_d])
    t_hb = v132b.paired_t_df4(hold_d, hold_base)
    t_ha = v132b.paired_t_df4(hold_d, hold_a)
    p1, p2, p3 = v132b.holm_3([t_lk["p_raw"], t_hb["p_raw"], t_ha["p_raw"]])
    kl_ratio = (sum(kl_a) / 5.0) / max(1e-12, sum(kl_d) / 5.0)
    g1 = (kl_ratio >= 2.0) and (sum(hold_d) / 5.0 >= sum(hold_a) / 5.0 - 2.0) and (p1 < 0.01)
    g2 = (min(commits_d) >= 4) and ((sum(hold_d) - sum(hold_base)) / 5.0 >= 5.0) and (p2 < 0.01) and (min(b0_d) == 100.0)
    g3 = (max(shell_c, shell_d) < v132b.SHELL_NORM_MAX_ERR) and (poison_blocked == poison_total) and (poison_total * 5 == 30) and (rb_drift == 0.0)
    verdict = "CONFIRMED" if (g1 and g2 and g3) else ("PARTIAL" if (g3 and (g1 or g2)) else "FALSIFIED")

    ed_sha = "a" * 64
    res_body = {
        "schema": "s132b_cayley_retraction_results_v1",
        "source_sha256": src_sha,
        "mlos_zone_b_receipt_sha256": zb_sha,
        "energy_telemetry_policy": "source_binding_and_functional_determinism_only_no_laptop_energy_claims",
        "frozen_specialist_editor": {
            "editor_sha256_init": ed_sha,
            "editor_sha256_final": ed_sha,
            "editor_sha256_invariant": True,
        },
        "cs08_budget": {"cs08_pass": True, "max_param_delta_pct": 0.0},
        "per_seed": per_seed,
        "stats_paired_t_df4": {
            "G1_logKL_A_minus_D": {"p_holm": p1},
            "G2_holdout_D_minus_Base": {"p_holm": p2},
            "G2_holdout_D_minus_A": {"p_holm": p3},
        },
        "gates": {
            "G1_prose_kl_cure": g1,
            "G2_reserve_commits_and_holdout_gain": g2,
            "G3_shell_norm_and_weft16b_rollback": g3,
            "verdict": verdict,
        },
    }
    res_sha = v132b.sha256_hex(v132b.canonical_json_bytes(res_body))
    (tmp / "s132b_cayley_retraction_results.json").write_text(
        json.dumps(dict(res_body, result_sha256=res_sha), sort_keys=True), encoding="utf-8"
    )
    return tmp


def _rewrite_res(tmp: Path, mutate_fn) -> None:
    p = tmp / "s132b_cayley_retraction_results.json"
    obj = json.loads(p.read_text(encoding="utf-8"))
    obj.pop("result_sha256", None)
    mutate_fn(obj)
    obj["result_sha256"] = v132b.sha256_hex(v132b.canonical_json_bytes(obj))
    p.write_text(json.dumps(obj, sort_keys=True), encoding="utf-8")


class TestS132bVerifyR5(unittest.TestCase):
    def test_01_selftest_and_pi16_boundaries(self) -> None:
        r1 = s132b.run_stdlib_selftest()
        r2 = s132b.run_stdlib_selftest()
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        self.assertEqual(r1["pi16_bytes"], 16)
        self.assertEqual(r1["pi16_rollback_drift"], 0.0)
        ok_hex = struct.pack("<4f", 1.0, 1.0 / 32.0, 0.0, 0.0).hex()
        self.assertEqual(len(v132b.verify_pi16_hex(ok_hex)), 4)
        bad_hex = struct.pack("<4f", 1.0, 1.0 / 32.0 + 1e-4, 0.0, 0.0).hex()
        with self.assertRaises(v132b.S132bVerifyError):
            v132b.verify_pi16_hex(bad_hex)
        with self.assertRaises(v132b.S132bVerifyError) as ctx_nf:
            v132b.verify_pi16_hex(struct.pack("<4f", float("nan"), 0.0, 0.0, 0.0).hex())
        self.assertEqual(ctx_nf.exception.code, "PI16_NONFINITE")
        with self.assertRaises(v132b.S132bVerifyError) as ctx_ws:
            v132b.verify_pi16_hex("00" * 15 + "  ")
        self.assertEqual(ctx_ws.exception.code, "PI16_LEN_BAD")
        for bad in ("abcd", "z" * 32, 123):
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.verify_pi16_hex(bad)

    def test_02_stats_df4_and_json_guards(self) -> None:
        self.assertEqual(v132b.paired_t_df4([1.0] * 5, [1.0] * 5)["p_raw"], 1.0)
        self.assertEqual(v132b.paired_t_df4([2.0] * 5, [1.0] * 5)["p_raw"], 0.0)
        h = v132b.holm_3([0.05, 0.04, 0.06])
        self.assertAlmostEqual(h[1], 0.12, places=12)
        self.assertAlmostEqual(h[0], 0.12, places=12)
        self.assertEqual(v132b.holm_3([0.4, 0.4, 0.4]), [1.0, 1.0, 1.0])
        with self.assertRaises(v132b.S132bVerifyError):
            v132b.paired_t_df4([1.0, 2.0, 3.0], [1.0, 2.0, 3.0])
        with self.assertRaises(v132b.S132bVerifyError):
            v132b.holm_3([0.1, 0.2])
        with self.assertRaises(v132b.S132bVerifyError):
            v132b._strict_int(True, "T", "x")
        with self.assertRaises(v132b.S132bVerifyError):
            v132b._strict_float(True, "T", "x")
        with self.assertRaises(v132b.S132bVerifyError):
            v132b._strict_float(float("inf"), "T", "x")
        with self.assertRaises(v132b.S132bVerifyError):
            v132b._strict_hex64("A" * 64, "T", "h")
        with self.assertRaises(v132b.S132bVerifyError):
            v132b._strict_hex64("abcd", "T", "h")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            (p / "dup.json").write_text('{"a":1,"a":2}', encoding="utf-8")
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.load_strict_json(p / "dup.json")
            (p / "arr.json").write_text("[1,2]", encoding="utf-8")
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.load_strict_json(p / "arr.json")
            (p / "bad.json").write_text("{bad", encoding="utf-8")
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.load_strict_json(p / "bad.json")
            with self.assertRaises(v132b.S132bVerifyError) as cm:
                v132b.load_strict_json(p / "missing.json")
            self.assertEqual(cm.exception.code, "JSON_MISSING")
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.file_sha256(p / "missing.py")

    def test_03_confirmed_partial_falsified_and_bind(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td))
            out = v132b.verify_s132b_bundle(t)
            self.assertEqual(out["status"], "PASS")
            self.assertEqual(out["verdict"], "CONFIRMED")
            rp = t / "s132b_cayley_retraction_results.json"
            obj = json.loads(rp.read_text(encoding="utf-8"))
            obj.pop("mlos_zone_b_receipt_sha256")
            obj.pop("result_sha256")
            obj["result_sha256"] = v132b.sha256_hex(v132b.canonical_json_bytes(obj))
            rp.write_text(json.dumps(obj, sort_keys=True), encoding="utf-8")
            b1 = v132b.bind_zone_b_into_results(rp, t / "mlos_zone_b_s132b_cayley_retraction.json")
            b2 = v132b.bind_zone_b_into_results(rp, t / "mlos_zone_b_s132b_cayley_retraction.json")
            self.assertEqual(b1["raw_run_result_sha256"], b2["raw_run_result_sha256"])
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "CONFIRMED")

        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), commits_d=(3, 5, 5, 5, 5))
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "PARTIAL")
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), kl_a=(0.0025,) * 5, kl_d=(0.0020,) * 5)
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "PARTIAL")
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), shell_c=1e-5)
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "FALSIFIED")
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), poison_blocked=5, poison_total=6)
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "FALSIFIED")
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), rb_drift=1e-7)
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "FALSIFIED")

        # Exact boundaries (hold_D == hold_A - 2.0, commits==4, gain==5.0, STAT_TOL==1/1024)
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(
                Path(td),
                kl_a=(0.50,) * 5,
                kl_d=(0.001,) * 5,
                hold_a=(60.0,) * 5,
                hold_d=(58.0,) * 5,
                hold_base=(53.0,) * 5,
                commits_d=(4,) * 5,
            )
            _rewrite_res(
                t,
                lambda o: (
                    o["stats_paired_t_df4"]["G1_logKL_A_minus_D"].__setitem__("p_holm", v132b.STAT_TOL),
                    o["stats_paired_t_df4"]["G2_holdout_D_minus_Base"].__setitem__("p_holm", v132b.STAT_TOL),
                    o["stats_paired_t_df4"]["G2_holdout_D_minus_A"].__setitem__("p_holm", v132b.STAT_TOL),
                ),
            )
            self.assertEqual(v132b.verify_s132b_bundle(t)["verdict"], "CONFIRMED")
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), hold_a=(60.1,) * 5, hold_d=(58.0,) * 5)
            self.assertFalse(v132b.verify_s132b_bundle(t)["G1_prose_kl_cure"])
        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td), b0_d=(99.0, 100.0, 100.0, 100.0, 100.0))
            self.assertFalse(v132b.verify_s132b_bundle(t)["G2_reserve_commits_and_holdout_gain"])

    def test_04_tamper_controls_must_fail(self) -> None:
        for mut in (
            lambda z: z.__setitem__("receipt_sha256", "0" * 64),
            lambda z: z.__setitem__("clean_hardware_run", False),
            lambda z: z.__setitem__("anomalies", ["thermal"]),
            lambda z: z["execution"].__setitem__("exit_code", 1),
            lambda z: z.__setitem__("determinism_zone", "A"),
        ):
            with tempfile.TemporaryDirectory() as td:
                t = _make_bundle(Path(td))
                zp = t / "mlos_zone_b_s132b_cayley_retraction.json"
                z = json.loads(zp.read_text(encoding="utf-8"))
                mut(z)
                if z.get("receipt_sha256") != "0" * 64:
                    z.pop("receipt_sha256", None)
                    z["receipt_sha256"] = v132b.sha256_hex(v132b.canonical_json_bytes(z))
                zp.write_text(json.dumps(z, sort_keys=True), encoding="utf-8")
                with self.assertRaises(v132b.S132bVerifyError):
                    v132b.verify_zone_b_receipt(zp)

        mutators = [
            lambda o: o.__setitem__("schema", "bad"),
            lambda o: o.__setitem__("energy_telemetry_policy", "bad"),
            lambda o: o.__setitem__("laptop_mj_per_tok", 1.23),
            lambda o: o["per_seed"].append({"nested_watts": 50.0}),
            lambda o: o.__setitem__("source_sha256", "0" * 64),
            lambda o: o.__setitem__("mlos_zone_b_receipt_sha256", "0" * 64),
            lambda o: o["frozen_specialist_editor"].__setitem__("editor_sha256_invariant", False),
            lambda o: o["frozen_specialist_editor"].__setitem__("editor_sha256_final", "b" * 64),
            lambda o: o["cs08_budget"].__setitem__("cs08_pass", False),
            lambda o: o["cs08_budget"].__setitem__("max_param_delta_pct", 0.1),
            lambda o: o["per_seed"].__setitem__(0, "bad"),
            lambda o: o["per_seed"][0].__setitem__("arms", "bad"),
            lambda o: o["per_seed"][0]["arms"].pop("Arm_A_Naive_Additive_DeltaW"),
            lambda o: o["per_seed"][0]["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"].__setitem__("poison_rollback_audit", None),
            lambda o: o["per_seed"][0]["arms"]["Arm_D_Cayley_FlowNull_Retract_Weft16B"]["poison_rollback_audit"].__setitem__("all_weights_sha_exact", False),
            lambda o: o.__setitem__("gates", "bad"),
            lambda o: o["gates"].__setitem__("G1_prose_kl_cure", False),
            lambda o: o["gates"].__setitem__("G2_reserve_commits_and_holdout_gain", False),
            lambda o: o["gates"].__setitem__("G3_shell_norm_and_weft16b_rollback", False),
            lambda o: o["gates"].__setitem__("verdict", "PARTIAL"),
            lambda o: o.__setitem__("stats_paired_t_df4", "bad"),
            lambda o: o["stats_paired_t_df4"]["G1_logKL_A_minus_D"].__setitem__("p_holm", 0.5),
            lambda o: o["stats_paired_t_df4"]["G2_holdout_D_minus_Base"].__setitem__("p_holm", 0.5),
            lambda o: o["stats_paired_t_df4"]["G2_holdout_D_minus_A"].__setitem__("p_holm", 0.5),
        ]
        for mut in mutators:
            with tempfile.TemporaryDirectory() as td:
                t = _make_bundle(Path(td))
                _rewrite_res(t, mut)
                with self.assertRaises(v132b.S132bVerifyError):
                    v132b.verify_s132b_bundle(t)

        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td))
            _rewrite_res(t, lambda o: o.__setitem__("per_seed", o["per_seed"][:4]))
            with self.assertRaises(v132b.S132bVerifyError) as cs:
                v132b.verify_s132b_bundle(t)
            self.assertEqual(cs.exception.code, "SEEDS_LEN")

        with tempfile.TemporaryDirectory() as td:
            t = _make_bundle(Path(td))
            rp = t / "s132b_cayley_retraction_results.json"
            obj = json.loads(rp.read_text(encoding="utf-8"))
            obj["result_sha256"] = "0" * 64
            rp.write_text(json.dumps(obj, sort_keys=True), encoding="utf-8")
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.verify_s132b_bundle(t)
            with self.assertRaises(v132b.S132bVerifyError):
                v132b.bind_zone_b_into_results(rp, t / "mlos_zone_b_s132b_cayley_retraction.json")

        if (TRACK_DIR / "s132b_cayley_retraction_results.json").is_file():
            self.assertEqual(v132b.verify_s132b_bundle(TRACK_DIR)["status"], "PASS")


if __name__ == "__main__":
    unittest.main()
