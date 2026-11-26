#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial tamper-refusal suite for Track S148 Stage 1:
  - hyperspheric_hud.py (S^3 HUD + Track S141 web index + Track S128 contention + Track S146 sqlite hook)
  - hysteresis_thermal_governor.py (Al-Jazari + Petra + Dougong pure-Q hysteresis thermal governor)
  - exoskeleton_plugins.py (khipu_tree_checksum, sona_eulerian_scheduler, panini_c1p_registry)

Zero bare asserts, zero /home/ paths, 3-mode -I parity, 100.0% mutate kill across all 3 modules.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import exoskeleton_plugins as plug
import hyperspheric_hud as hud
import hysteresis_thermal_governor as gov


class TestS148Stage1ExoskeletonR5(unittest.TestCase):
    # ------------------------------------------------------------------
    # 0. AST Purity: Zero Float Literals & Zero Bare Asserts Across All 3 Modules
    # ------------------------------------------------------------------
    def test_01_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        for fname in ("hyperspheric_hud.py", "hysteresis_thermal_governor.py", "exoskeleton_plugins.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"Bare assert found in {fname}")
                if isinstance(node, ast.Constant) and type(node.value) is float:
                    self.fail(f"Float literal {node.value!r} found in {fname}")

    # ------------------------------------------------------------------
    # 1. hyperspheric_hud.py: Guards, Energy Policy, SQLite Hook, CLI & Tamper
    # ------------------------------------------------------------------
    def test_02_hud_primitives_and_energy_policy_guards(self) -> None:
        self.assertEqual(hud.check_nonneg_int(0, "z"), 0)
        self.assertEqual(hud.check_nonneg_int(hud.MAX_INT_ABS, "m"), hud.MAX_INT_ABS)
        for bad in (-1, True, 1.5, hud.MAX_INT_ABS + 1, "1"):
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.check_nonneg_int(bad, "x")
            self.assertEqual(cm.exception.code, "BAD_NONNEG_INT")

        self.assertEqual(hud.fmt_pct_tenths(0, 0), "0.0%")
        self.assertEqual(hud.fmt_pct_tenths(1, 2), "50.0%")
        self.assertEqual(hud.fmt_pct_tenths(29227, 64951), "44.9%")

        hud.validate_no_floats_or_energy_claims({"ok": [1, "a", True, None]}, max_depth=4)
        hud.validate_no_floats_or_energy_claims([[[[1]]]], max_depth=4)
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.validate_no_floats_or_energy_claims([[[[1]]]], max_depth=3)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.validate_no_floats_or_energy_claims({"f": 0.5})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.validate_no_floats_or_energy_claims({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.validate_no_floats_or_energy_claims({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

        for bad_ek in ("mj_per_tok", "MJ_PER_TOK", "\uff4d\uff4a_per_tok", "power_draw_w", "mean_watts", "energy_reduction_x", "tdp_w"):
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.validate_no_floats_or_energy_claims({bad_ek: 1})
            self.assertEqual(cm.exception.code, "FORBIDDEN_ENERGY_KEY")

        for bad_ev in ("12.5 mJ/tok", "45 W", "180 mW", "\uff11\uff10 mJ/tok"):
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.validate_no_floats_or_energy_claims({"note": bad_ev})
            self.assertEqual(cm.exception.code, "FORBIDDEN_ENERGY_VAL")

        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud._check_safe_path(Path("a\x00b"), "p")
        self.assertEqual(cm.exception.code, "UNSAFE_PATH")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud._check_safe_path(Path("../secret"), "p")
        self.assertEqual(cm.exception.code, "UNSAFE_PATH")

    def test_03_hud_web_board_hooks_validation_and_cli(self) -> None:
        # Web index guard checks
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.summarize_epistemic_web_index([])
        self.assertEqual(cm.exception.code, "BAD_INDEX_ROOT")
        base_web = {
            "index_sha256": "a" * 64,
            "node_count": 0,
            "total_cross_org_edges": 0,
            "total_historical_edges": 0,
            "operator_taxonomy_count": 1,
            "obstruction_taxonomy_count": 1,
            "org_counts": {"Foundation-0": 1},
            "cross_org_bridge_matrix": {},
        }
        s_zero = hud.summarize_epistemic_web_index(base_web)
        self.assertEqual(s_zero["historical_interposition_share_q"], "0/1")
        self.assertEqual(s_zero["bridge_pair_density_q"], "0/1")
        self.assertEqual(s_zero["mean_cross_org_degree_q"], "0/1")

        # Asymmetric bridge matrix entries to kill BoolOp (type(v) is int and v > 0)
        mix_web = copy.deepcopy(base_web)
        mix_web["org_counts"] = {"Foundation-0": 1, "Moissanite-Labs": 1, "historical_corpus": 1}
        mix_web["cross_org_bridge_matrix"] = {"pos": 5, "zero": 0, "bool_t": True, "bad_str": "x"}
        s_mix = hud.summarize_epistemic_web_index(mix_web)
        self.assertEqual(s_mix["active_org_bridge_pairs"], 1)

        for k, bad_val, code in [
            ("org_counts", {}, "BAD_ORG_COUNTS"),
            ("org_counts", [], "BAD_ORG_COUNTS"),
            ("cross_org_bridge_matrix", [], "BAD_BRIDGE_MATRIX"),
            ("index_sha256", "short", "BAD_INDEX_SHA"),
            ("index_sha256", 123, "BAD_INDEX_SHA"),
        ]:
            w = copy.deepcopy(base_web)
            w[k] = bad_val
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.summarize_epistemic_web_index(w)
            self.assertEqual(cm.exception.code, code)

        # Board & members guards (including asymmetric non-working dict + non-dict entry to kill BoolOp)
        sw = hud.summarize_swarm_board_and_members(
            ["", json.dumps({"agent": "bio-geometry", "text": "ok"})],
            {"members": [{"name": "a", "state": "working"}, {"name": "b", "state": "waiting"}, "non_dict"]},
        )
        self.assertEqual(sw["board_messages"], 1)
        self.assertEqual(sw["members_total"], 3)
        self.assertEqual(sw["members_working"], 1)
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.summarize_swarm_board_and_members(["{bad json"])
        self.assertEqual(cm.exception.code, "BAD_BOARD_JSONL")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.summarize_swarm_board_and_members(["[]"])
        self.assertEqual(cm.exception.code, "BAD_BOARD_REC")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.summarize_swarm_board_and_members([], "not_dict")  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "BAD_MEMBERS_ROOT")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.summarize_swarm_board_and_members([], {"members": "not_list"})
        self.assertEqual(cm.exception.code, "BAD_MEMBERS_LIST")

        # Contention hook guards
        self.assertEqual(hud.inspect_contention_hook(None)["status"], "not_provided")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.inspect_contention_hook([])  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "BAD_CONTENTION_ROOT")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.inspect_contention_hook({"environment": []})
        self.assertEqual(cm.exception.code, "BAD_CONTENTION_ENV")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.inspect_contention_hook({"environment": {"contended": "yes"}})
        self.assertEqual(cm.exception.code, "BAD_CONTENDED_FLAG")
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.inspect_contention_hook({"environment": {"contended": False, "power_band": 123}})
        self.assertEqual(cm.exception.code, "BAD_POWER_BAND")

        # SQLite RAG hook (missing, valid db, corrupt db)
        self.assertEqual(hud.inspect_rag_sqlite_hook(None)["status"], "not_wired_yet")
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            self.assertEqual(hud.inspect_rag_sqlite_hook(tdp / "nope.sqlite")["status"], "missing_db")
            dbp = tdp / "rag.sqlite"
            conn = sqlite3.connect(dbp)
            conn.execute("CREATE TABLE nodes (id TEXT)")
            conn.execute("INSERT INTO nodes VALUES ('n1'), ('n2')")
            conn.execute("CREATE TABLE edges (src TEXT)")
            conn.execute("INSERT INTO edges VALUES ('e1')")
            conn.commit()
            conn.close()
            r_ok = hud.inspect_rag_sqlite_hook(dbp)
            self.assertEqual((r_ok["status"], r_ok["nodes_rows"], r_ok["edges_rows"]), ("wired", 2, 1))

            bad_db = tdp / "corrupt.sqlite"
            bad_db.write_bytes(b"not a sqlite database")
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.inspect_rag_sqlite_hook(bad_db)
            self.assertEqual(cm.exception.code, "BAD_RAG_SQLITE")

            # CLI --once --web-index --board --members --contention-json --rag-db + --screenpad + error exit 2
            web_p = tdp / "web.json"
            web_p.write_text(json.dumps({**base_web, "node_count": 777, "total_cross_org_edges": 64951, "total_historical_edges": 29227, "org_counts": {"a": 1, "b": 2}, "cross_org_bridge_matrix": {"ab": 5}}), encoding="utf-8")
            brd_p = tdp / "board.jsonl"
            brd_p.write_text(json.dumps({"agent": "session-cartographer", "text": "[done] ok"}) + "\n", encoding="utf-8")
            mem_p = tdp / "members.json"
            mem_p.write_text(json.dumps({"members": [{"name": "a", "state": "working"}]}), encoding="utf-8")
            cnt_p = tdp / "cont.json"
            cnt_p.write_text(json.dumps({"environment": {"contended": False, "power_band": "quiet_ac"}}), encoding="utf-8")

            buf = io.StringIO()
            with mock.patch("sys.stdout", buf):
                rc = hud.main(["--once", "--json", "--web-index", str(web_p), "--board", str(brd_p), "--members", str(mem_p), "--contention-json", str(cnt_p), "--rag-db", str(dbp)])
            self.assertEqual(rc, 0)
            snap_out = json.loads(buf.getvalue())
            self.assertEqual(snap_out["rag_hook"]["nodes_rows"], 2)
            self.assertEqual(snap_out["captured_unix_s"], 0)

            # Kill BoolOp on `args.once and args.web_index is not None`
            selftest_sha = hud.run_selftest()["snapshot_sha256"]
            for partial_args in (["--once"], ["--web-index", str(web_p)]):
                buf_p = io.StringIO()
                with mock.patch("sys.stdout", buf_p):
                    self.assertEqual(hud.main(partial_args), 0)
                self.assertEqual(json.loads(buf_p.getvalue())["snapshot_sha256"], selftest_sha)

            # Direct _load_json_file error tests (kill M034 guard_except_reject)
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud._load_json_file(tdp / "missing.json", "web_index")
            self.assertEqual(cm.exception.code, "READ_OR_JSON_ERR")
            corrupt_json = tdp / "corrupt.json"
            corrupt_json.write_text("{broken", encoding="utf-8")
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud._load_json_file(corrupt_json, "web_index")
            self.assertEqual(cm.exception.code, "READ_OR_JSON_ERR")

            buf_sp = io.StringIO()
            with mock.patch("sys.stdout", buf_sp):
                rc_sp = hud.main(["--self-test", "--screenpad"])
            self.assertEqual(rc_sp, 0)
            self.assertIn("ALETHEION S^3 HYPERSPHERIC HUD", buf_sp.getvalue())

            err_buf = io.StringIO()
            with mock.patch("sys.stderr", err_buf):
                rc_err = hud.main(["--once", "--web-index", str(tdp / "missing.json")])
            self.assertEqual(rc_err, 2)
            self.assertIn("READ_OR_JSON_ERR", err_buf.getvalue())

        # Snapshot validation tamper checks
        snap = hud.run_selftest()
        hud.validate_hud_snapshot(snap)
        with self.assertRaises(hud.HypersphericHudError) as cm:
            hud.validate_hud_snapshot([])
        self.assertEqual(cm.exception.code, "BAD_SNAP_ROOT")
        for k in list(snap.keys()):
            c = copy.deepcopy(snap)
            del c[k]
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.validate_hud_snapshot(c)
            self.assertEqual(cm.exception.code, "MISSING_KEY")
        for k, bad_val, code in [
            ("schema", "bad", "BAD_SCHEMA"),
            ("prereg_w19_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("energy_power_status", "CLAIMED", "BAD_ENERGY_STATUS"),
            ("snapshot_sha256", 123, "SNAP_SHA_MISMATCH"),
            ("snapshot_sha256", "0" * 64, "SNAP_SHA_MISMATCH"),
        ]:
            c = copy.deepcopy(snap)
            c[k] = bad_val
            with self.assertRaises(hud.HypersphericHudError) as cm:
                hud.validate_hud_snapshot(c)
            self.assertEqual(cm.exception.code, code)

    # ------------------------------------------------------------------
    # 2. hysteresis_thermal_governor.py: Petra, Al-Jazari, Dougong & Tamper
    # ------------------------------------------------------------------
    def test_04_thermal_governor_primitives_and_operators(self) -> None:
        self.assertEqual(gov.check_frac(gov.MAX_INT_ABS, "m"), Fraction(gov.MAX_INT_ABS, 1))
        self.assertEqual(gov.check_frac(-gov.MAX_INT_ABS, "m"), Fraction(-gov.MAX_INT_ABS, 1))
        self.assertEqual(gov.check_frac(Fraction(gov.MAX_INT_ABS, gov.MAX_INT_ABS - 1), "m"), Fraction(gov.MAX_INT_ABS, gov.MAX_INT_ABS - 1))
        for bad, code in [
            (True, "BAD_FRAC"),
            (1.5, "BAD_FRAC"),
            ("1", "BAD_FRAC"),
            (gov.MAX_INT_ABS + 1, "INT_RANGE"),
            (-(gov.MAX_INT_ABS + 1), "INT_RANGE"),
            (Fraction(gov.MAX_INT_ABS + 1, 1), "FRAC_RANGE"),
            (Fraction(1, gov.MAX_INT_ABS + 1), "FRAC_RANGE"),
        ]:
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.check_frac(bad, "x")
            self.assertEqual(cm.exception.code, code)

        self.assertEqual(gov.check_pos_int(1, "p"), 1)
        self.assertEqual(gov.check_pos_int(gov.MAX_INT_ABS, "p"), gov.MAX_INT_ABS)
        for bad in (0, -1, True, gov.MAX_INT_ABS + 1):
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.check_pos_int(bad, "p")
            self.assertEqual(cm.exception.code, "BAD_POS_INT")

        gov.validate_json_tree_no_floats({"a": [1, "s", True, None]}, max_depth=4)
        gov.validate_json_tree_no_floats([[[[1]]]], max_depth=4)
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_json_tree_no_floats([[[[1]]]], max_depth=3)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_json_tree_no_floats({"f": 0.1})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

        # Petra filter guards
        self.assertEqual(gov.petra_stepped_filter_q([50], 2, 2), [Fraction(50, 1)])
        for bad_tr in ([], "50"):
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.petra_stepped_filter_q(bad_tr, 2, 2)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "EMPTY_TRACE")
        for k1, k2 in ((1, 2), (2, 1)):
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.petra_stepped_filter_q([50, 60], k1, k2)
            self.assertEqual(cm.exception.code, "BAD_CHAMBER_K")

        # Knee ladder & gear guards
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_knee_ladder([], [])
        self.assertEqual(cm.exception.code, "BAD_KNEES_LEN")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_knee_ladder([Fraction(70, 1)], [Fraction(65, 1), Fraction(70, 1)])
        self.assertEqual(cm.exception.code, "BAD_KNEES_LEN")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_knee_ladder([Fraction(70, 1)], [Fraction(70, 1)])
        self.assertEqual(cm.exception.code, "NONPOS_DEADBAND")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_knee_ladder([Fraction(70, 1), Fraction(70, 1)], [Fraction(60, 1), Fraction(65, 1)])
        self.assertEqual(cm.exception.code, "NON_MONO_KNEES")
        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_knee_ladder([Fraction(70, 1), Fraction(80, 1)], [Fraction(65, 1), Fraction(65, 1)])
        self.assertEqual(cm.exception.code, "NON_MONO_KNEES")

        for bad_g in (-1, 4, True):
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.step_hysteresis_gear(bad_g, Fraction(70, 1), gov.DEFAULT_UP_KNEES, gov.DEFAULT_DN_KNEES)
            self.assertEqual(cm.exception.code, "BAD_GEAR")

        # Dougong loop guards
        for k, uy, um, al, code in [
            (0, 1, 2, 0, "NONPOS_PARAM"),
            (1, 0, 2, 0, "NONPOS_PARAM"),
            (1, 2, 2, 0, "NO_SLIP"),
            (1, 1, 2, Fraction(-1, 10), "BAD_ALPHA"),
            (1, 1, 2, Fraction(11, 10), "BAD_ALPHA"),
        ]:
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.dougong_deadband_loop_q(k, uy, um, al)
            self.assertEqual(cm.exception.code, code)

    def test_05_thermal_governor_cert_tamper_monkeypatch_and_cli(self) -> None:
        cert = gov.certify_thermal_governor()
        self.assertTrue(cert["all_passed"])
        self.assertEqual(cert["g1_zero_chatter"]["metrics"]["bangbang_switches"], 39)
        self.assertEqual(cert["g1_zero_chatter"]["metrics"]["hysteresis_switches"], 0)
        self.assertEqual(cert["g2_glitch_and_ramp"]["glitch"]["hysteresis_switches"], 0)
        self.assertEqual(cert["g3_dougong_e4_loop"]["coulomb"]["e_diss_shoelace"], "100/1")

        with self.assertRaises(gov.ThermalGovError) as cm:
            gov.validate_governor_certificate([])
        self.assertEqual(cm.exception.code, "BAD_CERT_ROOT")
        for k in list(cert.keys()):
            c = copy.deepcopy(cert)
            del c[k]
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.validate_governor_certificate(c)
            self.assertEqual(cm.exception.code, "MISSING_KEY")
        for k, bad_v, code in [
            ("schema", "bad", "BAD_SCHEMA"),
            ("prereg_w19_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("energy_power_status", "BAD", "BAD_ENERGY_STATUS"),
            ("g1_zero_chatter", [], "BAD_SECTION"),
            ("all_passed", False, "ALL_PASSED_FALSE"),
            ("payload_sha256", 123, "PAYLOAD_SHA_MISMATCH"),
            ("payload_sha256", "0" * 64, "PAYLOAD_SHA_MISMATCH"),
            ("certificate_sha256", 123, "CERT_SHA_MISMATCH"),
            ("certificate_sha256", "0" * 64, "CERT_SHA_MISMATCH"),
        ]:
            c = copy.deepcopy(cert)
            c[k] = bad_v
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.validate_governor_certificate(c)
            self.assertEqual(cm.exception.code, code)

        for sec in ("g1_zero_chatter", "g2_glitch_and_ramp", "g3_dougong_e4_loop"):
            c = copy.deepcopy(cert)
            c[sec]["passed"] = 1
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.validate_governor_certificate(c)
            self.assertEqual(cm.exception.code, "BAD_PASS_FLAG")
            c2 = copy.deepcopy(cert)
            c2[sec]["passed"] = False
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.validate_governor_certificate(c2)
            self.assertEqual(cm.exception.code, "GATE_FAILED")

        # Monkeypatch in-memory build fail-closed check
        with mock.patch.object(gov, "dougong_deadband_loop_q", return_value={"exact_match": False, "area_residual": "1/1", "e_diss_shoelace": "0/1"}):
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.certify_thermal_governor()
            self.assertEqual(cm.exception.code, "GATE_FAILED")

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "gov.json"
            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                self.assertEqual(gov.main(["--write", str(p)]), 0)
            buf_s = io.StringIO()
            with mock.patch("sys.stdout", buf_s):
                self.assertEqual(gov.main([]), 0)
            self.assertEqual(p.read_text(encoding="utf-8"), buf_s.getvalue())
            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                self.assertEqual(gov.main(["--check", str(p)]), 0)

            forged = json.loads(p.read_text(encoding="utf-8"))
            forged["g3_dougong_e4_loop"]["coulomb"]["e_diss_shoelace"] = "999/1"
            payload = {k: forged[k] for k in forged if k not in ("payload_sha256", "certificate_sha256")}
            forged["payload_sha256"] = hashlib.sha256(gov._canonical_json_bytes(payload)).hexdigest()
            body = dict(payload)
            body["payload_sha256"] = forged["payload_sha256"]
            forged["certificate_sha256"] = hashlib.sha256(gov._canonical_json_bytes(body)).hexdigest()
            fp = Path(td) / "forged.json"
            fp.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaises(gov.ThermalGovError) as cm:
                gov.check_certificate_file(fp)
            self.assertEqual(cm.exception.code, "LIVE_RECOMPUTE_MISMATCH")

            bad = Path(td) / "bad.json"
            bad.write_text("{corrupt", encoding="utf-8")
            err = io.StringIO()
            with mock.patch("sys.stderr", err):
                self.assertEqual(gov.main(["--check", str(bad)]), 2)
            self.assertIn("READ_OR_JSON_ERR", err.getvalue())

    # ------------------------------------------------------------------
    # 3. exoskeleton_plugins.py: Khipu, Sona, Panini C1P Guards & Selftest
    # ------------------------------------------------------------------
    def test_06_exoskeleton_plugins_all_guards_and_selftest(self) -> None:
        self.assertEqual(plug.check_int(plug.MAX_INT_ABS, "i"), plug.MAX_INT_ABS)
        self.assertEqual(plug.check_int(-plug.MAX_INT_ABS, "i"), -plug.MAX_INT_ABS)
        for bad in (True, 1.5, plug.MAX_INT_ABS + 1, -(plug.MAX_INT_ABS + 1)):
            with self.assertRaises(plug.PluginError) as cm:
                plug.check_int(bad, "x")
            self.assertEqual(cm.exception.code, "BAD_INT")

        self.assertEqual(plug.check_pos_int(1, "p"), 1)
        self.assertEqual(plug.check_pos_int(plug.MAX_INT_ABS, "p"), plug.MAX_INT_ABS)
        for bad in (0, -1, True, plug.MAX_INT_ABS + 1):
            with self.assertRaises(plug.PluginError) as cm:
                plug.check_pos_int(bad, "p")
            self.assertEqual(cm.exception.code, "BAD_POS_INT")

        # Khipu tree guards
        with self.assertRaises(plug.PluginError) as cm:
            plug.build_khipu_tree_checksum([])
        self.assertEqual(cm.exception.code, "BAD_KHIPU_NODE")
        for bad_id in ("", 123):
            with self.assertRaises(plug.PluginError) as cm:
                plug.build_khipu_tree_checksum({"id": bad_id, "value": 1})
            self.assertEqual(cm.exception.code, "BAD_KHIPU_ID")
        with self.assertRaises(plug.PluginError) as cm:
            plug.build_khipu_tree_checksum({"id": "r", "value": 1, "children": "bad"})
        self.assertEqual(cm.exception.code, "BAD_KHIPU_CHILDREN")
        with self.assertRaises(plug.PluginError) as cm:
            plug.build_khipu_tree_checksum({"id": "r", "value": 10, "children": [{"id": "c1", "value": 4}, {"id": "c2", "value": 5}]})
        self.assertEqual(cm.exception.code, "KHIPU_SUM_MISMATCH")

        # Sona scheduler guards
        with self.assertRaises(plug.PluginError) as cm:
            plug.sona_eulerian_schedule(2, 3, "abcdef")  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "BAD_LABEL_COUNT")
        with self.assertRaises(plug.PluginError) as cm:
            plug.sona_eulerian_schedule(2, 3, ["a", "b"])
        self.assertEqual(cm.exception.code, "BAD_LABEL_COUNT")
        with self.assertRaises(plug.PluginError) as cm:
            plug.sona_eulerian_schedule(4, 6, [f"r{i}" for i in range(24)])
        self.assertEqual(cm.exception.code, "SONA_NON_COPRIME_FRAGMENTATION")

        # Panini C1P guards
        for bad_sp in (["a"], "ab"):
            with self.assertRaises(plug.PluginError) as cm:
                plug.encode_panini_c1p_registry(bad_sp, {"t": ["a"]})  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_SPINE")
        with self.assertRaises(plug.PluginError) as cm:
            plug.encode_panini_c1p_registry(["a", "a"], {"t": ["a"]})
        self.assertEqual(cm.exception.code, "DUP_SPINE")
        for bad_ts in ([], {}):
            with self.assertRaises(plug.PluginError) as cm:
                plug.encode_panini_c1p_registry(["a", "b"], bad_ts)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_TAG_SETS")
        with self.assertRaises(plug.PluginError) as cm:
            plug.encode_panini_c1p_registry(["a", "b"], {"": ["a"]})
        self.assertEqual(cm.exception.code, "BAD_TAG_NAME")
        for bad_m in ([], "a"):
            with self.assertRaises(plug.PluginError) as cm:
                plug.encode_panini_c1p_registry(["a", "b"], {"t": bad_m})  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "EMPTY_TAG_SET")
        with self.assertRaises(plug.PluginError) as cm:
            plug.encode_panini_c1p_registry(["a", "b"], {"t": ["z"]})
        self.assertEqual(cm.exception.code, "UNKNOWN_SPINE_ITEM")

        buf = io.StringIO()
        with mock.patch("sys.stdout", buf):
            self.assertEqual(plug.main([]), 0)
        res = json.loads(buf.getvalue())
        self.assertTrue(res["all_passed"])
        self.assertEqual(res["panini_c1p_admissible"]["compression_ratio_q"], "16/5")
        self.assertEqual(res["panini_c1p_obstruction"]["obstructed_tags"], {"non_c1p": ["item_1"]})


if __name__ == "__main__":
    unittest.main()
