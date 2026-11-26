#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial security/theater suite for Track S150."""

from __future__ import annotations

import ast
import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
CWD_DIR = Path.cwd()
if (CWD_DIR / "socratic_operator_seminar.py").is_file():
    sys.path.insert(0, str(CWD_DIR))
else:
    sys.path.insert(0, str(EXPEDITION_ROOT / "tools"))

import socratic_operator_seminar as mod


def _sample_interpositions() -> list:
    return [
        {
            "id": "tradition:T4_east_asian_fangcheng_crt_dougong",
            "org": "historical_corpus",
            "kind": "historical_tradition",
            "score_q": "94/575",
            "shared_operators": ["fangcheng_noncoprime_crt"],
            "gate_status": "EXACT_OPERATOR_VERIFIED",
        }
    ]


def _make_valid_turn(
    turn_id: str = "R1-SEAT-1",
    round_num: int = 1,
    seat_id: str = "SEAT-1",
    mode: str = "compose",
    target: str = "SEAT-2",
    code: str = "from fractions import Fraction\ndef check_case(case):\n    return Fraction(case['a'], 1) == Fraction(case['b'], 1)\n",
    cases: list | None = None,
    interpositions: list | None = None,
) -> dict:
    turn = {
        "turn_id": turn_id,
        "round_num": round_num,
        "seat_id": seat_id,
        "corpus_anchor": {
            "operator_id": "OP-ANCHOR-1",
            "source_receipt_id": "S144",
            "statement": "Exact rational identity anchor",
        },
        "composition_or_challenge": {
            "mode": mode,
            "target_seat_or_turn": target,
            "algebraic_link": "Explicit algebraic composition",
        },
        "executable_conjecture": {
            "conjecture_id": f"CONJ-{turn_id}",
            "kind": "python_exact_q",
            "claim_summary": "Checks exact rational equality a == b",
            "code": code,
            "test_cases": [{"a": 3, "b": 3}] if cases is None else cases,
        },
        "target_frontier": "Foundation-0/continuum",
    }
    if seat_id == "SEAT-0" or interpositions is not None:
        turn["epistemic_web_interpositions"] = _sample_interpositions() if interpositions is None else interpositions
    return turn


class TestS150SocraticOperatorSeminar(unittest.TestCase):
    def test_01_ast_zero_floats_zero_asserts(self) -> None:
        src = Path(mod.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail("Bare assert found in socratic_operator_seminar.py")
            if isinstance(node, ast.Constant) and type(node.value) is float:
                self.fail(f"Float literal found in socratic_operator_seminar.py: {node.value!r}")

    def test_02_json_tree_privacy_and_pollution_guards(self) -> None:
        self.assertEqual(mod.check_nonempty_str("ok", "x"), "ok")
        for bad in (123, "", "   "):
            with self.assertRaises(mod.S150Error) as cm:
                mod.check_nonempty_str(bad, "x")
            self.assertEqual(cm.exception.code, "THEATER_EMPTY_SPEC")

        mod.validate_json_tree_no_floats({"a": [1, "s", False, None]}, max_depth=2)
        mod.validate_json_tree_no_floats(0, max_depth=0)
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_json_tree_no_floats([1], max_depth=0)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_json_tree_no_floats({"x": 1.25})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

        mod.assert_clean_public_text("clean public text about Foundation-0/continuum")
        with self.assertRaises(mod.S150Error) as cm:
            mod.assert_clean_public_text(123)  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "BAD_TEXT")
        for bad_priv in ("[REDACTED_SECRET:private_org_ref]", "aletheia-corpus", "/" + "home/user/x"):
            with self.assertRaises(mod.S150Error) as cm:
                mod.assert_clean_public_text(bad_priv)
            self.assertEqual(cm.exception.code, "PRIVACY_VIOLATION")

        polluted = "prompt mentioning " + mod.FORBIDDEN_MODEL_TOKENS[0]
        mod.assert_clean_public_text(polluted, check_model_pollution=False)
        with self.assertRaises(mod.S150Error) as cm:
            mod.assert_clean_public_text(polluted, check_model_pollution=True)
        self.assertEqual(cm.exception.code, "MODEL_POLLUTION")

        mod.assert_variation_c_label_stripped({"seats": [{"title": "Schur Complement"}]})
        with self.assertRaises(mod.S150Error) as cm:
            mod.assert_variation_c_label_stripped({"seats": [{"title": "Al-Biruni lift"}]})
        self.assertEqual(cm.exception.code, "VARIATION_C_LABEL_LEAK")

    def test_03_sandbox_ast_audit_and_anti_theater_gate(self) -> None:
        good_code = (
            "import fractions\n"
            "from fractions import Fraction\n"
            "from math import gcd, isqrt\n"
            "from itertools import product\n"
            "def check_case(case):\n"
            "    return gcd(case['a'], case['b']) >= 1 and isqrt(4) == 2 and len(list(product([1]))) == 1\n"
        )
        mod.audit_conjecture_ast(good_code)

        attack_cases = (
            ("def check_case(case):\n    return 1 +", "SANDBOX_SYNTAX_ERROR"),
            ("def check_case(case):\n    return case['a'] < 3.14\n", "SANDBOX_FLOAT_FORBIDDEN"),
            ("def check_case(case):\n    assert case['a'] == 1\n    return True\n", "SANDBOX_BARE_ASSERT"),
            ("async def f(): pass\ndef check_case(case):\n    return case['a'] == 1\n", "SANDBOX_FORBIDDEN_SYNTAX"),
            ("import os\ndef check_case(case):\n    return case['a'] == 1\n", "SANDBOX_FORBIDDEN_IMPORT"),
            ("from os import system\ndef check_case(case):\n    return case['a'] == 1\n", "SANDBOX_FORBIDDEN_IMPORT"),
            ("from . import fractions\ndef check_case(case):\n    return case['a'] == 1\n", "SANDBOX_FORBIDDEN_IMPORT"),
            ("from math import log\ndef check_case(case):\n    return case['a'] == 1\n", "SANDBOX_FORBIDDEN_IMPORT"),
            ("def check_case(case):\n    return case.__class__ == dict\n", "SANDBOX_FORBIDDEN_ATTR"),
            ("def check_case(case):\n    return eval('1') == case['a']\n", "SANDBOX_FORBIDDEN_NAME"),
            ("def other_fn(case):\n    return case['a'] == 1\n", "THEATER_MISSING_ENTRYPOINT"),
            ("def check_case(a, b):\n    return a == b\n", "THEATER_BAD_SIGNATURE"),
            ("def check_case(case):\n    return 1 == 1\n", "THEATER_TRIVIAL_ORACLE"),
            ("def check_case(case):\n    return bool(case)\n", "THEATER_TRIVIAL_ORACLE"),
        )
        for bad_code, exp_code in attack_cases:
            with self.assertRaises(mod.S150Error) as cm:
                mod.audit_conjecture_ast(bad_code)
            self.assertEqual(cm.exception.code, exp_code)

        # Valid turns including SEAT-0 + round boundary MAX_ROUND_NUM
        meta1 = mod.validate_seminar_turn(_make_valid_turn(round_num=1))
        self.assertEqual(meta1["turn_id"], "R1-SEAT-1")
        meta0 = mod.validate_seminar_turn(_make_valid_turn(turn_id="R1-S0", round_num=1, seat_id="SEAT-0", target="SEAT-1"))
        self.assertEqual(meta0["interpositions_count"], 1)
        mod.validate_seminar_turn(_make_valid_turn(round_num=mod.MAX_ROUND_NUM, target="SEAT-1"))

        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_seminar_turn("not_dict")
        self.assertEqual(cm.exception.code, "THEATER_BAD_TURN")

        for bad_r in (True, 0, mod.MAX_ROUND_NUM + 1):
            t = _make_valid_turn()
            t["round_num"] = bad_r
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_seminar_turn(t)
            self.assertEqual(cm.exception.code, "THEATER_BAD_ROUND")

        for field in ("corpus_anchor", "composition_or_challenge", "executable_conjecture"):
            t = _make_valid_turn()
            t[field] = "prose_only"
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_seminar_turn(t)
            self.assertEqual(cm.exception.code, "THEATER_MISSING_FIELD")

        t_mode = _make_valid_turn()
        t_mode["composition_or_challenge"]["mode"] = "monologue"
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_seminar_turn(t_mode)
        self.assertEqual(cm.exception.code, "THEATER_BAD_MODE")

        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_seminar_turn(_make_valid_turn(round_num=1, seat_id="SEAT-1", target="SEAT-1"))
        self.assertEqual(cm.exception.code, "THEATER_SELF_ECHO")

        t_kind = _make_valid_turn()
        t_kind["executable_conjecture"]["kind"] = "prose_essay"
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_seminar_turn(t_kind)
        self.assertEqual(cm.exception.code, "THEATER_BAD_KIND")

        mod.validate_seminar_turn(_make_valid_turn(cases=[{"a": 1, "b": 1}] * mod.MAX_TEST_CASES))
        for bad_cases in ("bad", [], [{"a": 1, "b": 1}] * (mod.MAX_TEST_CASES + 1), ["not_dict"], [{}]):
            t = _make_valid_turn(cases=bad_cases)  # type: ignore[arg-type]
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_seminar_turn(t)
            self.assertEqual(cm.exception.code, "THEATER_EMPTY_SPEC")

        t_front = _make_valid_turn()
        t_front["target_frontier"] = "unknown/repo"
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_seminar_turn(t_front)
        self.assertEqual(cm.exception.code, "INVALID_FRONTIER")

        # SEAT-0 epistemic_web_interpositions guards (all BoolOp arms)
        for bad_interps in (
            "not_list",
            [],
            ["not_dict"],
            [{"id": "x", "org": "Foundation-0", "gate_status": "EXACT_OPERATOR_VERIFIED", "shared_operators": "not_list"}],
            [{"id": "x", "org": "Foundation-0", "gate_status": "EXACT_OPERATOR_VERIFIED", "shared_operators": []}],
        ):
            t0 = _make_valid_turn(seat_id="SEAT-0", target="SEAT-1", interpositions=bad_interps)  # type: ignore[arg-type]
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_seminar_turn(t0)
            self.assertEqual(cm.exception.code, "THEATER_MISSING_INTERPOSITIONS")

    def test_04_isolated_referee_and_session_dag_guards(self) -> None:
        good_conj = _make_valid_turn()["executable_conjecture"]
        v_pass = mod.run_isolated_referee(good_conj, timeout_sec=1)
        self.assertEqual(v_pass["status"], "PASS_WITNESS")
        self.assertEqual(mod.run_isolated_referee(good_conj, timeout_sec=30)["status"], "PASS_WITNESS")

        fail_conj = copy.deepcopy(good_conj)
        fail_conj["test_cases"] = [{"a": 3, "b": 3}, {"a": 3, "b": 4}]
        v_fail = mod.run_isolated_referee(fail_conj)
        self.assertEqual(v_fail["status"], "MINIMAL_COUNTEREXAMPLE")
        self.assertEqual(v_fail["failing_case_index"], 1)

        div0_conj = copy.deepcopy(good_conj)
        div0_conj["code"] = "def check_case(case):\n    return (1 // case['a']) == 1\n"
        div0_conj["test_cases"] = [{"a": 0}]
        self.assertIn("ZeroDivisionError", mod.run_isolated_referee(div0_conj)["failure_reason"])

        nonbool_conj = copy.deepcopy(good_conj)
        nonbool_conj["code"] = "def check_case(case):\n    return 1 if case['a'] == 1 else 0\n"
        nonbool_conj["test_cases"] = [{"a": 1}]
        self.assertEqual(mod.run_isolated_referee(nonbool_conj)["failure_reason"], "NON_BOOL_RETURN:int")

        with self.assertRaises(mod.S150Error) as cm:
            mod.run_isolated_referee("bad")  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "THEATER_MISSING_FIELD")
        for bad_to in (True, 0, 31):
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_isolated_referee(good_conj, timeout_sec=bad_to)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_TIMEOUT")
        for bad_cases in ("bad", [], [{"a": 1, "b": 1}] * (mod.MAX_TEST_CASES + 1)):
            c = copy.deepcopy(good_conj)
            c["test_cases"] = bad_cases
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_isolated_referee(c)
            self.assertEqual(cm.exception.code, "THEATER_EMPTY_SPEC")

        with mock.patch.object(mod.subprocess, "run", side_effect=mod.subprocess.TimeoutExpired(cmd="py", timeout=1)):
            self.assertEqual(mod.run_isolated_referee(good_conj, timeout_sec=1)["status"], "REFEREE_TIMEOUT")
        with mock.patch.object(mod.subprocess, "run", return_value=mock.Mock(returncode=1, stdout="")):
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_isolated_referee(good_conj)
            self.assertEqual(cm.exception.code, "REFEREE_EXEC_ERROR")
        with mock.patch.object(mod.subprocess, "run", return_value=mock.Mock(returncode=0, stdout="not_json")):
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_isolated_referee(good_conj)
            self.assertEqual(cm.exception.code, "REFEREE_BAD_OUTPUT")

        # Session evaluator guards (fast mocked referee for pure DAG branch & BoolOp coverage)
        t1 = _make_valid_turn(turn_id="R1-A", round_num=1, seat_id="SEAT-1", target="SEAT-2")
        with self.assertRaises(mod.S150Error) as cm:
            mod.evaluate_seminar_session("S1", "bogus", "aletheia", "T1", [t1])
        self.assertEqual(cm.exception.code, "BAD_VARIATION")
        with self.assertRaises(mod.S150Error) as cm:
            mod.evaluate_seminar_session("S1", "scholars", "bogus_chair", "T1", [t1])
        self.assertEqual(cm.exception.code, "BAD_CHAIR")
        for bad_turns in ("not_seq", []):
            with self.assertRaises(mod.S150Error) as cm:
                mod.evaluate_seminar_session("S1", "scholars", "aletheia", "T1", bad_turns)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_SESSION")

        pass_verdict = {"conjecture_id": "C", "status": "PASS_WITNESS", "passed_cases": 1, "total_cases": 1, "failing_case_index": None, "minimal_counterexample": None, "failure_reason": None, "verdict_sha256": "a" * 64}
        cex_verdict = {"conjecture_id": "C", "status": "MINIMAL_COUNTEREXAMPLE", "passed_cases": 0, "total_cases": 1, "failing_case_index": 0, "minimal_counterexample": {"a": 1}, "failure_reason": "PREDICATE_RETURNED_FALSE", "verdict_sha256": "b" * 64}

        with mock.patch.object(mod, "run_isolated_referee", return_value=pass_verdict):
            with self.assertRaises(mod.S150Error) as cm:
                mod.evaluate_seminar_session("S1", "scholars", "aletheia", "T1", [t1, copy.deepcopy(t1)])
            self.assertEqual(cm.exception.code, "DUPLICATE_TURN_ID")

            t1_same = _make_valid_turn(turn_id="R1-B", round_num=1, seat_id="SEAT-2", target="R1-A")
            with self.assertRaises(mod.S150Error) as cm:
                mod.evaluate_seminar_session("S1", "scholars", "aletheia", "T1", [t1, t1_same])
            self.assertEqual(cm.exception.code, "DAG_NON_CAUSAL")

            # Depth 1 -> G2=False, G5=False
            s_flat = mod.evaluate_seminar_session("S-FLAT", "scholars", "none", "T1", [t1])
            self.assertFalse(s_flat["s150_g2_dynamic_compounding_passed"])
            self.assertFalse(s_flat["s150_g5_bidirectional_pollination_passed"])

            # Depth 2 with ONLY 1 historical->modern link (hits G2 2nd arm & G5 2nd arm!)
            t2_s0 = _make_valid_turn(turn_id="R2-S0", round_num=2, seat_id="SEAT-0", target="R1-A")
            s_h2m = mod.evaluate_seminar_session("S-H2M", "scholars", "aletheia", "T1", [t1, t2_s0])
            self.assertEqual(len(s_h2m["historical_to_modern_edges"]), 1)
            self.assertEqual(len(s_h2m["modern_to_historical_edges"]), 0)
            self.assertFalse(s_h2m["s150_g2_dynamic_compounding_passed"])
            self.assertFalse(s_h2m["s150_g5_bidirectional_pollination_passed"])

            # Same-seat repair with PASS parent -> not a cross-seat composition, not counterexample repair
            t2_same_seat = _make_valid_turn(turn_id="R2-A", round_num=2, seat_id="SEAT-1", target="R1-A")
            s_same = mod.evaluate_seminar_session("S-SAME", "scholars", "none", "T1", [t1, t2_same_seat])
            self.assertEqual(len(s_same["cross_seat_compositions"]), 0)
            self.assertEqual(len(s_same["counterexample_repairs"]), 0)

        # Parent CEX -> child also CEX (hits 2nd BoolOp arm of repair & cross_seat_compositions!)
        with mock.patch.object(mod, "run_isolated_referee", return_value=cex_verdict):
            t2_cex = _make_valid_turn(turn_id="R2-B", round_num=2, seat_id="SEAT-2", target="R1-A")
            s_cex = mod.evaluate_seminar_session("S-CEX", "scholars", "none", "T1", [t1, t2_cex])
            self.assertEqual(len(s_cex["counterexample_repairs"]), 0)
            self.assertEqual(len(s_cex["cross_seat_compositions"]), 0)

    def test_05_live_interpose_registry_and_variation_packs(self) -> None:
        # Live rag_graph & live web_indexer --interpose backends
        res_rag = mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur complement Cayley SU(2) non-coprime CRT", top_k=1, backend="rag_graph")
        self.assertEqual(res_rag["backend"], "rag_graph")
        self.assertEqual(len(res_rag["hits"]), 1)
        res_rag12 = mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur complement Cayley SU(2)", top_k=12, backend="auto")
        self.assertGreaterEqual(len(res_rag12["hits"]), 1)

        # Mocked web_indexer stdout to test web_indexer parsing & empty shared_operators skip cleanly and fast
        fake_web = json.dumps({
            "schema_version": "aletheia.hyperspheric_epistemic_web_index.v1",
            "index_sha256": "c" * 64,
            "extracted_operators": ["aletheia_calculus"],
            "cross_org_repo_hits": [
                {"id": "repo:Foundation-0/skip", "org": "Foundation-0", "kind": "public_repo", "score_q": "1/10", "shared_operators": []},
                {"id": "repo:Foundation-0/continuum", "org": "Foundation-0", "kind": "public_repo", "score_q": "7/20", "shared_operators": ["aletheia_calculus"]},
            ],
            "historical_corpus_hits": [],
        })
        with mock.patch.object(mod.subprocess, "run", return_value=mock.Mock(returncode=0, stdout=fake_web)):
            res_web = mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur Cayley", top_k=2, backend="web_indexer")
            self.assertEqual(res_web["backend"], "web_indexer")
            self.assertEqual(len(res_web["hits"]), 1)

        # Fake rag_graph output with empty shared_operators hit skipped
        fake_rag = json.dumps({
            "schema_version": "aletheia.epistemic_rag_graph.v1",
            "graph_sha256": "d" * 64,
            "extracted_operators": ["aletheia_calculus"],
            "verified_hits": [{"id": "n1", "org": "Foundation-0", "node_type": "repo", "rrf_score_q": "1/2", "shared_operators": [], "gate_status": "EXACT_OPERATOR_VERIFIED"}],
            "candidates_needing_proof": [],
        })
        with mock.patch.object(mod.subprocess, "run", return_value=mock.Mock(returncode=0, stdout=fake_rag)):
            res_empty = mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur", top_k=2, backend="rag_graph")
            self.assertEqual(res_empty["hits"], [])

        # R5 refusals on run_live_interpose
        for bad_k in (True, 0, 13):
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur", top_k=bad_k)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_QUERY")
        with self.assertRaises(mod.S150Error) as cm:
            mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur", backend="bogus")
        self.assertEqual(cm.exception.code, "BAD_BACKEND")
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            for b in ("rag_graph", "web_indexer", "auto"):
                with self.assertRaises(mod.S150Error) as cm:
                    mod.run_live_interpose(tmp_root, "Probe", "Schur", backend=b)
                self.assertEqual(cm.exception.code, "INTERPOSE_UNAVAILABLE")
            # Half-present files (script present, DB/index missing) kill rag_ready & web_ready BoolOps!
            (tmp_root / "tools").mkdir()
            (tmp_root / "tools" / "epistemic_rag_graph.py").write_text("# stub\n", encoding="utf-8")
            (tmp_root / "tools" / "epistemic_web_indexer.py").write_text("# stub\n", encoding="utf-8")
            for b in ("rag_graph", "web_indexer"):
                with self.assertRaises(mod.S150Error) as cm:
                    mod.run_live_interpose(tmp_root, "Probe", "Schur", backend=b)
                self.assertEqual(cm.exception.code, "INTERPOSE_UNAVAILABLE")
        # Direct _first_present_str BoolOp coverage (non-str vs empty str)
        self.assertEqual(mod._first_present_str({"a": 123, "b": "", "c": "ok"}, ("a", "b", "c"), "def"), "ok")
        self.assertEqual(mod._first_present_str({"a": ""}, ("a",), "def"), "def")
        with mock.patch.object(mod.subprocess, "run", return_value=mock.Mock(returncode=1, stdout="")):
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur", backend="rag_graph")
            self.assertEqual(cm.exception.code, "INTERPOSE_EXEC_ERROR")
        with mock.patch.object(mod.subprocess, "run", return_value=mock.Mock(returncode=0, stdout="{bad")):
            with self.assertRaises(mod.S150Error) as cm:
                mod.run_live_interpose(EXPEDITION_ROOT, "Probe", "Schur", backend="rag_graph")
            self.assertEqual(cm.exception.code, "INTERPOSE_BAD_OUTPUT")

        # Live receipt registry + corrupt JSON fallback + all variation/chair packs
        reg = mod.collect_live_receipt_registry(EXPEDITION_ROOT)
        self.assertEqual(reg["S144"]["status"], "VERIFIED_LIVE")
        self.assertEqual(reg["S142"]["status"], "VERIFIED_LIVE")
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            p = tmp_root / mod.LIVE_RECEIPT_SOURCES[0][1]
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("{corrupt", encoding="utf-8")
            reg_tmp = mod.collect_live_receipt_registry(tmp_root)
            self.assertEqual(reg_tmp["S89"]["status"], "VERIFIED_LIVE")
            self.assertEqual(reg_tmp["S144"]["status"], "PENDING_AUTO_INGEST")

        for var, ch, expected_seats in (
            ("scholars", "aletheia", 7),
            ("scholars", "none", 6),
            ("civilizations", "aletheia", 7),
            ("operators", "aletheia", 7),
            ("operators", "none", 6),
            ("single", "none", 1),
        ):
            pack = mod.build_variation_pack(var, reg, chair=ch)
            self.assertEqual(pack["seat_count"], expected_seats)
        with self.assertRaises(mod.S150Error) as cm:
            mod.build_variation_pack("invalid", reg)
        self.assertEqual(cm.exception.code, "BAD_VARIATION")
        with self.assertRaises(mod.S150Error) as cm:
            mod.build_variation_pack("scholars", reg, chair="invalid")
        self.assertEqual(cm.exception.code, "BAD_CHAIR")

        bundle = mod.build_pilot1_prompt_bundle(mod.build_variation_pack("scholars", reg, chair="aletheia"))
        self.assertEqual(bundle["prompt_count"], 21)
        for bad_pack in ("bad", {"seats": "not_list"}):
            with self.assertRaises(mod.S150Error) as cm:
                mod.build_pilot1_prompt_bundle(bad_pack)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_PACK")

    def test_06_dry_run_certificate_tamper_refusal_and_cli(self) -> None:
        cert = mod.build_self_test_certificate(EXPEDITION_ROOT)
        mod.validate_certificate_payload(cert)
        self.assertTrue(cert["all_passed"])
        self.assertEqual(cert["dry_run_session"]["max_dag_depth"], 3)
        self.assertEqual(cert["dry_run_session"]["pass_witness_count"], 4)
        self.assertEqual(cert["dry_run_session"]["minimal_counterexample_count"], 1)
        self.assertTrue(cert["dry_run_session"]["s150_g2_dynamic_compounding_passed"])
        self.assertTrue(cert["dry_run_session"]["s150_g5_bidirectional_pollination_passed"])
        self.assertEqual(len(cert["anti_theater_rejections"]), 5)
        self.assertTrue(all(x["rejected_as_expected"] for x in cert["anti_theater_rejections"]))

        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_certificate_payload([])
        self.assertEqual(cm.exception.code, "BAD_CERT_TYPE")

        bad_keys = copy.deepcopy(cert)
        bad_keys["extra"] = 1
        with self.assertRaises(mod.S150Error) as cm:
            mod.validate_certificate_payload(bad_keys)
        self.assertEqual(cm.exception.code, "BAD_CERT_KEYS")

        for field, val, code in (
            ("schema", "wrong", "BAD_SCHEMA"),
            ("prereg_w19_amendment1_sha256", "0" * 64, "BAD_PREREG"),
            ("prereg_w19_amendment2_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("all_passed", False, "GATES_NOT_ALL_PASSED"),
        ):
            t = copy.deepcopy(cert)
            t[field] = val
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, code)

        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["payload_sha256"] = bad_sha
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "PAYLOAD_SHA_MISMATCH")

        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["certificate_sha256"] = bad_sha
            with self.assertRaises(mod.S150Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "CERT_SHA_MISMATCH")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cert_path = tmp_path / "cert.json"
            dossiers_dir = tmp_path / "dossiers"

            with mock.patch.object(mod, "build_self_test_certificate", return_value=cert):
                buf_st = io.StringIO()
                with mock.patch("sys.stdout", buf_st):
                    self.assertEqual(mod.main(["--self-test"]), 0)
                self.assertEqual(json.loads(buf_st.getvalue())["certificate_sha256"], cert["certificate_sha256"])

                buf_w = io.StringIO()
                with mock.patch("sys.stdout", buf_w):
                    self.assertEqual(mod.main(["--write-cert", str(cert_path)]), 0)
                self.assertEqual(json.loads(buf_w.getvalue())["status"], "WRITTEN")

                buf_c = io.StringIO()
                with mock.patch("sys.stdout", buf_c):
                    self.assertEqual(mod.main(["--check-cert", str(cert_path)]), 0)
                self.assertEqual(json.loads(buf_c.getvalue())["status"], "PASS")

                forged = copy.deepcopy(cert)
                forged["dry_run_session"]["session_id"] = "FORGED"
                p = {k: v for k, v in forged.items() if k not in ("payload_sha256", "certificate_sha256")}
                forged["payload_sha256"] = hashlib.sha256(mod.canonical_json_bytes(p)).hexdigest()
                b = {k: v for k, v in forged.items() if k != "certificate_sha256"}
                forged["certificate_sha256"] = hashlib.sha256(mod.canonical_json_bytes(b)).hexdigest()
                forged_path = tmp_path / "forged.json"
                forged_path.write_text(json.dumps(forged), encoding="utf-8")
                with self.assertRaises(mod.S150Error) as cm:
                    mod.check_certificate_file(forged_path, EXPEDITION_ROOT)
                self.assertEqual(cm.exception.code, "LIVE_RECOMPUTE_MISMATCH")

            buf_v = io.StringIO()
            with mock.patch("sys.stdout", buf_v):
                self.assertEqual(mod.main(["--root", str(EXPEDITION_ROOT), "--variation", "operators", "--chair", "none"]), 0)
            self.assertEqual(json.loads(buf_v.getvalue())["seat_count"], 6)

            buf_e = io.StringIO()
            with mock.patch("sys.stdout", buf_e):
                self.assertEqual(mod.main(["--root", str(EXPEDITION_ROOT), "--emit-dossiers", str(dossiers_dir)]), 0)
            emitted = json.loads(buf_e.getvalue())
            self.assertEqual(emitted["status"], "EMITTED")
            self.assertEqual(len(emitted["files"]), 8)

            err_buf = io.StringIO()
            with mock.patch("sys.stderr", err_buf):
                self.assertEqual(mod.main(["--check-cert", str(tmp_path / "nope.json")]), 2)
            self.assertIn("READ_OR_JSON_ERR", err_buf.getvalue())

        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.object(mod, "build_variation_pack", return_value=None):
                with self.assertRaises(mod.S150Error) as cm:
                    mod.emit_all_dossiers(EXPEDITION_ROOT, Path(tmp) / "d")
                self.assertEqual(cm.exception.code, "BAD_PACK")


if __name__ == "__main__":
    unittest.main()
