#!/usr/bin/env python3
"""Unit, boundary, and R5 mutation test suite for run_symbiotic_ratchet_mde.py."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_symbiotic_ratchet_mde as mod


class TestZoneCanonAndManifest(unittest.TestCase):
    def test_zone_canon_golden_and_rejects(self) -> None:
        # Unicode sort, raw UTF-8, escape rules, exact boundary 2^53-1.
        raw = mod.encode_zone_canon_bytes({"b": 'x"\\', "a": "\b\f\n\r\t\x01", "z": mod.ZONE_CANON_LIMIT, "n": None, "t": True, "f": False, "l": [1, -1]})
        self.assertIn(b'\\b\\f\\n\\r\\t\\u0001', raw)
        self.assertEqual(mod.parse_zone_canon_text('{"k": 9007199254740991}')["k"], mod.ZONE_CANON_LIMIT)

        for bad_text, code in (
            ("", "ERR_ZC_EMPTY"),
            ('{"x": -0}', "ERR_ZC_NEG_ZERO"),
            ('{"x": 9007199254740992}', "ERR_ZC_INT_RANGE"),
            ('{"x": ' + "9" * 45 + "}", "ERR_ZC_INT_LEN"),
            ('{"x": 1.5}', "ERR_ZC_FLOAT"),
            ('{"x": NaN}', "ERR_ZC_CONST"),
            ('{"a": 1, "a": 2}', "ERR_ZC_DUP_KEY"),
            ("{bad json", "ERR_ZC_SYNTAX"),
        ):
            with self.assertRaisesRegex(mod.SymbioticStackError, code):
                mod.parse_zone_canon_text(bad_text)

        for bad_obj, code in (
            (1.5, "ERR_ZC_FLOAT"),
            (mod.ZONE_CANON_LIMIT + 1, "ERR_ZC_INT_RANGE"),
            ("\ud800", "ERR_ZC_SURROGATE"),
            ("\udfff", "ERR_ZC_SURROGATE"),
            ({1: "a"}, "ERR_ZC_KEY_STR"),
            (object(), "ERR_ZC_TYPE"),
        ):
            with self.assertRaisesRegex(mod.SymbioticStackError, code):
                mod.encode_zone_canon_bytes(bad_obj)

        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_ZC_MAPPING"):
            mod.compute_zone_canon_id(["not-a-dict"])  # type: ignore[arg-type]

    def test_manifest_build_and_verify_guards(self) -> None:
        man = mod.build_unified_manifest()
        mid = mod.verify_unified_manifest(man)
        self.assertTrue(mid.startswith("sha256:"))

        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_MAN_ID"):
            mod.build_unified_manifest(campaign_id="")
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_MAN_CAP"):
            mod.build_unified_manifest(compute_cap_s=0)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_MAN_LOOKS"):
            mod.build_unified_manifest(max_heldout_looks=0)

        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_MAN_OBJ"):
            mod.verify_unified_manifest("bad")  # type: ignore[arg-type]

        for field, bad_val, code in (
            ("schema", "wrong", "ERR_MAN_SCHEMA"),
            ("canon_rule", "other", "ERR_MAN_CANON"),
            ("plane1_authoritative", False, "ERR_MAN_PLANE1"),
            ("plane2_oracle_compilation_forbidden", False, "ERR_MAN_NO_WEIGHT_ORACLE"),
            ("manifest_id", "bad-id", "ERR_MAN_DIGEST_FMT"),
            ("manifest_id", "sha256:" + "0" * 64, "ERR_MAN_DRIFT"),
        ):
            m2 = dict(man)
            m2[field] = bad_val
            with self.assertRaisesRegex(mod.SymbioticStackError, code):
                mod.verify_unified_manifest(m2)


class TestHeldOutAndCS08Guards(unittest.TestCase):
    def test_heldout_guard_and_exact_helpers(self) -> None:
        mid = "sha256:" + "a" * 64
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_MAN_ID"):
            mod.HeldOutBudgetGuard(manifest_id="bad")
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_MAX_LOOKS"):
            mod.HeldOutBudgetGuard(manifest_id=mid, max_looks=0)

        g = mod.HeldOutBudgetGuard(manifest_id=mid, max_looks=1)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_SPLIT"):
            g.record_access(split="train", final_eval=False, checkpoint_id="c", payload={})
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_FLAG"):
            g.record_access(split="dev", final_eval=1, checkpoint_id="c", payload={})  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_CKPT"):
            g.record_access(split="dev", final_eval=False, checkpoint_id="", payload={})
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_FINAL_REQUIRED"):
            g.record_access(split="heldout", final_eval=False, checkpoint_id="c", payload={})
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_LEAK"):
            g.check_safe_log_payload([{"split": "heldout", "instruction": "secret"}])
        # Nested dict/list under heldout split must also raise ERR_HO_LEAK (AUDIT-034 fix).
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_LEAK"):
            g.check_safe_log_payload({"split": "heldout", "details": {"nested": [{"proof_text": "SECRET_PROOF"}]}})

        g.record_access(split="heldout", final_eval=True, checkpoint_id="c1", payload={"split": "heldout"})
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_HO_BUDGET_EXCEEDED"):
            g.record_access(split="heldout", final_eval=True, checkpoint_id="c2", payload={"split": "heldout"})

        self.assertEqual(mod._req_frac(3, "x"), Fraction(3, 1))
        self.assertEqual(mod._req_frac(Fraction(1, 2), "x"), Fraction(1, 2))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_EXACT_TYPE"):
            mod._req_frac(1.5, "x")
        self.assertEqual(mod._exact_binomial_two_sided_p(0, 0), Fraction(1, 1))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_BINOM_A"):
            mod._exact_binomial_two_sided_p(-1, 2)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_BINOM_B"):
            mod._exact_binomial_two_sided_p(2, -1)

    def test_cs08_and_bench_guards(self) -> None:
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_NOISE_ARGS"):
            mod.stage_b_noise_null(seeds=(1, 2))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_PORTAL_ARGS"):
            mod.stage_c_4d_portal_escape(seeds=(1, 2))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_CS08_MIN_INST"):
            mod.evaluate_cs08_simpson_guard([])
        valid_rows = [mod.SimpsonInstance(i, True, 10, False, True, 10, False) for i in range(10)]
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_CS08_CAP"):
            mod.evaluate_cs08_simpson_guard(valid_rows, compute_cap_s=0)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_CS08_ROW"):
            mod.evaluate_cs08_simpson_guard(["bad"] * 10)  # type: ignore[list-item]
        bad_time = [mod.SimpsonInstance(0, True, 0, False, True, 10, False)] + valid_rows[1:]
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_CS08_TIME"):
            mod.evaluate_cs08_simpson_guard(bad_time)
        bad_time2 = [mod.SimpsonInstance(0, True, 10, False, True, 0, False)] + valid_rows[1:]
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_CS08_TIME"):
            mod.evaluate_cs08_simpson_guard(bad_time2)

        # Boundary test: exactly 10 instances works cleanly (kills len < 10 -> len <= 10).
        res10 = mod.evaluate_cs08_simpson_guard(valid_rows, compute_cap_s=10)
        self.assertFalse(res10["cs08_paradox_detected"])

        # AUDIT-034 Regression 1: Label-swap symmetry (Arm_C <-> Arm_D).
        swapped_rows: list[mod.SimpsonInstance] = []
        for idx in range(100):
            if idx < 41:
                swapped_rows.append(mod.SimpsonInstance(idx, True, 12, False, True, 12, False))
            elif idx < 53:  # Arm_C escapes 85s, Arm_D solves fast 15s
                swapped_rows.append(mod.SimpsonInstance(idx, True, 85, True, True, 15, False))
            elif idx < 56:
                swapped_rows.append(mod.SimpsonInstance(idx, False, 18, False, True, 15, False))
            elif idx < 59:
                swapped_rows.append(mod.SimpsonInstance(idx, True, 15, False, False, 18, False))
            elif idx < 67:  # Arm_C escapes 85s & solves, Arm_D fails
                swapped_rows.append(mod.SimpsonInstance(idx, True, 85, True, False, 18, False))
            else:
                swapped_rows.append(mod.SimpsonInstance(idx, False, 18, False, False, 18, False))
        res_swap = mod.evaluate_cs08_simpson_guard(swapped_rows, compute_cap_s=30)
        self.assertTrue(res_swap["cs08_paradox_detected"])
        self.assertEqual(res_swap["unbounded_ratchet_selects"], "Arm_C")
        self.assertEqual(res_swap["aletheia_fixed_compute_selects"], "Arm_D")

        # AUDIT-034 Regression 2: Paired McNemar escape p-value uses discordant pairs, not marginals.
        concordant_rows = (
            [mod.SimpsonInstance(i, True, 85, True, True, 85, True) for i in range(13)]
            + [mod.SimpsonInstance(13 + i, False, 18, False, True, 85, True) for i in range(20)]
            + [mod.SimpsonInstance(33 + i, True, 12, False, True, 12, False) for i in range(10)]
        )
        res_conc = mod.evaluate_cs08_simpson_guard(concordant_rows, compute_cap_s=30)
        self.assertEqual(res_conc["format_escapes"], {"Arm_C": 13, "Arm_D": 33, "C_only": 0, "D_only": 20})
        self.assertEqual(res_conc["exact_binomial_p_two_sided"]["format_escapes"], "1/524288")


class TestDAGAndSym2PAndCampaign(unittest.TestCase):
    def test_dag_all_refusal_gates(self) -> None:
        mid = "sha256:" + "b" * 64
        s1 = "sha256:" + "1" * 64
        s2 = "sha256:" + "2" * 64
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_MAN_ID"):
            mod.Plane1AuditDAG("bad")

        dag = mod.Plane1AuditDAG(mid)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_REC"):
            dag.ingest("bad")  # type: ignore[arg-type]

        p = dag.append(kind="PROPOSAL", actor="author", target_id="t", target_sha256=s1, parent_ids=[])

        # Forged record_id & bad seq/schema/manifest/kind/actor/target/parents.
        bad_id = dict(p, seq=1, record_id="sha256:" + "0" * 64)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_FORGED_ID"):
            dag.ingest(bad_id)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_SCHEMA"):
            dag.ingest(dict(p, schema="wrong"))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_MAN_MISMATCH"):
            dag.ingest(dict(p, manifest_id="sha256:" + "c" * 64))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_SEQ"):
            dag.ingest(dict(p, seq=99))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_KIND"):
            dag.ingest(dict(p, seq=1, kind="NOPE"))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_ACTOR"):
            dag.ingest(dict(p, seq=1, actor=""))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_TARGET"):
            dag.ingest(dict(p, seq=1, target_id=""))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_TARGET_SHA"):
            dag.ingest(dict(p, seq=1, target_sha256="bad"))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_PARENTS"):
            dag.ingest(dict(p, seq=1, parent_ids=[p["record_id"], p["record_id"]]))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_UNKNOWN_PARENT"):
            dag.ingest(dict(p, seq=1, parent_ids=["sha256:" + "f" * 64]))
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_RID_FMT"):
            dag.ingest(dict(p, seq=1, record_id="bad"))

        # Audit verdict refusal sites.
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_AUDIT_PARENT"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[], audit_id="AUDIT-001", verdict="VERIFIED", r4_parity=True)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_AUDIT_ID"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="BAD", verdict="VERIFIED", r4_parity=True)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_SELF_AUDIT"):
            dag.append(kind="AUDIT_VERDICT", actor="author", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", r4_parity=True)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_SHA_MISMATCH"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s2, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", r4_parity=True)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_VERDICT"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="MAYBE", r4_parity=True)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_R4"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", r4_parity=1)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_VERIFIED_R4"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", r4_parity=False)

        a_fail = dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="FALSIFIED", r4_parity=True)
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_DUP_AUDIT"):
            dag.append(kind="AUDIT_VERDICT", actor="ver", target_id="t", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="FALSIFIED", r4_parity=True)

        # Steelman repair refusal sites.
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_REPAIR_PARENT"):
            dag.append(kind="STEELMAN_REPAIR", actor="author", target_id="t", target_sha256=s2, parent_ids=[])
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_REPAIR_NOT_FAIL"):
            dag.append(kind="STEELMAN_REPAIR", actor="author", target_id="t", target_sha256=s2, parent_ids=[p["record_id"]])
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_REPAIR_SAME_SHA"):
            dag.append(kind="STEELMAN_REPAIR", actor="author", target_id="t", target_sha256=s1, parent_ids=[a_fail["record_id"]])

        rep = dag.append(kind="STEELMAN_REPAIR", actor="author", target_id="t", target_sha256=s2, parent_ids=[a_fail["record_id"]])
        # Dispute & Adjudication refusal sites.
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_DISPUTE_PARENT"):
            dag.append(kind="DISPUTE", actor="g", target_id="t", target_sha256=s2, parent_ids=[], positions=["a", "b"])
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_DISPUTE_POS"):
            dag.append(kind="DISPUTE", actor="g", target_id="t", target_sha256=s2, parent_ids=[rep["record_id"]], positions=["only_one"])
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_NOT_CONTESTED"):
            dag.append(kind="ADJUDICATION", actor="s", target_id="t", target_sha256=s2, parent_ids=[rep["record_id"]], steward_approval_ref="approval:ok")

        disp = dag.append(kind="DISPUTE", actor="g", target_id="t", target_sha256=s2, parent_ids=[rep["record_id"]], positions=["a", "b"])
        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_DAG_APPROVAL"):
            dag.append(kind="ADJUDICATION", actor="s", target_id="t", target_sha256=s2, parent_ids=[rep["record_id"], disp["record_id"]], steward_approval_ref="none")

    def test_sym2p_encoders_and_end_to_end_cli(self) -> None:
        base_pkt = {"v": 2, "id": "p1", "tk": "t1", "prj": "p", "f": "a", "t": "b", "a": "verify", "s": "x:v1", "st": "verified", "rq": "ack", "cf": 99}
        self.assertTrue(mod.encode_sym1_packet(base_pkt).startswith('{"v":2,'))

        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_SYM1_OBJ"):
            mod.encode_sym1_packet("bad")  # type: ignore[arg-type]
        for mod_dict, code in (
            ({"v": 2}, "ERR_SYM1_REQ"),
            ({**base_pkt, "badkey": 1}, "ERR_SYM1_KEY"),
            ({**base_pkt, "st": None}, "ERR_SYM1_NULL"),
            ({**base_pkt, "v": 1}, "ERR_SYM1_VER"),
            ({**base_pkt, "id": "BAD ID"}, "ERR_SYM1_ID"),
            ({**base_pkt, "a": "nope"}, "ERR_SYM1_ACT"),
            ({**base_pkt, "s": "BAD"}, "ERR_SYM1_REF"),
            ({**base_pkt, "st": "nope"}, "ERR_SYM1_ST"),
            ({**base_pkt, "rq": "nope"}, "ERR_SYM1_RQ"),
            ({**base_pkt, "cf": 100}, "ERR_SYM1_SCORE"),
        ):
            with self.assertRaisesRegex(mod.SymbioticStackError, code):
                mod.encode_sym1_packet(mod_dict)

        for kwargs, code in (
            ({"sender_role": "bad"}, "ERR_SYM2_ROLE"),
            ({"recip_role": "bad"}, "ERR_SYM2_ROLE"),
            ({"act": "bad"}, "ERR_SYM2_ACT"),
            ({"state": "bad"}, "ERR_SYM2_STATE"),
            ({"rq": "bad"}, "ERR_SYM2_RQ"),
            ({"cf": 101}, "ERR_SYM2_CF"),
            ({"cv": -1}, "ERR_SYM2_CV"),
            ({"exp": -1}, "ERR_SYM2_EXP"),
            ({"body_sexpr": "a|b"}, "ERR_SYM2_BODY"),
        ):
            full = dict(pid="p1", tk="t1", sender_role="builder", recip_role="verifier", act="assert", state="proposed", cf=90, cv=90, body_sexpr="(10 x)", rq="none", exp=10)
            full.update(kwargs)
            with self.assertRaisesRegex(mod.SymbioticStackError, code):
                mod.encode_sym2_rcp_line(**full)

        self.assertFalse(mod.verify_sym2_rcp_line(123))  # type: ignore[arg-type]
        self.assertFalse(mod.verify_sym2_rcp_line("too|few|fields"))

        with self.assertRaisesRegex(mod.SymbioticStackError, "ERR_ABIOS_MISSING"):
            mod.validate_packets_against_abios(["a"], ["b"], HERE)

        out = mod.run_unified_campaign()
        self.assertTrue(out["must_fail_controls"]["all_passed"])
        self.assertEqual(out["stage_a_exact_latch"]["aletheia_final_total"], "0")
        self.assertEqual(out["stage_b_noise_null"]["aletheia_false_keeps"], 0)
        self.assertEqual(out["stage_c_4d_portal_escape"]["inverted_control_corrupt_commits"], 0)
        self.assertTrue(out["stage_d_cs08_simpson_guard"]["cs08_paradox_detected"])
        self.assertEqual(out["stage_d_cs08_simpson_guard"]["unbounded_ratchet_selects"], "Arm_D")
        self.assertEqual(out["stage_d_cs08_simpson_guard"]["aletheia_fixed_compute_selects"], "Arm_C")
        self.assertEqual(out["plane1_lineage_dag"]["contested_before_adjudication_count"], 1)
        self.assertEqual(out["plane1_lineage_dag"]["contested_targets"], {})
        self.assertTrue(out["sym2p_handoff"]["sym2_all_checksums_valid"])

        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / "run_symbiotic_ratchet_mde.py"), "--json"],
            capture_output=True, text=True, check=True,
        )
        self.assertEqual(json.loads(proc.stdout), out)


if __name__ == "__main__":
    unittest.main()
