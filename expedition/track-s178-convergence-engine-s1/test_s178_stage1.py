#!/usr/bin/env python3
"""Track S178 (EXP-Q72a/b/c) R5 Must-Fail & Parity Verification Suite.

Zero bare asserts, zero floats, pure stdlib, deterministic across
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import epistemic_convergence_engine as eng  # noqa: E402


class TestS178ConvergenceStage1(unittest.TestCase):
    """Fail-closed R5 tests for schema, anti-smuggling, pure-Q math, upsert, and KG-C1."""

    def test_01_zero_bare_asserts_and_zero_floats_ast(self) -> None:
        for fname in ("epistemic_convergence_engine.py", "test_s178_stage1.py"):
            src = (TRACK_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(bare_asserts, [], f"bare asserts found in {fname}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"float literals found in {fname}: {float_consts}")

    def test_02_r5_strict_json_and_rational_refusals(self) -> None:
        with self.assertRaises(ValueError):
            eng.parse_strict_json('{"score": 0.5}')
        with self.assertRaises(ValueError):
            eng.parse_strict_json('{"score": NaN}')
        with self.assertRaises(ValueError):
            eng.parse_strict_json('{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            eng.parse_rational_q("1/0")
        with self.assertRaises(ValueError):
            eng.parse_rational_q("1.25")
        with self.assertRaises(ValueError):
            eng.parse_rational_q("5/-2")
        self.assertFalse(eng.is_exact_int(True))
        self.assertFalse(eng.is_exact_int(False))
        self.assertTrue(eng.is_exact_int(42))
        self.assertEqual(eng.parse_rational_q("7/3"), Fraction(7, 3))

    def test_03_r5_operator_card_schema_tamper_kills(self) -> None:
        base_card = eng.make_card(
            card_id="portal:P_TEST_VALID",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Valid Test Card",
            primitives=("matroid_flat_flag_lattice",),
            glyphs=("\u2a69",),
            operator_tags=("matroid_epw_flat_flag",),
            regime_tags=("finite_matroid_flat_lattice",),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel="track-s178-convergence-engine-s1/PREREG_W22_CONVERGENCE_ENGINE.json",
        )
        # Tamper 1: invalid glyph outside Aletheia 8-glyph alphabet
        c1 = copy.deepcopy(base_card)
        c1["exact_operators"]["glyphs"] = ["\u2605"]
        with self.assertRaises(ValueError):
            eng.validate_operator_card_v1(c1)

        # Tamper 2: forbidden private org
        c2 = copy.deepcopy(base_card)
        c2["org"] = "[REDACTED_SECRET:private_org_ref]"
        with self.assertRaises(ValueError):
            eng.validate_operator_card_v1(c2)

        # Tamper 3: host-path leak in provenance_rel
        c3 = copy.deepcopy(base_card)
        c3["provenance_rel"] = "/" + "home/" + "alice/secret.md"
        with self.assertRaises(ValueError):
            eng.validate_operator_card_v1(c3)

        # Tamper 4: private repo name leak in title
        c4 = copy.deepcopy(base_card)
        c4["title"] = "Leaked " + "aletheia" + "-corpus reference"
        with self.assertRaises(ValueError):
            eng.validate_operator_card_v1(c4)

        # Tamper 5: zero-denominator exact bound in lock
        c5 = copy.deepcopy(base_card)
        c5["locks_obstructions"] = [{
            "lock_id": "L-BAD",
            "obstruction_class": "bad",
            "domain_regime": "reg",
            "failing_hypothesis": "bad hypothesis",
            "exact_bound_q": "1/0",
            "required_key_types": ["k1"],
            "glyph": "\u29c7",
        }]
        with self.assertRaises(ValueError):
            eng.validate_operator_card_v1(c5)

        # Tamper 6: missing required key field
        c6 = copy.deepcopy(base_card)
        del c6["status"]
        with self.assertRaises(ValueError):
            eng.validate_operator_card_v1(c6)

    def test_04_exact_pure_q_fisher_test(self) -> None:
        # Extreme separation [[10, 0], [0, 10]] -> 1 / C(20, 10) = 1 / 184756
        p_ext = eng.exact_fisher_one_sided_greater_q(10, 0, 0, 10)
        self.assertEqual(p_ext, Fraction(1, 184756))
        # Boundary sum P(X >= 0) == 1
        p_all = eng.exact_fisher_one_sided_greater_q(0, 5, 5, 0)
        self.assertEqual(p_all, Fraction(1, 1))
        # Balanced [[5, 5], [5, 5]] exact combinatorial rational
        p_mid = eng.exact_fisher_one_sided_greater_q(5, 5, 5, 5)
        self.assertEqual(p_mid, Fraction(62065, 92378))
        # Negative count must fail
        with self.assertRaises(ValueError):
            eng.exact_fisher_one_sided_greater_q(-1, 5, 5, 5)
        # Bool-as-int must fail
        with self.assertRaises(ValueError):
            eng.exact_fisher_one_sided_greater_q(True, 5, 5, 5)  # type: ignore[arg-type]

    def test_05_r5_law5_anti_smuggling_and_tamper_mutants(self) -> None:
        w22_cards, _ = eng.extract_wave22_typed_cards(eng.EXPEDITION_ROOT)
        by_id = {c["card_id"]: c for c in w22_cards}

        # Valid unlock S167 x P211 must pass
        ok = eng.evaluate_pair_convergence(by_id["track:S167"], by_id["portal:P211"])
        self.assertTrue(ok["accepted"])
        self.assertEqual(ok["verdict"], "VERIFIED_BRIDGE")
        self.assertGreaterEqual(len(ok["unlocks"]), 1)

        # R5 Mutant A: injecting lock domain_regime into key invalid_regimes MUST flip PASS -> REJECT
        p211_bad = copy.deepcopy(by_id["portal:P211"])
        p211_bad["keys_mechanisms"][0]["invalid_regimes"].append("saturated_discrete_actuator_or_quantizer")
        p211_bad["exact_operators"]["tags"] = ["host_contention_control"]
        p211_bad["primitives"] = ["scan_cycle_atomic_commit"]
        bad_res = eng.evaluate_pair_convergence(by_id["track:S167"], p211_bad)
        self.assertFalse(bad_res["accepted"])
        self.assertEqual(bad_res["verdict"], "REJECTED_LEXICAL_SMUGGLE")

        # R5 Mutant B: setting key card status to FALSIFIED_KILL blocks theorem unlock S161 x S176
        s161_killed = copy.deepcopy(by_id["track:S161"])
        s161_killed["status"] = "FALSIFIED_KILL"
        killed_res = eng.evaluate_pair_convergence(s161_killed, by_id["track:S176"])
        self.assertFalse(killed_res["accepted"])
        self.assertEqual(killed_res["reject_reason"], "LAW4_FALSIFIED_KILL_SOUNDNESS_FIREWALL")

        # Confirm P217 (FALSIFIED_KILL) is blocked vs theorem S161 yet cleanly matches S166 honeypot detector lock
        p217_vs_s161 = eng.evaluate_pair_convergence(by_id["portal:P217"], by_id["track:S161"])
        self.assertFalse(p217_vs_s161["accepted"])
        p217_vs_s166 = eng.evaluate_pair_convergence(by_id["portal:P217"], by_id["track:S166"])
        self.assertTrue(p217_vs_s166["accepted"])
        self.assertEqual(p217_vs_s166["unlocks"][0]["key_type"], "adversarial_honeypot_witness")

        # R5 Mutant C: pure lexical decoy card with matching words in title but no shared operator/lock-key MUST reject
        vocab_decoy = eng.make_card(
            card_id="decoy:pure_vocab_es_plc",
            source_kind="decoy_control",
            org="expedition",
            pillar="bio_connectome",
            title="Evolution Strategies SiliQuant FT_PIWL Windup OOB Revert Words Only",
            primitives=("unrelated_surface_prose",),
            glyphs=("\u27e0",),
            operator_tags=("celestial_astrometry",),
            regime_tags=("unrelated_regime",),
            forbidden_regimes=(),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel="track-s178-convergence-engine-s1/PREREG_W22_CONVERGENCE_ENGINE.json",
        )
        v_res = eng.evaluate_pair_convergence(by_id["track:S167"], vocab_decoy)
        self.assertFalse(v_res["accepted"])
        self.assertEqual(v_res["reject_reason"], "LAW5_NO_EXACT_OPERATOR_OR_LOCK_KEY_BACKBONE")

    def test_06_incremental_upsert_idempotency_and_sqlite_parity(self) -> None:
        w22_cards, _ = eng.extract_wave22_typed_cards(eng.EXPEDITION_ROOT)
        probe = copy.deepcopy(w22_cards[0])
        probe["card_id"] = "portal:P_UPSERT_TEST"

        with tempfile.TemporaryDirectory(prefix="s178_test_") as tdir:
            db_path = Path(tdir) / "idx.sqlite"
            idx_mem = eng.ConvergenceIndex(db_path=None)
            idx_sql = eng.ConvergenceIndex(db_path=db_path)
            try:
                idx_mem.bulk_load(w22_cards)
                idx_sql.bulk_load(w22_cards)
                r1_mem = idx_mem.upsert_card_incremental(probe, top_k=6)
                r1_sql = idx_sql.upsert_card_incremental(probe, top_k=6)
                self.assertEqual(r1_mem, r1_sql)
                # Re-upsert mutated card with empty ops/keys -> old postings must be purged
                probe_empty = copy.deepcopy(probe)
                probe_empty["primitives"] = ["isolated_unique_primitive_xyz"]
                probe_empty["exact_operators"]["tags"] = ["celestial_astrometry"]
                probe_empty["locks_obstructions"] = []
                probe_empty["keys_mechanisms"] = []
                r2_mem = idx_mem.upsert_card_incremental(probe_empty, top_k=6)
                r2_sql = idx_sql.upsert_card_incremental(probe_empty, top_k=6)
                self.assertEqual(r2_mem, r2_sql)
                self.assertEqual(r2_mem["matches_found"], 0)
            finally:
                idx_sql.close()

    def test_07_full_stage1_gates_pass_and_prereg_strict(self) -> None:
        prereg = eng.parse_strict_json(eng.PREREG_PATH.read_text(encoding="utf-8"))
        self.assertEqual(prereg["prereg_id"], "PREREG-W22-CONVERGENCE-ENGINE")
        res = eng.run_full_stage1(eng.EXPEDITION_ROOT, write_verdict=False, deterministic_only=True)
        p = res["payload"]
        self.assertEqual(p["overall_stage1_disposition"], "PROMOTE_TO_STAGE2")
        kc = p["exp_q72b_kg_c1"]
        self.assertEqual(kc["verdict"], "PASS")
        self.assertGreaterEqual(eng.parse_rational_q(kc["engine_metrics"]["recall_q"]), Fraction(9, 10))
        self.assertLessEqual(eng.parse_rational_q(kc["engine_metrics"]["fpr_q"]), Fraction(1, 10))
        self.assertTrue(kc["exact_fisher_tests_pure_q"]["p_overall_lt_1_100"])
        self.assertGreaterEqual(len(p["exp_q72c_frontier"]["top_unmined_lock_key_convergences"]), 10)
        self.assertGreaterEqual(len(p["exp_q72c_frontier"]["top_3way_triangles"]), 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
