#!/usr/bin/env python3
"""R5 Must-Fail & 3x -I Determinism Suite for tools/forward_unlock_explorer.py (SOP-22 / CS-31).

Pure Python 3 stdlib, zero floats, zero ast.Div (/), zero bare asserts, O_NOFOLLOW-safe.
Bit-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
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


REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT.joinpath("tools")
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import forward_unlock_explorer as fue  # noqa: E402


class TestForwardUnlockExplorerR5(unittest.TestCase):
    """Comprehensive R1-R5, Law-5, Smith EV/cost, cycle-safety, and 975-card coupling checks."""

    def test_01_ast_zero_floats_zero_div_zero_bare_asserts(self) -> None:
        targets = (
            TOOLS_DIR.joinpath("forward_unlock_explorer.py"),
            Path(__file__).resolve(),
        )
        for p in targets:
            src = fue.strict_read_bytes_nofollow(p, f"ast_src({p.name})").decode("utf-8", "strict")
            tree = ast.parse(src, filename=p.name)
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            ast_divs = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Div)]
            self.assertEqual(bare_asserts, [], f"bare asserts in {p.name}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"float constants in {p.name}: {float_consts}")
            self.assertEqual(ast_divs, [], f"ast.Div (/) in {p.name}: {ast_divs}")

    def test_02_r5_pure_q_and_strict_json_refusals(self) -> None:
        self.assertEqual(fue.q_div(Fraction(7, 3), Fraction(5, 2)), Fraction(14, 15))
        self.assertEqual(fue.dec_from_q(Fraction(1, 8), places=4), "0.1250")
        self.assertTrue(fue.is_exact_int(42))
        self.assertFalse(fue.is_exact_int(True))
        self.assertFalse(fue.is_exact_int(False))

        with self.assertRaises(fue.ForwardUnlockError):
            fue.q_div(Fraction(1, 1), Fraction(0, 1))
        with self.assertRaises(fue.ForwardUnlockError):
            fue.parse_q_str("3/0", "bad_den")
        with self.assertRaises(fue.ForwardUnlockError):
            fue.parse_q_str("1.5", "bad_float")
        with self.assertRaises(fue.ForwardUnlockError):
            fue.parse_strict_json_bytes(b'{"a": 0.5}', "float_json")
        with self.assertRaises(fue.ForwardUnlockError):
            fue.parse_strict_json_bytes(b'{"a": NaN}', "nan_json")
        with self.assertRaises(fue.ForwardUnlockError):
            fue.parse_strict_json_bytes(b'{"a": 1, "a": 2}', "dup_json")
        with self.assertRaises(fue.ForwardUnlockError):
            fue.parse_strict_json_bytes(b'{"a": 1}\r\n', "crlf_json")

    def test_03_r5_nofollow_symlink_and_leak_refusals(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fue_io_r5_") as tdir_s:
            tdir = Path(tdir_s)
            real_f = tdir.joinpath("data.json")
            sha = fue.atomic_write_text_nofollow(real_f, '{"clean": true}\n', "clean_write")
            self.assertEqual(len(sha), 64)
            sym_f = tdir.joinpath("sym.json")
            sym_f.symlink_to(real_f)
            with self.assertRaises(fue.ForwardUnlockError) as ctx_r:
                fue.strict_read_bytes_nofollow(sym_f, "sym_read")
            self.assertEqual(ctx_r.exception.code, "SYMLINK_REFUSED")
            with self.assertRaises(fue.ForwardUnlockError) as ctx_w:
                fue.atomic_write_text_nofollow(sym_f, '{"clean": false}\n', "sym_write")
            self.assertEqual(ctx_w.exception.code, "SYMLINK_REFUSED")

        host_leak = chr(47) + "ho" + "me" + chr(47) + "alice" + chr(47) + "secret.txt"
        with self.assertRaises(fue.ForwardUnlockError) as ctx_l:
            fue.scan_object_for_leaks({"msg": host_leak}, "leak_test")
        self.assertEqual(ctx_l.exception.code, "HOST_PATH_LEAK")

        priv_leak = "aska-" + "digital"
        with self.assertRaises(fue.ForwardUnlockError) as ctx_p:
            fue.scan_object_for_leaks({"org": priv_leak}, "priv_test")
        self.assertEqual(ctx_p.exception.code, "PRIVACY_LEAK")

    def test_04_cycle_safety_transitive_law5_and_vocab_decoys(self) -> None:
        s178 = fue.load_s178_engine(REPO_ROOT)
        w22_cards, _ = s178.extract_wave22_typed_cards(REPO_ROOT)
        by_id = {c["card_id"]: c for c in w22_cards}

        # Construct a cyclic triangle + transitive Law-5 regime trap + vocabulary-only decoy
        card_s = copy.deepcopy(by_id["portal:P212"])
        card_m = copy.deepcopy(by_id["track:S174"])
        card_d_valid = copy.deepcopy(by_id["portal:P214"])
        card_d_trap = copy.deepcopy(by_id["track:S163"])
        card_d_trap["keys_mechanisms"].append({
            "key_id": "KEY-TRAP-BRIDGE",
            "key_type": "crossover_horizon_and_cs09_dual_detector",
            "domain_regime": "asymptotic_vs_finite_cutoff_regime",
            "assumptions_relaxed": ["synthetic_bridge"],
            "mechanism_signature": "Test trap checking transitive endpoint regime contradiction firewall",
            "exact_guarantee_q": "1/1",
            "valid_regimes": ["asymptotic_vs_finite_cutoff_regime"],
            "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
            "glyph": "\u29c5",
        })
        vocab_decoy = s178.make_card(
            card_id="decoy:vocab_only_unlock",
            source_kind="decoy_control",
            org="expedition",
            pillar="bio_connectome",
            title="Holographic Unlock Crossover Sheaf Curvature",
            primitives=("surface_buzzword_only",),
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
            provenance_rel="track-s178-convergence-engine-s1/STAGE1_REPORT.md",
        )
        idx = s178.ConvergenceIndex(db_path=None)
        idx.bulk_load([card_s, card_m, card_d_valid, card_d_trap, vocab_decoy, by_id["portal:P202"]])
        res = fue.explore_forward_unlocks(idx, s178, ["portal:P212"], max_depth1_per_seed=8, max_depth2_per_mid=4)
        p = res["payload"]

        # Cycle safety: no repeated canonical node in any path
        for row in p["depth1_unlocks"] + p["depth2_unlocks"]:
            canon = [fue._canonical_base_id(x) for x in row["path"]]
            self.assertEqual(len(canon), len(set(canon)), f"cycle detected in {row['path']}")

        # Transitive Law-5: P212 -> S174 -> S163 MUST be blocked (CCR vs finite_discrete_codebook)
        d2_paths = [r["path"] for r in p["depth2_unlocks"]]
        self.assertFalse(any("track:S163" in pt for pt in d2_paths), f"transitive trap leaked: {d2_paths}")
        self.assertTrue(any("portal:P214" in pt for pt in d2_paths), f"valid P212 -> S174 -> P214 missing: {d2_paths}")
        self.assertFalse(
            any("decoy:vocab_only_unlock" in r["path"] for r in p["depth1_unlocks"] + p["depth2_unlocks"])
        )
        self.assertGreaterEqual(len(p["law5_rejection_samples"]), 2)

        # Unverified CANDIDATE_STAGE0 seed must be skipped cleanly under SOP-22 trigger gate
        cand_res = fue.explore_forward_unlocks(idx, s178, ["portal:P202"])
        self.assertEqual(cand_res["payload"]["seeds_expanded"], [])
        self.assertEqual(len(cand_res["payload"]["skipped_unverified_seeds"]), 1)
        self.assertEqual(cand_res["payload"]["skipped_unverified_seeds"][0]["card_id"], "portal:P202")

    def test_05_r5_smith_ev_cost_order_and_swap_refusal(self) -> None:
        valid_order = [
            {"path_id": "A", "expected_value_q": "10/1", "stage1_cost_q": "1/1"},
            {"path_id": "B", "expected_value_q": "6/1", "stage1_cost_q": "2/1"},
            {"path_id": "C", "expected_value_q": "3/1", "stage1_cost_q": "2/1"},
        ]
        fue.validate_smith_priority_order(valid_order)
        swapped = [valid_order[1], valid_order[0], valid_order[2]]
        with self.assertRaises(fue.ForwardUnlockError) as ctx:
            fue.validate_smith_priority_order(swapped)
        self.assertEqual(ctx.exception.code, "SMITH_ORDER_VIOLATION")

    def test_06_live_s178_975_corpus_and_wave22_winners(self) -> None:
        s178, index, meta = fue.build_corpus_and_index(REPO_ROOT, include_wave22_winners=True)
        self.assertGreaterEqual(meta["s178_base_cards"], 975)
        self.assertGreaterEqual(meta["total_cards"], meta["s178_base_cards"])

        xref = fue._load_s178_convergence_xref(REPO_ROOT)
        tree1 = fue.explore_forward_unlocks(
            index,
            s178,
            fue.WAVE22_DEFAULT_SEEDS,
            s178_xref=xref,
            max_depth1_per_seed=8,
            max_depth2_per_mid=4,
        )
        tree2 = fue.explore_forward_unlocks(
            index,
            s178,
            fue.WAVE22_DEFAULT_SEEDS,
            s178_xref=xref,
            max_depth1_per_seed=8,
            max_depth2_per_mid=4,
        )
        self.assertEqual(tree1["deterministic_payload_sha256"], tree2["deterministic_payload_sha256"])

        p = tree1["payload"]
        self.assertEqual(len(p["seeds_expanded"]), 17)
        self.assertIn("track:S184", p["seeds_expanded"])
        self.assertIn("track:S184b", p["seeds_expanded"])
        self.assertGreaterEqual(p["summary"]["depth1_paths"], 20)
        self.assertGreaterEqual(p["summary"]["depth2_paths"], 10)
        s184_targets = {
            r["path"][-1]
            for r in p["depth1_unlocks"] + p["depth2_unlocks"]
            if r["path"][0] in ("track:S184", "track:S184b")
        }
        self.assertIn("track:S183b-Inkling2-FormA", s184_targets)
        self.assertIn("track:S183b-Inkling2-FormB", s184_targets)
        self.assertIn("track:S184-Gemma4-E4B-it", s184_targets)
        for ucls in fue.UNLOCK_CLASSES:
            self.assertGreaterEqual(p["summary"]["unlock_class_hits"][ucls], 1, f"missing hits for {ucls}")

        # Verify SOP-16 historical anchor and S178 convergence cross-checks fired
        d2 = p["depth2_unlocks"]
        self.assertTrue(any(len(r["sop16_anchors"]) >= 1 for r in d2))
        self.assertTrue(any(r["s178_convergence_xref"]["matched"] for r in d2))

        # Verify self_test helper passes cleanly
        st = fue.run_self_test(REPO_ROOT)
        self.assertTrue(st["passed"])
        self.assertGreaterEqual(st["r5_controls_killed"], 12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
