#!/usr/bin/env python3
"""Track S256 / EXP-Q123 Arm C verification test suite (unittest only, zero bare asserts).

Runs cleanly under all three isolated R4 Python modes:
  - python3 -I -B test_arm_c_prover.py
  - python3 -I -O -B test_arm_c_prover.py
  - python3 -I -B -W error test_arm_c_prover.py

Zero raw home paths; zero .pyc/.olean/ELF artifacts left in workspace.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import random
import re
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import resistance_lean_prover as rlp  # noqa: E402

MANIFEST_PATH = HERE / "benchmark_manifest.json"
VERDICT_PATH = HERE / "ARM_C_VERDICT.json"
M5_DIR = Path.home() / "hf-releases" / "aletheia-micromodels" / "m5-lean-triage"
HOME_LEAK_RE = re.compile(r"/home/[A-Za-z0-9_.-]+")
FORBID_LEAK_STRS = (":= by", "by omega", "by decide", "by simp", "by exact", "sorry", "admit")


def _r5_goal_leak(goal: str) -> bool:
    if any(tok in goal for tok in FORBID_LEAK_STRS) or re.search(r"\bby\b", goal):
        return True
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    closers = set(pairs.values())
    depth = 0
    for i, ch in enumerate(goal):
        if ch in pairs:
            depth += 1
        elif ch in closers:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and goal.startswith(":=", i):
            return True
    return False


class TestArmCProver(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.manifest = json.loads(rlp.safe_read_bytes(MANIFEST_PATH).decode("utf-8"))
        cls.m5 = rlp.M5Int8Predictor(M5_DIR)
        cls.oracle = rlp.LiveLeanKernelOracle()

    def test_01_manifest_zero_overlap_and_no_r5_leak(self) -> None:
        theorems = self.manifest["theorems"]
        self.assertGreaterEqual(len(theorems), 40)
        self.assertLessEqual(len(theorems), 60)
        self.assertEqual(len(theorems), self.manifest["n_theorems"])

        cfg = json.loads(rlp.safe_read_bytes(M5_DIR / "config.json").decode("utf-8"))
        qids = set(cfg["r5_quarantine"]["ids"])
        corpus_raw = rlp.safe_read_bytes(M5_DIR / "data" / "lean_triage_corpus.jsonl", cap=32_000_000)
        self.assertEqual(rlp.sha256_bytes(corpus_raw), self.manifest["corpus_sha256"])

        tr_va_ids: set[str] = set()
        tr_va_tracks: set[str] = set()
        tr_va_files: set[str] = set()
        tr_va_goals: set[str] = set()
        test_ids: set[str] = set()
        for line in corpus_raw.decode("utf-8").splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            if row["id"] in qids:
                continue
            if row["split"] in ("train", "val"):
                tr_va_ids.add(row["id"])
                tr_va_tracks.add(row["track_group"])
                tr_va_files.add(row["file"])
                tr_va_goals.add(row["goal_text"])
            elif row["split"] == "test":
                test_ids.add(row["id"])

        self.assertEqual(len(test_ids), 3106)
        seen_ids: set[str] = set()
        for thm in theorems:
            tid = thm["id"]
            self.assertNotIn(tid, seen_ids)
            seen_ids.add(tid)
            self.assertIn(tid, test_ids)
            self.assertNotIn(tid, tr_va_ids)
            self.assertNotIn(thm["track_group"], tr_va_tracks)
            self.assertNotIn(thm["file"], tr_va_files)
            self.assertNotIn(thm["goal_text"], tr_va_goals)
            self.assertFalse(_r5_goal_leak(thm["goal_text"]), f"R5 goal leak in {tid}")
            self.assertFalse(_r5_goal_leak(thm["standalone_header"]), f"R5 header leak in {tid}")
            self.assertEqual(
                rlp.sha256_bytes(thm["goal_text"].encode("utf-8")),
                thm["goal_sha256"],
            )

    def test_02_m5_int8_parity_and_tamper_fail_closed(self) -> None:
        aligned: dict[str, dict] = {}
        with open(M5_DIR / "test_predictions_aligned.jsonl", encoding="utf-8") as fh:
            _ = next(fh)
            for line in fh:
                if line.strip():
                    rec = json.loads(line)
                    aligned[rec["id"]] = rec

        max_prob_err = 0.0
        max_lines_err = 0.0
        for thm in self.manifest["theorems"]:
            pred = self.m5.predict(thm["goal_text"])
            ref = aligned[thm["id"]]["models"]["B2_dense_mlp_int8"]
            self.assertEqual(pred["proof_tier"], ref["tier_pred"])
            self.assertEqual(pred["tactic_family"], ref["fam_pred"])
            for i, tier in enumerate(self.m5.tiers):
                max_prob_err = max(max_prob_err, abs(pred["p_tier"][tier] - ref["tier_probs"][i]))
            for i, fam in enumerate(self.m5.families):
                max_prob_err = max(max_prob_err, abs(pred["p_family"][fam] - ref["fam_probs"][i]))
            max_lines_err = max(max_lines_err, abs(pred["proof_lines_log1p_pred"] - ref["lines_pred"]))

        self.assertLess(max_prob_err, 1e-5)
        self.assertLess(max_lines_err, 1e-5)

        # Tamper test: flipping one byte in model_int8.json must fail closed
        with tempfile.TemporaryDirectory(prefix="armc_tamper_") as tmp:
            tdir = Path(tmp)
            for fname in ("SHA256SUMS", "config.json", "model_int8.json"):
                data = rlp.safe_read_bytes(M5_DIR / fname)
                if fname == "model_int8.json":
                    data = data + b" "
                (tdir / fname).write_bytes(data)
            with self.assertRaises(RuntimeError):
                rlp.M5Int8Predictor(tdir)

    def test_03_series_parallel_exact_oracle_and_rayleigh_monotonicity(self) -> None:
        rng = random.Random(256)
        for _ in range(40):
            a = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            b = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            c = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            r_and = rlp.series_resistance_exact([a, b])
            r_or = rlp.parallel_resistance_exact([a, b])
            # Series additivity & strict growth
            self.assertEqual(r_and, a + b)
            self.assertGreater(r_and, a)
            self.assertGreater(r_and, b)
            # Parallel dominance (Arm A parallel_lt_left/right)
            self.assertEqual(r_or, (a * b) / (a + b))
            self.assertLess(r_or, a)
            self.assertLess(r_or, b)
            # Rayleigh monotonicity: raising leaf resistance raises parallel effRes
            r_or_raised = rlp.parallel_resistance_exact([a * Fraction(3, 2), b])
            self.assertGreater(r_or_raised, r_or)
            # Adding an OR branch strictly lowers effRes (Arm A add_or_branch_strict_drop)
            r_or_added = rlp.parallel_resistance_exact([a, b, c])
            self.assertLess(r_or_added, r_or)
            # Float vs exact Fraction parity
            r_flt = rlp.parallel_resistance_float([float(a), float(b), float(c)])
            self.assertLess(abs(r_flt - float(r_or_added)), 1e-12)

        # Syntactic AND-conjunct splitter preserves nested parentheses
        hdr = "theorem demo (a b : Nat) : (a < b ∧ b < a + 1) ∧ a = a ∧ b ≥ 0"
        parts = rlp.split_top_level_conjuncts(hdr)
        self.assertEqual(len(parts), 3)
        self.assertIn("(a < b \u2227 b < a + 1)", parts[0])

    def test_04_live_lean_kg0_and_r5_sorry_trap(self) -> None:
        # 1. Pick one theorem per tactic family (6 real held-out manifest theorems)
        by_fam: dict[str, dict] = {}
        for thm in self.manifest["theorems"]:
            if thm["tactic_family"] not in by_fam:
                by_fam[thm["tactic_family"]] = thm
        sample = [by_fam[k] for k in sorted(by_fam)]
        self.assertEqual(len(sample), 6)

        # 2. Verify R5 sorry/admit/native_decide trap rejected at BOTH static guard AND live kernel
        thm0 = sample[0]
        for bad_name, bad_tac in (
            ("r5_sorry", "sorry"),
            ("r5_admit", "admit"),
            ("r5_native", "native_decide"),
        ):
            bad_arm = dict(rlp.SORRY_TRAP_ARM, arm_id=-10, name=bad_name, tactic=bad_tac)
            res_static = self.oracle.verify(thm0, bad_arm, bypass_static_token_guard=False)
            self.assertFalse(res_static["accepted"])
            self.assertIn("FORBIDDEN_TOKEN", str(res_static["reject_reason"]))

        # Live kernel check: bypass static guard on `sorry` and prove live `lean` catches `sorryAx`
        res_live_sorry = self.oracle.verify(thm0, rlp.SORRY_TRAP_ARM, bypass_static_token_guard=True)
        self.assertTrue(res_live_sorry["live_lean_executed"])
        self.assertFalse(res_live_sorry["accepted"])
        self.assertIn("sorryAx", res_live_sorry["axioms"])
        self.assertFalse(res_live_sorry["axioms_valid"])
        self.assertIn("FORBIDDEN_AXIOM", str(res_live_sorry["reject_reason"]))

        # 3. False-statement R5 negative control: live `lean` must reject (1 : Nat) = 2
        false_thm = {
            "id": "r5-false-ctrl",
            "decl_name": "r5_false_ctrl",
            "standalone_header": "theorem r5_false_ctrl : (1 : Nat) = 2",
        }
        for aid in (0, 1, 2, 9):
            res_f = self.oracle.verify(false_thm, rlp.TACTIC_ARMS[aid])
            self.assertTrue(res_f["live_lean_executed"])
            self.assertFalse(res_f["accepted"])

        # 4. Run full M_resistance_physarum on the 6-theorem sample and check KG-0 invariants
        m5_map = {t["id"]: self.m5.predict(t["goal_text"]) for t in sample}
        sub_map = {
            t["id"]: [self.m5.predict(sg) for sg in rlp.split_top_level_conjuncts(t["standalone_header"])]
            for t in sample
        }
        out = rlp.run_resistance_physarum(
            "unit_sample_M",
            sample,
            m5_map,
            sub_map,
            self.oracle,
            budget=rlp.B_MAX,
            enable_online_physarum=True,
        )
        self.assertEqual(out["false_accepts"], 0)
        self.assertTrue(set(out["observed_axioms"]).issubset(rlp.ALLOWED_AXIOMS))
        self.assertTrue(out["rayleigh_monotonicity"]["all_strictly_monotone"])
        self.assertLess(out["fraction_oracle"]["max_abs_err"], 1e-11)

    def test_05_verdict_json_consistency_and_hygiene(self) -> None:
        self.assertTrue(VERDICT_PATH.exists(), "ARM_C_VERDICT.json must exist")
        v_raw = rlp.safe_read_bytes(VERDICT_PATH).decode("utf-8")
        v = json.loads(v_raw)

        self.assertEqual(v["schema"], rlp.SCHEMA_VERSION)
        self.assertEqual(
            v["benchmark"]["manifest_sha256"],
            rlp.sha256_bytes(rlp.safe_read_bytes(MANIFEST_PATH)),
        )
        self.assertEqual(v["m5_model"]["model_int8_sha256"], self.m5.model_sha256)
        self.assertEqual(v["m5_model"]["config_sha256"], self.m5.config_sha256)
        self.assertEqual(v["kill_gates"]["KG_0_kernel_supremacy"], "PASS")
        self.assertEqual(v["live_lean_oracle"]["total_false_accepts"], 0)
        self.assertTrue(set(v["live_lean_oracle"]["observed_axioms_union"]).issubset(rlp.ALLOWED_AXIOMS))
        self.assertTrue(v["r5_negative_controls"]["sorry_trap_zero_false_accepts"])
        self.assertEqual(
            v["r5_negative_controls"]["R5_sorry_trap_static_guard"]["sorry_trap"]["rejected"],
            v["benchmark"]["n_theorems"],
        )
        self.assertEqual(
            v["r5_negative_controls"]["R5_sorry_trap_live_kernel"]["sorry_trap"]["rejected"],
            10,
        )

        # Re-derive exact policy averages and KG-D4 arithmetic from per_theorem_summary
        for pname, pdata in v["policies"].items():
            rows = pdata["per_theorem_summary"]
            self.assertEqual(len(rows), v["benchmark"]["n_theorems"], f"count mismatch in {pname}")
            solved_rows = [r for r in rows if r["solved"]]
            self.assertEqual(pdata["solved"], len(solved_rows))
            self.assertEqual(pdata["total_lean_calls"], sum(r["calls"] for r in rows))
            self.assertAlmostEqual(
                pdata["mean_lean_calls_all"],
                pdata["total_lean_calls"] / len(rows),
                places=5,
            )
            if solved_rows:
                self.assertAlmostEqual(
                    pdata["mean_lean_calls_solved"],
                    sum(r["calls"] for r in solved_rows) / len(solved_rows),
                    places=5,
                )

        b2_mean = v["policies"]["B2_m5_greedy"]["mean_lean_calls_all"]
        m_mean = v["policies"]["M_resistance_physarum"]["mean_lean_calls_all"]
        red_b2 = (b2_mean - m_mean) / b2_mean
        self.assertAlmostEqual(v["comparisons"]["M_vs_B2_rel_call_reduction_all"], red_b2, places=5)
        expected_d4 = (
            "PASS" if (red_b2 >= rlp.KG_D4_THRESHOLD and v["policies"]["M_resistance_physarum"]["solved"] >= v["policies"]["B2_m5_greedy"]["solved"])
            else ("PARTIAL" if (red_b2 > 0.0 and v["policies"]["M_resistance_physarum"]["solved"] >= v["policies"]["B2_m5_greedy"]["solved"]) else "NULL_RESULT")
        )
        self.assertEqual(v["kill_gates"]["KG_D4_status"], expected_d4)

        # Workspace hygiene: zero raw home paths, zero bare asserts, zero .pyc/.olean/ELF
        for root, dirs, files in os.walk(HERE):
            self.assertNotIn("__pycache__", dirs)
            for fname in files:
                fpath = Path(root) / fname
                low = fname.lower()
                self.assertFalse(low.endswith(".pyc"), f"stray .pyc: {fname}")
                self.assertFalse(low.endswith(".olean"), f"stray .olean: {fname}")
                head = fpath.read_bytes()[:4]
                self.assertNotEqual(head, b"\x7fELF", f"ELF binary in workspace: {fname}")
                if low.endswith((".py", ".json", ".md")):
                    text = fpath.read_text(encoding="utf-8")
                    self.assertIsNone(HOME_LEAK_RE.search(text), f"raw home path leak in {fname}")
                if low.endswith(".py"):
                    tree = ast.parse(fpath.read_text(encoding="utf-8"), filename=fname)
                    bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                    self.assertEqual(bare_asserts, [], f"bare assert(s) in {fname}: {bare_asserts}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
