#!/usr/bin/env python3
"""M1c aletheia-homing-cx verification suite (Track S254 / EXP-Q122).

Zero bare asserts (unittest + homing_core.check). Zero third-party deps: the
whole suite runs under `python3 -I -S -B`. Covers INT8<->FP32 parity
(max_abs_err <= 0.02), R5 shuffled-label null collapse, R5 1-byte corrupted
checkpoint SHA-256 fail-closed, R5 prefix-causality (t=8 invariant under suffix
mutations), SHA-256-pinned re-derivation of ALL STAGE_M1_VERDICT.json held-out
test metrics from test_predictions_aligned.jsonl (<= 1e-4), exact promoted-model
STALL_TIMEOUT slice pins (val-thr recall + recall@FPR<=10%), and CLI isolation.

Run 3x: python3 -I -B / python3 -I -O -B / python3 -I -B -W error.
Advisory model: KG-2/KG-3 performance gates are adjudicated in the verdict,
NOT here; this suite verifies engineering invariants only.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from homing_core import T_BINS, N_FEATURES, auroc, average_precision, brier, check  # noqa: E402
import homing_infer as hi  # noqa: E402

PARITY_GATE = 0.02
NULL_COLLAPSE_CEIL = 0.58
FPR_CAP = 0.10


def _recall_at_fpr_cap(scores, y_stall, cap=FPR_CAP):
    """Max stall recall over thresholds whose FPR on non-stall runs <= cap."""
    neg = [s for s, y in zip(scores, y_stall) if y == 0]
    pos = [s for s, y in zip(scores, y_stall) if y == 1]
    n_neg, n_pos = len(neg), len(pos)
    best_r, best_fpr = 0.0, 0.0
    for thr in sorted(set(scores), reverse=True):
        fp = sum(1 for s in neg if s >= thr)
        fpr = fp / n_neg
        if fpr > cap:
            continue
        tp = sum(1 for s in pos if s >= thr)
        r = tp / n_pos
        if r > best_r:
            best_r, best_fpr = r, fpr
    return best_r, best_fpr


def _rederive(scores, y, thr):
    """Mirror of train_homing_cx.eval_scores on stored aligned probabilities."""
    tp = fp = fn = 0
    for s, yy in zip(scores, y):
        pred = 1 if s >= thr else 0
        if pred == 1 and yy == 1:
            tp += 1
        elif pred == 1 and yy == 0:
            fp += 1
        elif pred == 0 and yy == 1:
            fn += 1
    prec = tp / (tp + fp) if (tp + fp) else 0.0
    rec = tp / (tp + fn) if (tp + fn) else 0.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) else 0.0
    return {"auroc": auroc(scores, y), "pr_auc": average_precision(scores, y),
            "f1": f1, "brier": brier(scores, y), "precision": prec, "recall": rec}


class TestHomingCX(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mdir = hi.model_dir()
        cls.model, cls.sha = hi.load_model(cls.mdir)
        with open(os.path.join(cls.mdir, "parity_reference.json"), encoding="utf-8") as fh:
            cls.parity = json.load(fh)
        with open(os.path.join(cls.mdir, "eval_fixture.json"), encoding="utf-8") as fh:
            cls.fixture = json.load(fh)
        with open(os.path.join(HERE, "STAGE_M1_VERDICT.json"), encoding="utf-8") as fh:
            cls.verdict = json.load(fh)
        sums = {}
        for line in hi.safe_read_bytes(os.path.join(cls.mdir, "SHA256SUMS")).decode("utf-8").splitlines():
            digest, name = line.split(None, 1)
            sums[name.strip()] = digest
        raw = hi.safe_read_bytes(os.path.join(cls.mdir, "test_predictions_aligned.jsonl"))
        check(hashlib.sha256(raw).hexdigest() == sums["test_predictions_aligned.jsonl"],
              "test_predictions_aligned.jsonl SHA-256 mismatch vs SHA256SUMS")
        lines = [json.loads(ln) for ln in raw.decode("utf-8").splitlines()]
        cls.aligned_meta = lines[0]["_meta"]
        cls.aligned = lines[1:]
        cls.stdlib = {}
        for row in cls.parity["rows"]:
            f = row["features"]
            p8, s8 = hi.forward(cls.model, f, 8)
            p20, s20 = hi.forward(cls.model, f, T_BINS)
            cls.stdlib[row["run_id"]] = (p8, s8, p20, s20)

    # --- isolation / fail-closed loading ------------------------------------
    def test_01_selftest_under_I_S_B(self):
        out = subprocess.run(
            [sys.executable, "-I", "-S", "-B", os.path.join(HERE, "homing_infer.py"), "--self-test"],
            capture_output=True, text=True, timeout=60, check=True).stdout
        obj = json.loads(out)
        self.assertEqual(obj["status"], "ready")
        self.assertEqual(obj["arch"], "gru")
        self.assertEqual(obj["model_sha256"], self.sha)

    def test_02_no_third_party_modules(self):
        code = (
            "import sys; sys.path.insert(0, %r); import homing_infer; "
            "bad=[m for m in ('torch','numpy','scipy','sklearn','site') if m in sys.modules]; "
            "print('CLEAN' if not bad else 'DIRTY:' + ','.join(bad))" % HERE
        )
        out = subprocess.run([sys.executable, "-I", "-S", "-B", "-c", code],
                             capture_output=True, text=True, timeout=60, check=True).stdout.strip()
        self.assertEqual(out, "CLEAN")

    def test_03_load_sha_matches_manifest_and_verdict(self):
        with open(os.path.join(self.mdir, "model_manifest.json"), encoding="utf-8") as fh:
            man = json.load(fh)
        self.assertEqual(self.sha, man["int8_sha256"])
        self.assertEqual(self.sha, self.verdict["model_manifest"]["int8_sha256"])
        self.assertEqual(self.model["arch"], "gru")

    def test_04_r5_one_byte_corruption_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            shutil.copy(os.path.join(self.mdir, "model_manifest.json"), td)
            src = os.path.join(self.mdir, "homing_cx_int8.json")
            dst = os.path.join(td, "homing_cx_int8.json")
            raw = bytearray(hi.safe_read_bytes(src))
            raw[len(raw) // 2] ^= 0x01
            with open(dst, "wb") as fh:
                fh.write(raw)
            with self.assertRaises(RuntimeError) as ctx:
                hi.load_model(td)
            self.assertIn("SHA-256 mismatch", str(ctx.exception))

    def test_05_truncated_checkpoint_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            shutil.copy(os.path.join(self.mdir, "model_manifest.json"), td)
            raw = hi.safe_read_bytes(os.path.join(self.mdir, "homing_cx_int8.json"))
            with open(os.path.join(td, "homing_cx_int8.json"), "wb") as fh:
                fh.write(raw[: len(raw) // 2])
            with self.assertRaises(RuntimeError):
                hi.load_model(td)

    # --- INT8 <-> FP32 parity ------------------------------------------------
    def test_06_parity_fp32_probability(self):
        errs = []
        for row in self.parity["rows"]:
            p8, _, p20, _ = self.stdlib[row["run_id"]]
            errs.append(abs(p8 - row["fp32_p8"]))
            errs.append(abs(p20 - row["fp32_p20"]))
        mx = max(errs)
        self.assertLessEqual(mx, PARITY_GATE)
        self.assertLessEqual(abs(mx - self.parity["max_abs_err"]), 1e-6)
        self.assertLessEqual(mx, self.verdict["int8_parity"]["max_abs_err"] + 1e-6)

    def test_07_parity_fp32_score(self):
        errs = []
        for row in self.parity["rows"]:
            _, s8, _, s20 = self.stdlib[row["run_id"]]
            errs.append(abs(s8 - row["fp32_score8"]))
            errs.append(abs(s20 - row["fp32_score20"]))
        mx = max(errs)
        self.assertLessEqual(mx, PARITY_GATE)
        self.assertLessEqual(abs(mx - self.parity["max_abs_err_score"]), 1e-6)

    def test_08_stdlib_reproduces_int8_reference(self):
        for row in self.parity["rows"]:
            p8, s8, p20, s20 = self.stdlib[row["run_id"]]
            for got, ref in ((p8, row["int8_p8"]), (s8, row["int8_score8"]),
                             (p20, row["int8_p20"]), (s20, row["int8_score20"])):
                self.assertLessEqual(abs(got - ref), 1e-4)

    # --- R5 prefix causality --------------------------------------------------
    def test_09_r5_prefix_causality_t8_suffix_mutation(self):
        for row in self.parity["rows"][:10]:
            f = [list(r) for r in row["features"]]
            base = hi.forward(self.model, f, 8)
            mutated = [list(r) for r in f]
            for i in range(8, T_BINS):
                mutated[i] = [1e6 if (i + j) % 2 else -1e6 for j in range(N_FEATURES)]
            self.assertEqual(hi.forward(self.model, mutated, 8), base)
            zeroed = [list(r) for r in f]
            for i in range(8, T_BINS):
                zeroed[i] = [0.0] * N_FEATURES
            self.assertEqual(hi.forward(self.model, zeroed, 8), base)

    # --- R5 shuffled-label null + live metric reproduction -------------------
    def test_10_r5_shuffled_null_collapse(self):
        y = self.fixture["y"]
        null = self.fixture["shuffled_null"]
        a8 = auroc(null["p8"], y)
        a4 = auroc(null["p4"], y)
        self.assertLess(a8, NULL_COLLAPSE_CEIL)
        self.assertLess(a4, NULL_COLLAPSE_CEIL)
        self.assertLessEqual(abs(a8 - self.verdict["shuffled_null"]["auroc_t8"]), 1e-6)
        self.assertTrue(self.verdict["shuffled_null"]["collapses"])

    def test_11_live_auroc_matches_verdict(self):
        y = self.fixture["y"]
        bt = self.verdict["test_table"]["B2_gru"]
        for h, key in (("8", "t8"), ("20", "t20")):
            live = auroc(self.fixture["scores"][h]["p"], y)
            self.assertLessEqual(abs(live - bt[key]["auroc"]), 1e-6)

    def test_12_stall_slice_integrity(self):
        f = self.fixture
        self.assertEqual(len(f["ids"]), 1677)
        self.assertEqual(sum(f["y_stall"]), 20)
        self.assertEqual(sum(f["y"]), 414)
        for ys, oc in zip(f["y_stall"], f["outcome"]):
            if ys == 1:
                self.assertEqual(oc, "STALL_TIMEOUT")
        self.assertEqual(self.verdict["data_integrity"]["stall_test"], 20)

    def test_13_promoted_stall_slice_exact_pins(self):
        rows, meta = self.aligned, self.aligned_meta
        ys = [r["y_stall"] for r in rows]
        mask = [i for i, v in enumerate(ys) if v == 1]
        self.assertEqual(len(mask), 20)
        b2 = self.verdict["test_table"]["B2_gru"]["stall_slice"]
        b0 = self.verdict["test_table"]["B0_heur"]["stall_slice"]
        self.assertEqual(b2["n"], 20)
        s20 = [r["B2_gru"]["20"] for r in rows]
        s8 = [r["B2_gru"]["8"] for r in rows]
        thr20, thr8 = meta["val_thr"]["B2_gru"]["20"], meta["val_thr"]["B2_gru"]["8"]
        r20 = sum(1 for i in mask if s20[i] >= thr20) / len(mask)
        r8 = sum(1 for i in mask if s8[i] >= thr8) / len(mask)
        # Law-3 honest weakness pinned exactly: the promoted GRU misses stalls.
        self.assertEqual(r20, 0.0)
        self.assertEqual(r8, 0.1)
        self.assertLessEqual(r20, 0.05)
        for got, key in ((r20, "recall_t20"), (r8, "recall_t8"),
                         (sum(s20[i] for i in mask) / len(mask), "mean_p_t20"),
                         (sum(s8[i] for i in mask) / len(mask), "mean_p_t8"),
                         (auroc(s20, ys), "stall_vs_rest_auroc_t20")):
            self.assertLessEqual(abs(got - b2[key]), 1e-4, "B2_gru stall " + key)
        for h in ("8", "20"):
            r, fpr = _recall_at_fpr_cap([row["B2_gru"][h] for row in rows], ys)
            self.assertEqual(r, 0.0)
            self.assertLessEqual(fpr, FPR_CAP + 1e-12)
        b0s20 = [r["B0_heur"]["20"] for r in rows]
        b0r20 = sum(1 for i in mask if b0s20[i] >= meta["val_thr"]["B0_heur"]["20"]) / len(mask)
        self.assertGreaterEqual(b0r20, 0.80)
        self.assertLessEqual(abs(b0r20 - b0["recall_t20"]), 1e-4)
        # The weakness is disclosed as advisory-only in the verdict (KG-4).
        kg4 = self.verdict["kg4"]
        self.assertTrue(kg4["PASS"])
        self.assertIn("advisory only", kg4["detail"])
        self.assertEqual(kg4["tier0_bypass"], 0)

    # --- CLI end-to-end + Law-4 footer / path hygiene -------------------------
    def test_14_cli_endtoend_no_raw_home_paths(self):
        row = self.parity["rows"][0]
        with tempfile.TemporaryDirectory() as td:
            fp = os.path.join(td, "feats.json")
            with open(fp, "w", encoding="utf-8") as fh:
                json.dump(row["features"], fh)
            out = subprocess.run(
                [sys.executable, "-I", "-S", "-B", os.path.join(HERE, "homing_infer.py"),
                 "--features-json", fp, "--t", "8"],
                capture_output=True, text=True, timeout=60, check=True).stdout
        obj = json.loads(out)
        p8, _, _, _ = self.stdlib[row["run_id"]]
        self.assertLessEqual(abs(obj["p_fail_or_stall"] - p8), 1e-6)
        self.assertTrue(obj["advisory_only"])
        self.assertEqual(obj["n_steps"], 8)
        self.assertNotIn("/home/", out)

    def test_15_footer_strip_invariance(self):
        body = []
        for i in range(60):
            if i % 7 == 0:
                body.append('{"type":"assistant","tool_use":{"name":"run_shell_command"}} step %d' % i)
            else:
                body.append("worker log line %d: progress delta=%d bytes" % (i, i * 37))
        raw_body = ("\n".join(body) + "\n").encode("utf-8")
        raw_footer = raw_body + b"Command exited with code: 0\n"
        self.assertEqual(hi.extract_features(raw_body), hi.extract_features(raw_footer))
        raw_stall = raw_body + b"TIMEOUT(120s)\n"
        self.assertEqual(hi.extract_features(raw_body), hi.extract_features(raw_stall))

    # --- P1: SHA-pinned aligned re-derivation of ALL verdict test metrics -----
    def test_16_aligned_rederives_all_verdict_test_metrics(self):
        rows, meta, v = self.aligned, self.aligned_meta, self.verdict
        self.assertEqual(len(rows), meta["n"])
        self.assertEqual(len(rows), v["data_integrity"]["counts"]["test"])
        self.assertEqual(meta["horizons"], [4, 8, 12, 20])
        self.assertEqual(meta["models"], ["B0_heur", "B1_logreg", "B2_gru", "CX_homing"])
        self.assertEqual(meta["promoted"], {"arch": v["promoted"]["arch"], "seed": v["promoted"]["seed"]})
        y = [r["y"] for r in rows]
        ys = [r["y_stall"] for r in rows]
        self.assertEqual(sum(y), v["data_integrity"]["positives"]["test"])
        self.assertEqual(sum(ys), v["data_integrity"]["stall_test"])
        self.assertEqual(min(r["ts"] for r in rows), v["data_integrity"]["test_ts_min"])
        for name in meta["models"]:
            vt = v["test_table"][name]
            for k in meta["horizons"]:
                thr = meta["val_thr"][name][str(k)]
                ref = vt["t%d" % k]
                self.assertLessEqual(abs(thr - ref["thr"]), 1e-12, "%s t%d thr" % (name, k))
                got = _rederive([r[name][str(k)] for r in rows], y, thr)
                for key, val in got.items():
                    self.assertLessEqual(abs(val - ref[key]), 1e-4, "%s t%d %s" % (name, k, key))
            s20 = [r[name]["20"] for r in rows]
            s8 = [r[name]["8"] for r in rows]
            mask = [i for i, t in enumerate(ys) if t == 1]
            ss = vt["stall_slice"]
            self.assertEqual(len(mask), ss["n"])
            stall = {
                "recall_t20": sum(1 for i in mask if s20[i] >= meta["val_thr"][name]["20"]) / len(mask),
                "recall_t8": sum(1 for i in mask if s8[i] >= meta["val_thr"][name]["8"]) / len(mask),
                "mean_p_t20": sum(s20[i] for i in mask) / len(mask),
                "mean_p_t8": sum(s8[i] for i in mask) / len(mask),
                "stall_vs_rest_auroc_t20": auroc(s20, ys),
            }
            for key, val in stall.items():
                self.assertLessEqual(abs(val - ss[key]), 1e-4, "%s stall %s" % (name, key))
        for h, key in (("4", "auroc_t4"), ("8", "auroc_t8")):
            live = auroc([r["null_p" + h] for r in rows], y)
            self.assertLessEqual(abs(live - v["shuffled_null"][key]), 1e-4)


if __name__ == "__main__":
    check(sys.version_info >= (3, 9), "python >= 3.9 required")
    unittest.main(verbosity=2)
