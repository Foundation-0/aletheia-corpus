"""Independent KG-3 verifier for aletheia-steelman-lens (0 bare asserts).

Re-derives EVERY STAGE_M4_VERDICT.json metric from test_predictions_aligned.jsonl with an
independent metric implementation (<=1e-4), checks the R5 shuffled null, corrupted-SHA
fail-closed CLI, live CLI, SHA256SUMS, train-only TF-IDF fit, INT8 parity, and WEIGHTS=0.
"""
from __future__ import annotations

import json
import math
import subprocess
import sys
import tempfile
import time
import unittest
from collections import Counter
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import steelman_infer as SI  # noqa: E402

TRACK = Path(__file__).resolve().parent
REL = SI.release_dir()
MODELS = ["B0_keyword", "B1_tfidf_linear", "B2_concat_mlp", "M4_steelman_lens", "R5_shuffled_null"]
WEIGHT_EXT = {".pt", ".bin", ".so", ".onnx", ".safetensors", ".elf", ".pth", ".ckpt"}


def f1_macro(yt, yp, n=3):
    out = []
    for c in range(n):
        tp = sum(1 for a, b in zip(yt, yp) if a == c and b == c)
        fp = sum(1 for a, b in zip(yt, yp) if a != c and b == c)
        fn = sum(1 for a, b in zip(yt, yp) if a == c and b != c)
        prec = tp / (tp + fp) if tp + fp else 0.0
        rec = tp / (tp + fn) if tp + fn else 0.0
        out.append(2 * prec * rec / (prec + rec) if prec + rec else 0.0)
    return sum(out) / n


def auroc_macro(yt, probs, n=3):
    aucs = []
    for c in range(n):
        pos = [probs[i][c] for i in range(len(yt)) if yt[i] == c]
        neg = sorted(probs[i][c] for i in range(len(yt)) if yt[i] != c)
        if not pos or not neg:
            continue
        import bisect
        s = 0.0
        for p in pos:
            lo = bisect.bisect_left(neg, p)
            hi = bisect.bisect_right(neg, p)
            s += lo + 0.5 * (hi - lo)
        aucs.append(s / (len(pos) * len(neg)))
    return sum(aucs) / len(aucs) if aucs else 0.0


class SteelmanLens(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [json.loads(x) for x in SI.corpus_path().read_text().splitlines() if x.strip()]
        cls.verdict = json.loads((TRACK / "STAGE_M4_VERDICT.json").read_text())
        cls.preds = [json.loads(x) for x in (REL / "test_predictions_aligned.jsonl").read_text().splitlines() if x.strip()]
        cls.ckpt = REL / "m4_steelman_lens_int8.pt"
        cls.model, cls.feat, cls.meta = SI.load_int8(cls.ckpt)
        cls.test_rows = [r for r in cls.rows if r["split"] == "test"]
        cls.origin = np.array([p["origin"] for p in cls.preds])
        cls.y2 = np.array([p["l2_true"] for p in cls.preds])
        cls.y5 = np.array([p["l5_true"] for p in cls.preds])
        cls.real = cls.origin == "real_expedition"
        cls.all = np.ones(len(cls.preds), dtype=bool)

    def _arr(self, name):
        d2 = np.array([p["models"][name]["l2_pred"] for p in self.preds])
        d5 = np.array([p["models"][name]["l5_pred"] for p in self.preds])
        p2 = [p["models"][name]["l2_probs"] for p in self.preds]
        p5 = [p["models"][name]["l5_probs"] for p in self.preds]
        return d2, d5, p2, p5

    def _rederive(self, name, mask):
        d2, d5, p2, p5 = self._arr(name)
        yt2, yt5 = self.y2[mask], self.y5[mask]
        return {"l2": {"macro_f1": f1_macro(yt2, d2[mask]), "macro_auroc": auroc_macro(yt2, [p2[i] for i in np.where(mask)[0]])},
                "l5": {"macro_f1": f1_macro(yt5, d5[mask]), "macro_auroc": auroc_macro(yt5, [p5[i] for i in np.where(mask)[0]])}}

    def test_01_corpus_integrity(self):
        self.assertEqual(len(self.rows), 2943)
        sp = Counter(r["split"] for r in self.rows)
        self.assertEqual((sp["train"], sp["val"], sp["test"]), (1913, 441, 589))
        oc = Counter(r["origin"] for r in self.rows)
        self.assertEqual((oc["real_expedition"], oc["controlled_contrast"]), (2683, 260))
        g2s = {}
        for r in self.rows:
            g2s.setdefault(r["group_id"], set()).add(r["split"])
        self.assertEqual(len(g2s), 1422)
        self.assertTrue(all(len(v) == 1 for v in g2s.values()), "groups must be split-disjoint")

    def test_02_predictions_aligned(self):
        self.assertEqual(len(self.preds), 589)
        ids = [p["id"] for p in self.preds]
        self.assertEqual(len(set(ids)), 589)
        self.assertEqual(set(ids), {r["id"] for r in self.test_rows})
        for p in self.preds:
            self.assertEqual(set(p["models"]), set(MODELS))

    def test_03_metric_rederivation(self):
        for name in MODELS:
            for sl, mask in (("real_expedition", self.real), ("overall", self.all)):
                got = self._rederive(name, mask)
                exp = self.verdict["models"][name]["test"][sl]
                for head in ("l2", "l5"):
                    for met in ("macro_f1", "macro_auroc"):
                        self.assertAlmostEqual(got[head][met], exp[head][met], delta=1e-4,
                                               msg=f"{name}/{sl}/{head}/{met}")

    def test_04_null_near_chance(self):
        got = self._rederive("R5_shuffled_null", self.all)
        self.assertLessEqual(got["l2"]["macro_f1"], 0.45)
        self.assertLessEqual(got["l5"]["macro_f1"], 0.45)
        self.assertTrue(self.verdict["r5_null"]["near_chance"])
        m4 = self._rederive("M4_steelman_lens", self.all)
        self.assertGreater(m4["l2"]["macro_f1"] - got["l2"]["macro_f1"], 0.15)
        self.assertGreater(m4["l5"]["macro_f1"] - got["l5"]["macro_f1"], 0.15)

    def test_05_sha256sums(self):
        sums = SI.load_sums(REL / "SHA256SUMS")
        self.assertGreaterEqual(len(sums), 3)
        for name, h in sums.items():
            f = REL / name
            self.assertTrue(f.is_file(), name)
            self.assertEqual(SI.sha256_file(f), h, name)

    def test_06_weights_zero_in_expedition(self):
        bad = [p for p in TRACK.rglob("*") if p.suffix.lower() in WEIGHT_EXT]
        self.assertEqual(bad, [], f"weight/ELF files in expedition: {bad}")
        self.assertEqual(self.verdict["kg"]["KG2"]["weights_in_expedition"], 0)

    def test_07_int8_live_parity(self):
        T = self.feat.transform(self.test_rows)
        idx = np.arange(len(self.test_rows))
        q2, q5, qp2, qp5, _ = SI.evaluate(self.model, "M4", T, idx)
        d2, d5, p2, p5 = self._arr("M4_steelman_lens")
        agree = float(np.mean((q2 == d2) & (q5 == d5)))
        err = float(max(np.abs(qp2 - np.array(p2)).max(), np.abs(qp5 - np.array(p5)).max()))
        self.assertGreaterEqual(agree, 0.98)
        self.assertLessEqual(err, 0.03)
        self.assertAlmostEqual(agree, self.verdict["int8"]["agreement"], delta=1e-3)
        self.assertAlmostEqual(err, self.verdict["int8"]["max_abs_err"], delta=1e-3)

    def test_08_train_only_tfidf_fit(self):
        train = [r for r in self.rows if r["split"] == "train"]
        df = Counter()
        for r in train:
            df.update(set(SI.tokenize(r["claim_text"])) | set(SI.tokenize(r["evidence_excerpt"])))
        vocab = sorted(df, key=lambda w: (-df[w], w))[:2048]
        n = len(train)
        idf = np.array([math.log((1 + n) / (1 + df[w])) + 1 for w in vocab], dtype=np.float32)
        self.assertEqual(self.feat.vocab, vocab)
        self.assertTrue(np.allclose(self.feat.idf, idf, atol=1e-5))
        self.assertTrue(self.meta["train_only_fit"])

    def test_09_params_and_size(self):
        pm = self.verdict["params"]["M4_steelman_lens"]
        self.assertTrue(500_000 <= pm <= 2_000_000, pm)
        self.assertTrue(150_000 <= self.verdict["params"]["B2_concat_mlp"] <= 250_000)
        mib = self.verdict["int8"]["mib"]
        self.assertLessEqual(mib, 22.0)
        self.assertLessEqual(mib, 4.0)
        self.assertEqual(self.verdict["device"], "cpu")

    def test_10_latency(self):
        self.assertLessEqual(self.verdict["int8"]["p99_ms"], 15.0)
        lat = []
        for i in range(60):
            r = self.test_rows[i % len(self.test_rows)]
            ts = time.perf_counter()
            SI.predict_pair(self.model, self.feat, r["claim_text"], r["evidence_excerpt"])
            lat.append((time.perf_counter() - ts) * 1000)
        self.assertLessEqual(float(np.percentile(lat, 99)), 15.0)

    def test_11_cli_live(self):
        r = self.test_rows[0]
        cp = subprocess.run([sys.executable, "-I", "-B", str(TRACK / "steelman_infer.py"),
                             "--claim", r["claim_text"], "--evidence", r["evidence_excerpt"]],
                            capture_output=True, text=True)
        self.assertEqual(cp.returncode, 0, cp.stderr)
        out = json.loads(cp.stdout)
        self.assertIn(out["l2"], SI.LABELS_L2)
        self.assertIn(out["l5"], SI.LABELS_L5)
        self.assertIn(out["abstain"], ("CONFIDENT", "UNCERTAIN"))

    def test_12_cli_corrupted_sha_fail_closed(self):
        with tempfile.TemporaryDirectory() as d:
            bad = Path(d) / "m4_steelman_lens_int8.pt"
            data = bytearray(self.ckpt.read_bytes())
            data[len(data) // 2] ^= 0xFF
            bad.write_bytes(bytes(data))
            sums = Path(d) / "SHA256SUMS"
            sums.write_text((REL / "SHA256SUMS").read_text())
            cp = subprocess.run([sys.executable, "-I", "-B", str(TRACK / "steelman_infer.py"),
                                 "--claim", "x", "--evidence", "y",
                                 "--checkpoint", str(bad), "--sums", str(sums)],
                                capture_output=True, text=True)
            self.assertEqual(cp.returncode, 2)
            self.assertIn("SHA256 mismatch", cp.stderr)

    def test_13_cli_missing_sums_fail_closed(self):
        cp = subprocess.run([sys.executable, "-I", "-B", str(TRACK / "steelman_infer.py"),
                             "--claim", "x", "--evidence", "y",
                             "--sums", str(REL / "NOPE_MISSING")],
                            capture_output=True, text=True)
        self.assertEqual(cp.returncode, 2)

    def test_14_abstention_calibration(self):
        ab = self.verdict["abstention"]
        self.assertTrue(0.0 <= ab["tau"] <= 1.0)
        cov = float(np.mean([p["abstain"]["flag"] == "CONFIDENT" for p in self.preds]))
        self.assertAlmostEqual(cov, ab["test_coverage_confident"], delta=1e-4)
        self.assertTrue(0.0 <= cov <= 1.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
