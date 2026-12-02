#!/usr/bin/env python3
"""M3b v2 verification suite for aletheia-operator-fingerprint (Track S254 / EXP-Q122).

Re-derives EVERY STAGE_M3_VERDICT.json metric from the ID-aligned prediction files
(<= 1e-4), checks FP32<->INT8 parity, R5 shuffled-label null collapse, 1-byte corrupted
checkpoint fail-closed, live operator_infer.py CLI smoke, SHA256SUMS, latency, and
WEIGHTS=0/ELF=0 in the track dir. Zero bare asserts (unittest assertions only).
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch

import train_operator_v2 as t2

HERE = os.path.dirname(os.path.abspath(__file__))


def read_jsonl(path):
    return [json.loads(l) for l in t2.safe_read(path).decode("utf-8").splitlines() if l.strip()]


class M3bVerification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.verdict = json.loads(t2.safe_read(os.path.join(HERE, "STAGE_M3_VERDICT.json")).decode("utf-8"))
        cls.test_rows = read_jsonl(os.path.join(t2.REL, "test_predictions_aligned.jsonl"))
        cls.val_rows = read_jsonl(os.path.join(t2.REL, "val_predictions_aligned.jsonl"))
        cls.pairs = [r for r in cls.test_rows if r["row_type"] == "pair"]
        cls.ret = [r for r in cls.test_rows if r["row_type"] == "retrieval"]
        cls.y = np.array([r["y_true"] for r in cls.pairs])
        cls.pt = np.array([r["pair_type"] for r in cls.pairs])
        cls.jac = np.array([r["lexical_jaccard"] for r in cls.pairs])
        cls.hard = ((cls.pt == "cross_domain_bridge") & (cls.y == 1)) | (cls.pt == "hard_smuggling_neg")
        cls.b8 = t2.load_bundle(int8=True)
        cls.b32 = t2.load_bundle(int8=False)
        cls.data = t2.load_data()

    def cos(self, key):
        return np.array([r[key] for r in self.pairs])

    def test_01_schema_and_splits(self):
        self.assertTrue(self.verdict["schema"].startswith("m3-operator-fingerprint-stage-m3b"))
        ds = self.verdict["dataset"]
        self.assertEqual(ds["pair_splits"], {"train": 1593, "val": 322, "test": 464})
        self.assertEqual(ds["anchor_splits"], {"train": 460, "val": 111, "test": 147})
        self.assertEqual(ds["n_unique_text_anchors"], 718)
        self.assertEqual(len(self.pairs), 464)
        self.assertEqual(ds["corpus_sha256"], t2.sha256(t2.safe_read(t2.DATA)))

    def test_02_id_alignment(self):
        te = [i for i in range(len(self.data["ids"])) if self.data["psplit"][i] == "test"]
        self.assertEqual([r["pair_id"] for r in self.pairs], [self.data["ids"][i] for i in te])
        self.assertEqual([r["y_true"] for r in self.pairs], [int(self.data["y"][i]) for i in te])
        self.assertEqual([r["pair_type"] for r in self.pairs], [self.data["pt"][i] for i in te])

    def test_03_overall_metrics_all_models(self):
        cols = {"B0_bm25_tfidf": "cos_b0", "B1_linear_siamese": "cos_b1",
                "B2_domain_adv_mlp": "cos_b2", "M3_operator_fingerprint": "cos_m3"}
        for name, col in cols.items():
            blk = self.verdict["models"][name]
            blk = blk["seeds"][str(blk["promoted_seed"])] if "seeds" in blk else blk
            v = blk["test"]
            s = self.cos(col)
            self.assertAlmostEqual(v["overall_auroc"], t2.auroc(self.y, s), delta=1e-4, msg=name)
            self.assertAlmostEqual(v["overall_pr_auc"], t2.pr_auc(self.y, s), delta=1e-4, msg=name)
            self.assertAlmostEqual(v["hard_auroc"], t2.auroc(self.y[self.hard], s[self.hard]),
                                   delta=1e-4, msg=name)
            self.assertAlmostEqual(v["hard_f1_at_0p5"], t2.f1_at(self.y[self.hard], s[self.hard], 0.5),
                                   delta=1e-4, msg=name)
            neg = self.y == 0
            self.assertAlmostEqual(v["neg_pearson_r"],
                                   float(np.corrcoef(s[neg], self.jac[neg])[0, 1]), delta=1e-4, msg=name)
        v = self.verdict["promoted"]["test"]
        s = self.cos("cos_sim")
        self.assertAlmostEqual(v["overall_auroc"], t2.auroc(self.y, s), delta=1e-4, msg="promoted")
        self.assertAlmostEqual(v["overall_pr_auc"], t2.pr_auc(self.y, s), delta=1e-4, msg="promoted")
        self.assertAlmostEqual(v["hard_auroc"], t2.auroc(self.y[self.hard], s[self.hard]),
                               delta=1e-4, msg="promoted")
        self.assertAlmostEqual(v["hard_f1_at_0p5"], t2.f1_at(self.y[self.hard], s[self.hard], 0.5),
                               delta=1e-4, msg="promoted")
        neg = self.y == 0
        self.assertAlmostEqual(v["neg_pearson_r"],
                               float(np.corrcoef(s[neg], self.jac[neg])[0, 1]), delta=1e-4, msg="promoted")

    def test_04_hard_slice_counts(self):
        v = self.verdict["promoted"]["test"]
        self.assertEqual(v["n_hard_pos"], int(((self.pt == "cross_domain_bridge") & (self.y == 1)).sum()))
        self.assertEqual(v["n_hard_neg"], int((self.pt == "hard_smuggling_neg").sum()))
        self.assertEqual(v["n_pairs"], 464)

    def test_05_threshold_rederivation_and_f1(self):
        vy = np.array([r["y_true"] for r in self.val_rows])
        vpt = np.array([r["pair_type"] for r in self.val_rows])
        vs = np.array([r["cos_sim"] for r in self.val_rows])
        hv = ((vpt == "cross_domain_bridge") & (vy == 1)) | (vpt == "hard_smuggling_neg")
        f1, thr = t2.best_f1(vy[hv], vs[hv])
        prom = self.verdict["promoted"]
        self.assertAlmostEqual(thr, prom["hard_f1_threshold"], delta=1e-9)
        self.assertAlmostEqual(f1, prom["hard_f1_best_val_threshold"], delta=1e-4)
        s = self.cos("cos_sim")
        self.assertAlmostEqual(prom["hard_f1_at_threshold_test"],
                               t2.f1_at(self.y[self.hard], s[self.hard], thr), delta=1e-4)

    def test_06_retrieval_rederivation(self):
        r1, r5, mrr = [], [], []
        for row in self.ret:
            rel = set(row["relevant"])
            ranked = [e["anchor_id"] for e in row["ranked"]]
            self.assertNotIn(row["query_id"], ranked)
            hits = [i + 1 for i, a in enumerate(ranked) if a in rel]
            self.assertTrue(hits)
            r1.append(float(ranked[0] in rel))
            r5.append(float(any(a in rel for a in ranked[:5])))
            mrr.append(1.0 / hits[0])
        ret = self.verdict["retrieval"]
        self.assertEqual(ret["n_queries"], len(self.ret))
        self.assertEqual(ret["gallery_size"], 147)
        self.assertAlmostEqual(ret["recall_at_1"], float(np.mean(r1)), delta=1e-4)
        self.assertAlmostEqual(ret["recall_at_5"], float(np.mean(r5)), delta=1e-4)
        self.assertAlmostEqual(ret["mrr"], float(np.mean(mrr)), delta=1e-4)

    def test_07_r5_null_collapse(self):
        s = self.cos("cos_r5")
        hard = t2.auroc(self.y[self.hard], s[self.hard])
        r5 = self.verdict["r5_shuffled_null"]
        self.assertAlmostEqual(r5["hard_auroc"], hard, delta=1e-4)
        self.assertAlmostEqual(r5["overall_auroc"], t2.auroc(self.y, s), delta=1e-4)
        self.assertLessEqual(abs(hard - 0.5), 0.12)

    def test_08_fp32_int8_parity(self):
        texts = self.data["texts"]
        tai = np.flatnonzero(self.data["asplit"] == "test")
        sub = [texts[i] for i in tai]
        z8, _ = t2.embed_texts(self.b8, sub)
        z32, _ = t2.embed_texts(self.b32, sub)
        ia = np.array([list(tai).index(self.data["ia"][i]) for i in range(len(self.data["ids"]))
                       if self.data["psplit"][i] == "test"])
        ib = np.array([list(tai).index(self.data["ib"][i]) for i in range(len(self.data["ids"]))
                       if self.data["psplit"][i] == "test"])
        c8 = (z8[ia] * z8[ib]).sum(1)
        c32 = (z32[ia] * z32[ib]).sum(1)
        err = float(np.max(np.abs(c8 - c32)))
        self.assertLessEqual(err, 0.03)
        self.assertAlmostEqual(err, self.verdict["promoted"]["fp32_int8_max_abs_err"], delta=1e-4)
        self.assertLessEqual(float(np.max(np.abs(c8 - self.cos("cos_sim")))), 1e-4)

    def test_09_corrupted_checkpoint_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            man = json.loads(t2.safe_read(os.path.join(t2.REL, "model_manifest.json")).decode("utf-8"))
            raw = bytearray(t2.safe_read(os.path.join(t2.REL, man["int8_file"])))
            raw[len(raw) // 2] ^= 0xFF
            with open(os.path.join(tmp, man["int8_file"]), "wb") as fh:
                fh.write(bytes(raw))
            with open(os.path.join(tmp, "model_manifest.json"), "w") as fh:
                json.dump(man, fh)
            with self.assertRaises(RuntimeError):
                t2.load_bundle(tmp, int8=True)

    def test_10_sha256sums(self):
        lines = t2.safe_read(os.path.join(t2.REL, "SHA256SUMS")).decode("utf-8").splitlines()
        names = set()
        for line in lines:
            digest, name = line.split("  ", 1)
            names.add(name)
            self.assertEqual(digest, t2.sha256(t2.safe_read(os.path.join(t2.REL, name))), name)
        for req in ("model_manifest.json", "config.json", "m3_operator_fingerprint_int8.pt",
                    "m3_operator_fingerprint_fp32.pt", "test_predictions_aligned.jsonl",
                    "val_predictions_aligned.jsonl"):
            self.assertIn(req, names)
        man = json.loads(t2.safe_read(os.path.join(t2.REL, "model_manifest.json")).decode("utf-8"))
        self.assertEqual(man["int8_sha256"], self.b8["sha"])

    def test_11_cli_pair_smoke(self):
        row = self.pairs[0]
        i = self.data["ids"].index(row["pair_id"])
        p = self.data["pairs"][i]
        out = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "operator_infer.py"),
                              "--text-a", p["text_a"], "--text-b", p["text_b"]],
                             capture_output=True, text=True, timeout=120,
                             env={**os.environ, "CUDA_VISIBLE_DEVICES": ""})
        self.assertEqual(out.returncode, 0, out.stderr)
        res = json.loads(out.stdout)
        self.assertAlmostEqual(res["cosine_sim"], row["cos_sim"], delta=1e-4)
        self.assertTrue(res["advisory_only"])
        self.assertIn(res["bridge_verdict"], ("EXACT_BRIDGE", "SMUGGLING_SUSPECT", "UNRELATED", "UNCERTAIN"))
        self.assertEqual(res["model_sha256"], self.b8["sha"])
        self.assertGreater(res["latency_ms"], 0.0)

    def test_12_cli_query_and_self_test(self):
        out = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "operator_infer.py"),
                              "--self-test"], capture_output=True, text=True, timeout=120,
                             env={**os.environ, "CUDA_VISIBLE_DEVICES": ""})
        self.assertEqual(out.returncode, 0, out.stderr)
        st = json.loads(out.stdout)
        self.assertEqual(st["status"], "ready")
        self.assertEqual(st["arch"], self.verdict["promoted"]["arch"])
        q = self.data["pairs"][0]["text_a"]
        out = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "operator_infer.py"),
                              "--query", q, "--topk", "5"], capture_output=True, text=True, timeout=120,
                             env={**os.environ, "CUDA_VISIBLE_DEVICES": ""})
        self.assertEqual(out.returncode, 0, out.stderr)
        res = json.loads(out.stdout)
        self.assertEqual(len(res["topk"]), 5)
        self.assertEqual(res["topk"][0]["rank"], 1)

    def test_13_latency_and_size(self):
        prom = self.verdict["promoted"]
        self.assertLessEqual(prom["latency_p99_ms"], 5.0)
        self.assertLessEqual(prom["int8_mib"], 2.0)
        self.assertLessEqual(os.path.getsize(os.path.join(t2.REL, "m3_operator_fingerprint_int8.pt")),
                             2 * 1048576)
        lat = []
        import time
        for p in self.data["pairs"][:60]:
            t0 = time.perf_counter()
            za, _ = t2.embed_texts(self.b8, [p["text_a"]])
            zb, _ = t2.embed_texts(self.b8, [p["text_b"]])
            float(np.dot(za[0], zb[0]))
            lat.append((time.perf_counter() - t0) * 1000.0)
        self.assertLessEqual(float(np.percentile(lat, 99)), 5.0)

    def test_14_weights_and_elf_absent_in_track(self):
        for name in os.listdir(HERE):
            self.assertFalse(name.endswith((".pt", ".bin", ".so", ".onnx", ".npy", ".pth")), name)

    def test_15_kg_gates_consistent(self):
        kg = self.verdict["kg_gates"]
        prom = self.verdict["promoted"]
        pt = prom["test"]
        b0t = self.verdict["models"]["B0_bm25_tfidf"]["test"]
        self.assertEqual(kg["KG-1"]["pass"], bool(pt["overall_auroc"] > b0t["overall_auroc"] + 0.05
                                                  and pt["hard_auroc"] > b0t["hard_auroc"] + 0.20))
        b1h = self.verdict["models"]["B1_linear_siamese"]["test"]["hard_auroc"]
        b2h = self.verdict["models"]["B2_domain_adv_mlp"]["test"]["hard_auroc"]
        m3 = self.verdict["models"]["M3_operator_fingerprint"]
        m3h = m3["seeds"][str(m3["promoted_seed"])]["test"]["hard_auroc"]
        self.assertEqual(kg["KG-2"]["pass"], bool(pt["hard_auroc"] >= 0.55
                                                  and pt["hard_auroc"] >= max(b1h, b2h, m3h) - 0.01))
        r5 = self.verdict["r5_shuffled_null"]
        self.assertEqual(kg["KG-3"]["pass"], bool(abs(r5["hard_auroc"] - 0.5) <= 0.12
                                                  and prom["fp32_int8_max_abs_err"] <= 0.03
                                                  and prom["latency_p99_ms"] <= 5.0
                                                  and prom["int8_mib"] <= 2.0))

    def test_16_val_winner_promotion(self):
        sel = self.verdict["promoted"]["val_selection"]["scores"]
        winner = self.verdict["promoted"]["name"]
        self.assertEqual(winner, max(sel, key=lambda k: sel[k]["val_score"]))
        for name, blk in sel.items():
            self.assertAlmostEqual(blk["val_score"], blk["val_auroc"] + blk["val_hard_auroc"],
                                   delta=1e-9, msg=name)
        self.assertEqual(self.verdict["promoted"]["seed"], sel[winner]["seed"])
        self.assertEqual(self.verdict["export_sha256"]["arch"], self.verdict["promoted"]["arch"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
