#!/usr/bin/env python3
"""M3a operator-fingerprint corpus quality + anti-leakage suite (Track S254 / EXP-Q122).

Zero bare asserts (R4 -I -O -B parity). Run:
  python3 -I -B test_build_operator_corpus.py
  python3 -I -O -B test_build_operator_corpus.py
  python3 -I -B -W error test_build_operator_corpus.py
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import build_operator_corpus as bmc

HERE = os.path.dirname(os.path.abspath(__file__))
MAN_PATH = os.path.join(HERE, "dataset_manifest.json")
CORPUS_PATH = os.path.join(bmc.export_dir(), "operator_pairs.jsonl")
FIELDS = {"id", "split", "pair_type", "label", "operator_class_a", "operator_class_b",
          "domain_a", "domain_b", "group_a", "group_b", "source_a", "source_b",
          "text_a", "text_b", "lexical_jaccard", "provenance"}


def load():
    with open(CORPUS_PATH, "r", encoding="utf-8") as fh:
        pairs = [json.loads(ln) for ln in fh if ln.strip()]
    with open(MAN_PATH, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    return pairs, manifest


class M3aCorpusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pairs, cls.man = load()

    def test_01_schema_fields_and_ids(self):
        ids = set()
        for p in self.pairs:
            self.assertTrue(FIELDS.issubset(p.keys()), f"missing fields in {p.get('id')}")
            self.assertNotIn(p["id"], ids, f"duplicate id {p['id']}")
            ids.add(p["id"])
            self.assertIn(p["split"], bmc.SPLITS)
            self.assertIn(p["pair_type"], bmc.PAIR_TYPES)
            self.assertIn(p["operator_class_a"], bmc.OP_CLASSES)
            self.assertIn(p["operator_class_b"], bmc.OP_CLASSES)
            self.assertTrue(p["text_a"].strip() and p["text_b"].strip())
            self.assertNotEqual(p["source_a"], p["source_b"])
        self.assertEqual(len(self.pairs), self.man["n_pairs"])

    def test_02_label_pair_type_semantics(self):
        for p in self.pairs:
            same_op = p["operator_class_a"] == p["operator_class_b"]
            same_dom = p["domain_a"] == p["domain_b"]
            if p["pair_type"] == "cross_domain_bridge":
                self.assertEqual(p["label"], 1)
                self.assertTrue(same_op, f"positive with different operator: {p['id']}")
                self.assertFalse(same_dom, f"positive within one domain: {p['id']}")
            elif p["pair_type"] == "hard_smuggling_neg":
                self.assertEqual(p["label"], 0)
                self.assertFalse(same_op, f"hard negative with same operator: {p['id']}")
            else:
                self.assertEqual(p["label"], 0)
                self.assertFalse(same_op)
                self.assertFalse(same_dom, f"easy negative within one domain: {p['id']}")

    def test_03_r5_group_disjointness(self):
        by_split = {s: set() for s in bmc.SPLITS}
        for p in self.pairs:
            by_split[p["split"]].update((p["group_a"], p["group_b"]))
            self.assertEqual(self.man["group_split"][p["group_a"]], p["split"])
            self.assertEqual(self.man["group_split"][p["group_b"]], p["split"])
        for a in bmc.SPLITS:
            for b in bmc.SPLITS:
                if a < b:
                    self.assertFalse(by_split[a] & by_split[b],
                                     f"R5 LEAK: group overlap {a}/{b}: {by_split[a] & by_split[b]}")

    def test_04_split_ratios_65_15_20(self):
        counts = Counter(self.man["group_split"].values())
        total = sum(counts.values())
        self.assertEqual(total, len(self.man["group_split"]))
        for split, lo, hi in (("train", 0.63, 0.67), ("val", 0.13, 0.17), ("test", 0.18, 0.22)):
            frac = counts[split] / total
            self.assertTrue(lo <= frac <= hi, f"{split} group fraction {frac:.4f} out of band")
        for s in bmc.SPLITS:
            self.assertEqual(counts[s], self.man["anchor_split_counts"][s])

    def test_05_hard_negatives_lexically_harder(self):
        for s in bmc.SPLITS + ("overall",):
            sel = self.pairs if s == "overall" else [p for p in self.pairs if p["split"] == s]
            pos = [p["lexical_jaccard"] for p in sel if p["pair_type"] == "cross_domain_bridge"]
            hard = [p["lexical_jaccard"] for p in sel if p["pair_type"] == "hard_smuggling_neg"]
            self.assertTrue(pos and hard)
            mean_pos, mean_hard = sum(pos) / len(pos), sum(hard) / len(hard)
            self.assertGreaterEqual(mean_hard, mean_pos,
                                    f"{s}: Law-5 hardness inverted ({mean_hard} < {mean_pos})")
            if s != "overall":
                self.assertEqual(round(mean_hard, 6), self.man["mean_lexical_jaccard"][s]["hard_smuggling_neg"])
                self.assertEqual(round(mean_pos, 6), self.man["mean_lexical_jaccard"][s]["cross_domain_bridge"])

    def test_06_jaccard_recomputed_from_text(self):
        for p in self.pairs:
            recomputed = round(bmc.jaccard(bmc.tokens(p["text_a"]), bmc.tokens(p["text_b"])), 6)
            self.assertEqual(recomputed, p["lexical_jaccard"], f"jaccard mismatch {p['id']}")

    def test_07_taxonomy_coverage(self):
        self.assertEqual(len(bmc.OP_CLASSES), 16)
        self.assertEqual(set(self.man["anchor_class_counts"]), set(bmc.OP_CLASSES))
        self.assertEqual(sum(self.man["anchor_class_counts"].values()), self.man["n_anchors"])
        for s in bmc.SPLITS:
            counts = self.man["pair_type_counts"][s]
            self.assertGreater(counts["cross_domain_bridge"], 0)
            self.assertGreater(counts["hard_smuggling_neg"], 0)
            self.assertGreater(counts["easy_neg"], 0)
        test_classes = {p["operator_class_a"] for p in self.pairs if p["split"] == "test"}
        self.assertGreaterEqual(len(test_classes), 8, "test split covers too few operator classes")

    def test_08_lexical_null_baseline_headroom(self):
        root = bmc.project_root()
        anchors = bmc.load_anchors(root)
        assign = bmc.split_groups(anchors)
        for a in anchors:
            a["split"] = assign[a["group"]]
        recomputed = bmc.lexical_baselines(anchors, self.pairs)
        for name in ("bm25", "tfidf"):
            rec = self.man["lexical_null_baseline_test"][name]
            self.assertLessEqual(rec["hard_slice_auroc"], bmc.HARD_AUROC_CEILING,
                                 f"{name}: no Law-5 headroom on hard slice")
            self.assertEqual(recomputed[name], rec, f"{name} baseline not reproducible")

    def test_09_deterministic_rebuild_in_memory(self):
        _, man1, bytes1 = bmc.build()
        _, man2, bytes2 = bmc.build()
        self.assertEqual(bytes1, bytes2, "corpus bytes differ across rebuilds")
        self.assertEqual(json.dumps(man1, sort_keys=True), json.dumps(man2, sort_keys=True))
        self.assertEqual(hashlib.sha256(bytes1).hexdigest(), self.man["corpus_sha256"])

    def test_10_deterministic_rebuild_subprocess(self):
        builder = os.path.join(HERE, "build_operator_corpus.py")
        env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
        hashes = []
        with tempfile.TemporaryDirectory() as tmp:
            for run in ("a", "b"):
                out = os.path.join(tmp, run)
                man = os.path.join(tmp, f"man_{run}.json")
                proc = subprocess.run(
                    [sys.executable, "-I", "-B", builder, "--export-dir", out, "--manifest-path", man],
                    capture_output=True, text=True, env=env, timeout=120)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                with open(os.path.join(out, "operator_pairs.jsonl"), "rb") as fh:
                    corpus_sha = hashlib.sha256(fh.read()).hexdigest()
                with open(man, "rb") as fh:
                    man_sha = hashlib.sha256(fh.read()).hexdigest()
                hashes.append((corpus_sha, man_sha))
        self.assertEqual(hashes[0], hashes[1], "subprocess rebuilds not bit-identical")
        with open(CORPUS_PATH, "rb") as fh:
            self.assertEqual(hashes[0][0], hashlib.sha256(fh.read()).hexdigest())
        with open(MAN_PATH, "rb") as fh:
            self.assertEqual(hashes[0][1], hashlib.sha256(fh.read()).hexdigest())

    def test_11_no_home_paths_or_secrets(self):
        for path in (CORPUS_PATH, MAN_PATH):
            with open(path, "r", encoding="utf-8") as fh:
                text = fh.read()
            self.assertNotIn("/home/", text, f"raw home path leaked in {os.path.basename(path)}")
            for rx in bmc.SECRET_RES:
                self.assertIsNone(rx.search(text), f"secret pattern leaked in {os.path.basename(path)}")

    def test_12_verify_only_parity(self):
        builder = os.path.join(HERE, "build_operator_corpus.py")
        env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
        proc = subprocess.run([sys.executable, "-I", "-B", builder, "--verify-only"],
                              capture_output=True, text=True, env=env, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("verify-only PASS", proc.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
