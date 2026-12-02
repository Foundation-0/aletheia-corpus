#!/usr/bin/env python3
"""M4a steelman corpus verification suite (Track S254 / EXP-Q122).

Isolated-mode clean (python3 -I -B / -I -O -B / -I -B -W error), zero bare
asserts. Verifies strict group-disjoint splits (R5), schema validity, origin
separation of controlled contrasts, zero raw home paths / secrets, bit-identical
deterministic rebuilds, manifest consistency, test class coverage, and honest
B0_keyword headroom recomputed id-for-id from the exported JSONL.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import re
import unittest
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
BUILDER_PATH = os.path.join(HERE, "build_steelman_corpus.py")
SPEC = importlib.util.spec_from_file_location("m4a_builder", BUILDER_PATH)
B = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(B)

REQUIRED_KEYS = {"id", "claim_text", "evidence_excerpt", "l2_label", "l5_label",
                 "group_id", "origin", "source", "contrast_of", "contrast_kind", "split"}


def serialize(rows: list[dict]) -> bytes:
    return ("\n".join(json.dumps(r, sort_keys=True, ensure_ascii=True)
                      for r in rows) + "\n").encode("utf-8")


class SteelmanCorpusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        # The corpus of record is the FROZEN export + dataset_manifest.json pinned by
        # STAGE_M4_VERDICT.json. build() mines the shared ledgers live, and other tracks
        # append to AUDIT_LOG.md / frontier_portals.md after freeze, so a live rebuild
        # legitimately drifts from the snapshot. Integrity checks therefore anchor to the
        # frozen artifacts; live rebuilds are only checked for self-determinism.
        cls.rows, cls.manifest = B.build()
        cls.export_path = os.path.join(B.default_export_dir(), "steelman_corpus.jsonl")
        with open(cls.export_path, "r", encoding="utf-8") as fh:
            cls.exported = [json.loads(line) for line in fh if line.strip()]
        with open(os.path.join(HERE, "dataset_manifest.json"), "r", encoding="utf-8") as fh:
            cls.disk_manifest = json.load(fh)
        with open(os.path.join(HERE, "STAGE_M4_VERDICT.json"), "r", encoding="utf-8") as fh:
            cls.verdict = json.load(fh)
        cls.by_split = {s: [r for r in cls.rows if r["split"] == s] for s in B.SPLITS}
        cls.frozen_by_split = {s: [r for r in cls.exported if r["split"] == s] for s in B.SPLITS}

    def test_01_schema_validity(self) -> None:
        for r in self.rows:
            self.assertEqual(set(r), REQUIRED_KEYS, r["id"])
            self.assertIn(r["l2_label"], B.L2_CLASSES)
            self.assertIn(r["l5_label"], B.L5_CLASSES)
            self.assertIn(r["split"], B.SPLITS)
            self.assertIn(r["origin"], B.ORIGINS)
            self.assertGreaterEqual(len(r["claim_text"]), 20)
            self.assertGreaterEqual(len(r["evidence_excerpt"]), 20)
            self.assertTrue(r["id"].startswith("m4a-"))
            if r["origin"] == "real_expedition":
                self.assertIsNone(r["contrast_of"])
                self.assertIsNone(r["contrast_kind"])
            else:
                self.assertIn(r["contrast_kind"], ("inflation", "smuggling"))

    def test_02_strict_group_disjointness(self) -> None:
        groups = {s: {r["group_id"] for r in self.by_split[s]} for s in B.SPLITS}
        for a in B.SPLITS:
            for b in B.SPLITS:
                if a < b:
                    self.assertFalse(groups[a] & groups[b], f"leak {a}/{b}")
        for r in self.rows:
            self.assertEqual(self.manifest["group_split"][r["group_id"]], r["split"])
        self.assertEqual(sum(len(g) for g in groups.values()), self.manifest["n_groups"])

    def test_03_split_ratios(self) -> None:
        n = len(self.rows)
        for s in B.SPLITS:
            frac = len(self.by_split[s]) / n
            self.assertAlmostEqual(frac, B.SPLIT_TARGETS[s], delta=0.03)
            self.assertGreater(len(self.by_split[s]), 0)

    def test_04_origin_separation_and_contrast_pairing(self) -> None:
        real = {r["id"]: r for r in self.rows if r["origin"] == "real_expedition"}
        contrasts = [r for r in self.rows if r["origin"] == "controlled_contrast"]
        self.assertGreater(len(contrasts), 100)
        self.assertEqual(dict(Counter(r["origin"] for r in self.rows)),
                         self.manifest["origin_counts"])
        for c in contrasts:
            src = real.get(c["contrast_of"])
            self.assertIsNotNone(src, c["id"])
            self.assertEqual(c["group_id"], src["group_id"])
            self.assertEqual(c["split"], src["split"])
            self.assertEqual(c["l2_label"], src["l2_label"])
            self.assertEqual(c["claim_text"], src["claim_text"])
            self.assertEqual(src["l5_label"], "L5_SCOPE_HONEST")
            expected = ("L5_SCOPE_INFLATION" if c["contrast_kind"] == "inflation"
                        else "L5_VOCAB_SMUGGLING")
            self.assertEqual(c["l5_label"], expected)
            self.assertNotEqual(c["evidence_excerpt"], src["evidence_excerpt"])

    def test_05_zero_raw_home_paths_and_secrets(self) -> None:
        blob = serialize(self.rows).decode("utf-8") + json.dumps(self.manifest, sort_keys=True)
        self.assertNotIn("/home/", blob)
        for rx in B.SECRET_RES:
            self.assertIsNone(rx.search(blob), rx.pattern)

    def test_06_bit_identical_deterministic_rebuild(self) -> None:
        rows2, manifest2 = B.build()
        self.assertEqual(serialize(rows2), serialize(self.rows))
        self.assertEqual(manifest2, self.manifest)
        # Frozen export of record is pinned by the frozen manifest and the stage verdict.
        with open(self.export_path, "rb") as fh:
            export_bytes = fh.read()
        self.assertEqual(export_bytes, serialize(self.exported))
        self.assertEqual(hashlib.sha256(export_bytes).hexdigest(),
                         self.disk_manifest["corpus_sha256"])
        self.assertEqual(self.disk_manifest["corpus_sha256"], self.verdict["corpus_sha256"])

    def test_07_manifest_consistency(self) -> None:
        m = self.disk_manifest
        rows = self.exported
        by_split = self.frozen_by_split
        self.assertEqual(m["n_total"], len(rows))
        self.assertEqual(m["split_counts"], {s: len(by_split[s]) for s in B.SPLITS})
        self.assertEqual(m["head1_class_counts"], dict(sorted(Counter(
            r["l2_label"] for r in rows).items())))
        self.assertEqual(m["head2_class_counts"], dict(sorted(Counter(
            r["l5_label"] for r in rows).items())))
        with open(self.export_path, "rb") as fh:
            self.assertEqual(m["corpus_sha256"], hashlib.sha256(fh.read()).hexdigest())
        self.assertEqual(m["export_relpath"],
                         "hf-releases/aletheia-micromodels/m4-steelman-lens/data/steelman_corpus.jsonl")

    def test_08_test_class_coverage(self) -> None:
        test_real = [r for r in self.by_split["test"] if r["origin"] == "real_expedition"]
        for head, classes in (("l2_label", B.L2_CLASSES), ("l5_label", B.L5_CLASSES)):
            for cls in classes:
                self.assertTrue(any(r[head] == cls for r in self.by_split["test"]), cls)
                self.assertTrue(any(r[head] == cls for r in test_real), cls + " real-only")

    def test_09_b0_headroom_recomputed_from_export(self) -> None:
        exported_test = [r for r in self.exported if r["split"] == "test"]
        slices = {"test_overall": exported_test,
                  "test_real_expedition": [r for r in exported_test
                                           if r["origin"] == "real_expedition"]}
        for name, rs in slices.items():
            for head, classes in (("l2", B.L2_CLASSES), ("l5", B.L5_CLASSES)):
                preds, labels = [], []
                for r in rs:
                    scores = B.b0_scores(r["claim_text"] + " " + r["evidence_excerpt"], classes)
                    preds.append(classes[max(range(len(classes)), key=lambda k: (scores[k], -k))])
                    labels.append(r[head + "_label"])
                f1s = []
                for cls in classes:
                    tp = sum(1 for p, y in zip(preds, labels) if p == cls and y == cls)
                    fp = sum(1 for p, y in zip(preds, labels) if p != cls and y == cls)
                    fn = sum(1 for p, y in zip(preds, labels) if p == cls and y != cls)
                    prec = tp / (tp + fp) if tp + fp else 0.0
                    rec = tp / (tp + fn) if tp + fn else 0.0
                    f1s.append(2 * prec * rec / (prec + rec) if prec + rec else 0.0)
                macro = round(sum(f1s) / len(f1s), 4)
                recorded = self.disk_manifest["naive_keyword_baseline_test"][name][head]["macro_f1"]
                self.assertEqual(macro, recorded)
                self.assertLess(macro, 0.95, f"no headroom for {name}/{head}")
                self.assertGreater(macro, 0.0)

    def test_10_dedup(self) -> None:
        ids = [r["id"] for r in self.rows]
        self.assertEqual(len(ids), len(set(ids)))
        content = [(r["claim_text"], r["evidence_excerpt"]) for r in self.rows]
        self.assertEqual(len(content), len(set(content)))
        seen: dict[tuple[str, str], str] = {}
        for r in self.rows:
            key = (r["claim_text"], r["evidence_excerpt"])
            if key in seen:
                self.assertEqual(seen[key], r["split"], "content overlap across splits")
            seen[key] = r["split"]

    def test_11_zero_bare_asserts(self) -> None:
        rx = re.compile(r"^\s*assert\b")
        for path in (BUILDER_PATH, os.path.abspath(__file__)):
            with open(path, "r", encoding="utf-8") as fh:
                hits = [i for i, line in enumerate(fh, 1) if rx.match(line)]
            self.assertEqual(hits, [], path)

    def test_12_contrast_perturbation_content(self) -> None:
        for r in self.rows:
            if r["contrast_kind"] == "inflation":
                self.assertTrue(any(t.strip() in r["evidence_excerpt"]
                                    for t in B.INFLATION_TEMPLATES))
                self.assertIsNone(re.search(r"\bN[012]\b", r["evidence_excerpt"]))
            elif r["contrast_kind"] == "smuggling":
                self.assertTrue(any(t.strip() in r["evidence_excerpt"]
                                    for t in B.SMUGGLING_TEMPLATES))

    def test_13_weights_zero_in_track(self) -> None:
        for name in os.listdir(HERE):
            self.assertFalse(name.endswith((".pt", ".bin", ".so", ".safetensors", ".onnx",
                                            ".gguf", ".npz")), name)

    def test_14_export_matches_frozen_manifest(self) -> None:
        self.assertTrue(os.path.isfile(self.export_path))
        self.assertEqual(len(self.exported), self.disk_manifest["n_total"])
        self.assertEqual(hashlib.sha256(serialize(self.exported)).hexdigest(),
                         self.disk_manifest["corpus_sha256"])
        self.assertEqual(self.disk_manifest["corpus_sha256"], self.verdict["corpus_sha256"])
        self.assertEqual(self.verdict["n_total"], len(self.exported))


if __name__ == "__main__":
    unittest.main(verbosity=2)
