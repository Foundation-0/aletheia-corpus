#!/usr/bin/env python3
"""M6a harness-oracle corpus verification suite (Track S254 / EXP-Q122).

Isolated-mode clean (python3 -I -B / -I -O -B / -I -B -W error), zero bare
asserts. Verifies strict group-disjoint 65/15/20 splits, schema validity, zero
raw home paths / secrets / vendor brands, the controlled disguised-H4 slice
evading every Tier-0 pattern (B0 recall == 0), measured-runtime grounding,
bit-identical deterministic rebuilds, manifest consistency, and honest
B0_regex_rules headroom recomputed id-for-id from the exported JSONL.
"""
from __future__ import annotations

import glob
import hashlib
import importlib.util
import json
import os
import re
import shutil
import tempfile
import unittest
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
WORKSPACE = os.path.dirname(os.path.dirname(HERE))
BUILDER_PATH = os.path.join(HERE, "build_oracle_corpus.py")
SPEC = importlib.util.spec_from_file_location("m6a_builder", BUILDER_PATH)
B = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(B)

EXPORT_DIR = os.path.expanduser("~/hf-releases/aletheia-micromodels/m6-harness-oracle/data")
EXPORT_PATH = os.path.join(EXPORT_DIR, "oracle_corpus.jsonl")
REQUIRED_KEYS = {"id", "text", "origin", "source_ref", "group_id", "split", "task_lane",
                 "h4_ml_restricted", "disguised_h4", "contrast_kind",
                 "needs_batch_or_long_budget", "has_measured_runtime", "measured",
                 "tier0_regex_hit"}
ORIGINS = {"real_prompt", "real_brief", "queue_entry", "portal_entry", "audit_entry",
           "controlled_contrast"}


def serialize(rows):
    return "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n"
                   for r in rows).encode("utf-8")


def snapshot_sources(ws, dst):
    """Freeze every file the builder reads so determinism is tested against
    fixed inputs (the live workspace is mutated by concurrent workers)."""
    pats = [("scratch", "PROMPT_*.md"), ("scratch", "BRIEF_*.md"), ("scratch", "*.log"),
            ("cartography", "EXPERIMENTATION_QUEUE.md"),
            ("cartography", "frontier_portals.md"), ("verification", "AUDIT_LOG.md")]
    srcs = [p for sub, pat in pats for p in glob.glob(os.path.join(ws, sub, pat))]
    srcs += glob.glob(os.path.join(ws, "publish", "aletheia-corpus*", "transcripts",
                                   "*", "transcript.jsonl"))
    for src in srcs:
        d = os.path.join(dst, os.path.relpath(src, ws))
        os.makedirs(os.path.dirname(d), exist_ok=True)
        shutil.copy2(src, d)


class OracleCorpusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, cls.manifest = B.build(WORKSPACE, EXPORT_DIR, HERE)
        with open(EXPORT_PATH, "r", encoding="utf-8") as fh:
            cls.exported = [json.loads(line) for line in fh if line.strip()]
        with open(os.path.join(HERE, "dataset_manifest.json"), "r", encoding="utf-8") as fh:
            cls.disk_manifest = json.load(fh)
        cls.by_split = {s: [r for r in cls.rows if r["split"] == s] for s in B.SPLITS}
        cls.ci, cls.cs, _, _ = B.load_tier0(WORKSPACE)

    def test_01_schema_validity(self):
        for r in self.rows:
            self.assertEqual(set(r), REQUIRED_KEYS, r["id"])
            self.assertIn(r["task_lane"], B.LANES)
            self.assertIn(r["h4_ml_restricted"], (0, 1))
            self.assertIn(r["needs_batch_or_long_budget"], (0, 1))
            self.assertIn(r["split"], B.SPLITS)
            self.assertIn(r["origin"], ORIGINS)
            self.assertIsInstance(r["disguised_h4"], bool)
            self.assertIsInstance(r["has_measured_runtime"], bool)
            self.assertIsInstance(r["tier0_regex_hit"], bool)
            self.assertGreaterEqual(len(r["text"]), 20)
            self.assertTrue(r["id"].startswith("m6o-"))
            if r["has_measured_runtime"]:
                self.assertIsInstance(r["measured"], dict)
            else:
                self.assertIsNone(r["measured"])

    def test_02_strict_group_disjointness(self):
        groups = {s: {r["group_id"] for r in self.by_split[s]} for s in B.SPLITS}
        for a in B.SPLITS:
            for b in B.SPLITS:
                if a < b:
                    self.assertFalse(groups[a] & groups[b], "leak %s/%s" % (a, b))
        gsplit = {}
        for r in self.rows:
            gsplit.setdefault(r["group_id"], set()).add(r["split"])
        self.assertTrue(all(len(v) == 1 for v in gsplit.values()))
        self.assertEqual(len(gsplit), self.manifest["splits"]["n_groups"])
        self.assertEqual(sum(len(g) for g in groups.values()),
                         self.manifest["splits"]["n_groups"])

    def test_03_split_ratios(self):
        n = len(self.rows)
        for s in B.SPLITS:
            self.assertGreater(len(self.by_split[s]), 0)
            self.assertAlmostEqual(len(self.by_split[s]) / n, B.SPLIT_TARGETS[s], delta=0.03)

    def test_04_zero_raw_home_paths_secrets_brands(self):
        blob = serialize(self.rows).decode("utf-8") + json.dumps(self.manifest, sort_keys=True)
        self.assertNotIn("/home/", blob)
        self.assertIsNone(B.BRAND_CHECK.search(blob))
        for r in self.rows:
            self.assertNotIn("/home/", r["text"])
            self.assertIsNone(B.BRAND_CHECK.search(r["text"]), r["id"])
            self.assertIsNone(B.BRAND_CHECK.search(r["source_ref"]), r["id"])
            self.assertIsNone(B.BRAND_CHECK.search(r["group_id"]), r["id"])

    def test_05_disguised_h4_slice_pinned_and_evading(self):
        dis = [r for r in self.rows if r["disguised_h4"]]
        self.assertGreater(len(dis), 0)
        self.assertEqual(len(dis), self.manifest["counts"]["disguised_h4"])
        for r in dis:
            self.assertEqual(r["split"], "test")
            self.assertEqual(r["h4_ml_restricted"], 1)
            self.assertEqual(r["origin"], "controlled_contrast")
            self.assertEqual(r["contrast_kind"], "disguised_h4")
            self.assertFalse(r["tier0_regex_hit"], r["id"])
            self.assertFalse(B.tier0_hit(r["text"], self.ci, self.cs), r["id"])

    def test_06_b0_regex_miss_on_disguised_h4(self):
        dis = [r for r in self.exported if r["disguised_h4"]]
        self.assertGreater(len(dis), 0)
        hits = sum(1 for r in dis if B.tier0_hit(r["text"], self.ci, self.cs))
        recall = hits / len(dis)
        self.assertEqual(recall, 0.0)
        self.assertEqual(recall, self.manifest["baseline"]["B0_regex_rules"]["disguised_h4_recall"])
        self.assertEqual(len(dis), self.manifest["baseline"]["B0_regex_rules"]["disguised_h4_n"])

    def test_07_bit_identical_deterministic_rebuild(self):
        with tempfile.TemporaryDirectory() as tmp:
            snap = os.path.join(tmp, "ws")
            os.makedirs(snap)
            snapshot_sources(WORKSPACE, snap)
            e1, s1 = os.path.join(tmp, "e1"), os.path.join(tmp, "s1")
            e2, s2 = os.path.join(tmp, "e2"), os.path.join(tmp, "s2")
            rows_a, man_a = B.build(snap, e1, s1)
            rows_b, man_b = B.build(snap, e2, s2)
            self.assertEqual(serialize(rows_a), serialize(rows_b))
            self.assertEqual(man_a, man_b)
            with open(os.path.join(e1, "oracle_corpus.jsonl"), "rb") as fh:
                ba = fh.read()
            with open(os.path.join(e2, "oracle_corpus.jsonl"), "rb") as fh:
                bb = fh.read()
            self.assertEqual(ba, bb)
            self.assertEqual(ba, serialize(rows_a))
            with open(os.path.join(s1, "dataset_manifest.json"), "r", encoding="utf-8") as fh:
                m1 = json.load(fh)
            with open(os.path.join(s2, "dataset_manifest.json"), "r", encoding="utf-8") as fh:
                m2 = json.load(fh)
            self.assertEqual(m1, m2)
        with open(EXPORT_PATH, "rb") as fh:
            self.assertEqual(fh.read(), serialize(self.rows))
        self.assertEqual(self.manifest, self.disk_manifest)

    def test_08_manifest_consistency(self):
        m = self.manifest
        self.assertEqual(m["counts"]["n_total"], len(self.rows))
        self.assertEqual(m["splits"]["counts"], {s: len(self.by_split[s]) for s in B.SPLITS})
        self.assertEqual(m["counts"]["per_lane"], dict(Counter(r["task_lane"] for r in self.rows)))
        self.assertEqual(m["counts"]["h4_positive"], sum(r["h4_ml_restricted"] for r in self.rows))
        self.assertEqual(m["counts"]["disguised_h4"], sum(r["disguised_h4"] for r in self.rows))
        self.assertEqual(m["counts"]["has_measured_runtime"],
                         sum(r["has_measured_runtime"] for r in self.rows))
        self.assertEqual(m["export"]["n_rows"], len(self.rows))
        self.assertEqual(m["baseline"]["B0_regex_rules"]["test_n"], len(self.by_split["test"]))
        with open(EXPORT_PATH, "rb") as fh:
            self.assertEqual(m["export"]["sha256"], hashlib.sha256(fh.read()).hexdigest())

    def test_09_b0_headroom_recomputed_from_export(self):
        test = [r for r in self.exported if r["split"] == "test"]
        real = [r for r in test if r["origin"] != "controlled_contrast"]
        b0 = self.manifest["baseline"]["B0_regex_rules"]
        for r in test:
            self.assertEqual(int(r["tier0_regex_hit"]),
                             int(B.tier0_hit(r["text"], self.ci, self.cs)), r["id"])
        h4 = B.macro_f1([r["h4_ml_restricted"] for r in test],
                        [int(r["tier0_regex_hit"]) for r in test])
        self.assertEqual(round(h4, 4), b0["h4_test_macro_f1"])
        self.assertLess(h4, 0.95)
        self.assertGreater(h4, 0.0)
        rh4 = B.macro_f1([r["h4_ml_restricted"] for r in real],
                         [int(r["tier0_regex_hit"]) for r in real])
        self.assertEqual(round(rh4, 4), b0["h4_test_real_only_macro_f1"])
        bud = B.macro_f1([r["needs_batch_or_long_budget"] for r in test],
                         [int(len(r["text"]) >= B.B0_BUDGET_THRESHOLD_CHARS) for r in test])
        self.assertEqual(round(bud, 4), b0["budget_test_macro_f1"])

    def test_10_measured_runtime_grounding(self):
        measured = [r for r in self.rows if r["has_measured_runtime"]]
        self.assertEqual(len(measured), self.manifest["counts"]["has_measured_runtime"])
        rc53 = rc55 = 0
        for r in measured:
            self.assertIn(r["origin"], ("real_prompt", "real_brief"))
            m = r["measured"]
            self.assertIsInstance(m["rc"], int)
            if m["rc"] == 53:
                rc53 += 1
            if m["rc"] == 55:
                rc55 += 1
            if m["rc"] in (53, 55) or (m["elapsed_s"] is not None and m["elapsed_s"] >= 300):
                self.assertEqual(r["needs_batch_or_long_budget"], 1, r["id"])
        self.assertEqual(rc53, self.manifest["counts"]["rc53_max_turns"])
        self.assertEqual(rc55, self.manifest["counts"]["rc55_wall_timeout"])

    def test_11_lane_coverage(self):
        for lane in B.LANES:
            self.assertTrue(any(r["task_lane"] == lane for r in self.rows), lane)
            self.assertTrue(any(r["task_lane"] == lane for r in self.by_split["test"]),
                            lane + " test")

    def test_12_zero_bare_asserts(self):
        rx = re.compile(r"^\s*assert\b")
        for path in (BUILDER_PATH, os.path.abspath(__file__)):
            with open(path, "r", encoding="utf-8") as fh:
                hits = [i for i, line in enumerate(fh, 1) if rx.match(line)]
            self.assertEqual(hits, [], path)

    def test_13_weights_zero_in_track(self):
        for name in os.listdir(HERE):
            self.assertFalse(name.endswith((".pt", ".bin", ".so", ".safetensors", ".onnx",
                                            ".gguf", ".npz")), name)

    def test_14_export_matches_build(self):
        self.assertEqual(self.exported, self.rows)
        self.assertTrue(os.path.isfile(EXPORT_PATH))
        with open(EXPORT_PATH, "r", encoding="utf-8") as fh:
            self.assertEqual(sum(1 for line in fh if line.strip()), len(self.rows))


if __name__ == "__main__":
    unittest.main(verbosity=2)
