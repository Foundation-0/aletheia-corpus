#!/usr/bin/env python3
"""Track S254 M5a — R5 leakage-guard + determinism tests for build_lean_corpus (0 bare asserts)."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import re
import tempfile
import unittest
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("build_lean_corpus", _HERE / "build_lean_corpus.py")
blc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(blc)

ROOT = blc.default_root()
EXPORT = Path.home() / "hf-releases/aletheia-micromodels/m5-lean-triage/data/lean_triage_corpus.jsonl"
MANIFEST = _HERE / "dataset_manifest.json"


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


class TestRealCorpus(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rows, cls.manifest = blc.build_corpus(ROOT)
        cls.by_split = {s: [r for r in cls.rows if r["split"] == s] for s in ("train", "val", "test")}

    def test_01_track_group_disjoint(self) -> None:
        sets = {s: {r["track_group"] for r in rs} for s, rs in self.by_split.items()}
        for a, b in (("train", "val"), ("train", "test"), ("val", "test")):
            self.assertEqual(sets[a] & sets[b], set(), f"track overlap {a}/{b}")

    def test_02_file_disjoint(self) -> None:
        sets = {s: {(r["track_group"], r["file"]) for r in rs} for s, rs in self.by_split.items()}
        for a, b in (("train", "val"), ("train", "test"), ("val", "test")):
            self.assertEqual(sets[a] & sets[b], set(), f"file overlap {a}/{b}")

    def test_03_split_fractions(self) -> None:
        n = len(self.rows)
        for s, target in (("train", 0.65), ("val", 0.15), ("test", 0.20)):
            frac = len(self.by_split[s]) / n
            self.assertGreater(len(self.by_split[s]), 0)
            self.assertLessEqual(abs(frac - target), 0.08, f"{s} fraction {frac}")

    def test_04_r5_anti_leakage_goal_text(self) -> None:
        # Builder frozen at M5a: 25 goal rows leak trailing proof terms (e.g. '<expr, by omega>').
        # M5b quarantines them fail-closed; this test pins the quarantine to the EXACT leak set
        # and keeps the full R5 check on every retained row (no weakening).
        qpath = _HERE / "r5_quarantine.json"
        self.assertTrue(qpath.is_file(), "r5_quarantine.json missing; run train_lean_triage.py first")
        quarantine = set(json.loads(qpath.read_text(encoding="utf-8"))["ids"])
        forbidden = (":= by", "by omega", "by decide", "by simp", "by exact", "sorry", "admit")
        pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
        closers = set(pairs.values())
        leaked = set()
        for r in self.rows:
            g = r["goal_text"]
            bad = any(tok in g for tok in forbidden) or re.search(r"\bby\b", g) is not None
            depth = 0
            for idx, ch in enumerate(g):
                if ch in pairs:
                    depth += 1
                elif ch in closers:
                    depth = max(0, depth - 1)
                elif ch == ":" and depth == 0 and g.startswith(":=", idx):
                    bad = True
            if bad:
                leaked.add(r["id"])
        self.assertEqual(leaked, quarantine, "quarantine must equal the exact R5 leak set (no more, no less)")
        for r in self.rows:
            if r["id"] in quarantine:
                continue
            g = r["goal_text"]
            for tok in forbidden:
                self.assertNotIn(tok, g, f"leak {tok!r} in retained {r['id']}")
            self.assertNotRegex(g, r"\bby\b", f"proof 'by' leaked in retained {r['id']}")
            self.assertNotIn(":=", g, f"assignment proof leak in retained {r['id']}")

    def test_05_labels_valid(self) -> None:
        for r in self.rows:
            self.assertIn(r["proof_tier"], blc.TIERS)
            self.assertIn(r["tactic_family"], blc.FAMILIES)
            self.assertGreaterEqual(r["proof_lines"], 1)
            self.assertAlmostEqual(r["proof_lines_log1p"], round(math.log1p(r["proof_lines"]), 9), places=8)
            self.assertEqual(set(r["features"]), set(self.manifest["feature_keys"]))
            self.assertIn(r["split"], ("train", "val", "test"))
            self.assertTrue(r["id"].startswith("m5-"))

    def test_06_ids_unique(self) -> None:
        ids = [r["id"] for r in self.rows]
        self.assertEqual(len(ids), len(set(ids)))

    def test_07_manifest_counts_consistent(self) -> None:
        m = self.manifest
        self.assertEqual(m["n_theorems"], len(self.rows))
        self.assertEqual(sum(m["split_counts"].values()), len(self.rows))
        self.assertEqual(sum(m["proof_tier_counts"].values()), len(self.rows))
        self.assertEqual(sum(m["tactic_family_counts"].values()), len(self.rows))
        self.assertEqual(m["n_files"], len({(r["track_group"], r["file"]) for r in self.rows}))
        self.assertEqual(m["n_track_groups"], len({r["track_group"] for r in self.rows}))
        self.assertEqual(m["weights_loaded"], 0)

    def test_08_deterministic_rebuild_and_disk_match(self) -> None:
        rows2, manifest2 = blc.build_corpus(ROOT)
        self.assertEqual(_sha(blc.serialize_rows(rows2)), _sha(blc.serialize_rows(self.rows)))
        self.assertEqual(_sha(blc.serialize_manifest(manifest2)), _sha(blc.serialize_manifest(self.manifest)))
        self.assertTrue(EXPORT.is_file(), "corpus export missing; run builder first")
        self.assertTrue(MANIFEST.is_file(), "manifest missing; run builder first")
        self.assertEqual(_sha(EXPORT.read_text(encoding="utf-8")), self.manifest["corpus_sha256"])
        self.assertEqual(_sha(MANIFEST.read_text(encoding="utf-8")), _sha(blc.serialize_manifest(self.manifest)))

    def test_09_zero_raw_home_paths(self) -> None:
        builder_src = (_HERE / "build_lean_corpus.py").read_text(encoding="utf-8")
        self.assertNotIn("/home/", builder_src)
        self.assertNotIn("/home/", MANIFEST.read_text(encoding="utf-8"))
        self.assertNotIn("/home/", EXPORT.read_text(encoding="utf-8"))

    def test_10_b0_null_on_test_only(self) -> None:
        b0 = self.manifest["b0_length_heur"]
        self.assertEqual(b0["fit_split"], "train")
        self.assertEqual(b0["eval_split"], "test")
        self.assertEqual(b0["test_n"], len(self.by_split["test"]))
        for target in ("proof_tier", "tactic_family"):
            self.assertGreaterEqual(b0[target]["macro_f1"], 0.0)
            self.assertLessEqual(b0[target]["macro_f1"], 1.0)
        self.assertEqual(set(b0["proof_tier"]["per_class"]), set(blc.TIERS))
        self.assertEqual(set(b0["tactic_family"]["per_class"]), set(blc.FAMILIES))


class TestParserUnits(unittest.TestCase):
    def test_11_sorry_file_excluded(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tdir = root / "track-s000-test"
            tdir.mkdir()
            (tdir / "Clean.lean").write_text("theorem ok : 1 = 1 := rfl\n", encoding="utf-8")
            (tdir / "Bad.lean").write_text("theorem bad : 1 = 1 := by sorry\n", encoding="utf-8")
            (tdir / "Comment.lean").write_text("-- sorry mentioned in comment\ntheorem c : 2 = 2 := rfl\n", encoding="utf-8")
            kept, stats = blc.collect_sources(root)
            self.assertEqual(stats["files_sorry_admit_skipped"], 1)
            self.assertEqual(stats["files_kept"], 2)
            self.assertEqual({k["file"] for k in kept}, {"Clean.lean", "Comment.lean"})

    def test_12_equation_style_structural(self) -> None:
        src = (
            "theorem pow_pos (n : Nat) : 0 < n + 1\n"
            "  | 0 => Nat.zero_lt_one\n"
            "  | k + 1 => Nat.succ_pos k\n"
        )
        decls = blc.parse_file(blc.strip_comments(src))
        self.assertEqual(len(decls), 1)
        d = decls[0]
        self.assertEqual(d["proof_style"], "equations")
        self.assertEqual(d["proof_tier"], "TIER_HARD_STRUCTURAL")
        self.assertEqual(d["tactic_family"], "TF_INDUCTION_CASES")
        self.assertNotIn("=>", d["goal_text"])
        self.assertNotIn("|", d["goal_text"])
        src2 = (
            "theorem step (a b : Nat) (hab : a < b) : ∀ n : Nat, a < b\n"
            "  | 0 => by\n"
            "      change 1 * a < 1 * b\n"
            "      exact hab\n"
            "  | k + 1 => by\n"
            "      have ih := step a b hab k\n"
            "      exact ih\n"
        )
        d2 = blc.parse_file(blc.strip_comments(src2))[0]
        self.assertEqual(d2["proof_style"], "equations")
        self.assertEqual(d2["goal_text"], "theorem step (a b : Nat) (hab : a < b) : ∀ n : Nat, a < b")
        self.assertNotIn("have", d2["goal_text"])
        self.assertNotIn("by", d2["goal_text"])

    def test_13_nested_have_first_assign_split(self) -> None:
        src = (
            "theorem t (a : Nat) : a = a := by\n"
            "  have h : a + 0 = a := by\n"
            "    rw [Nat.add_zero]\n"
            "  exact h\n"
        )
        d = blc.parse_file(blc.strip_comments(src))[0]
        self.assertEqual(d["goal_text"], "theorem t (a : Nat) : a = a")
        self.assertNotIn("have", d["goal_text"])
        self.assertEqual(d["proof_lines"], 3)
        self.assertEqual(d["proof_tier"], "TIER_MEDIUM_MULTI")
        self.assertEqual(d["tactic_family"], "TF_SIMP_RW")

    def test_14_tier_and_family_rules(self) -> None:
        cases = [
            ("theorem a : 1 = 1 := by omega\n", "TIER_TRIVIAL_1LINE", "TF_OMEGA_ARITH"),
            ("theorem b : 1 = 1 := rfl\n", "TIER_TRIVIAL_1LINE", "TF_DECIDE_RFL"),
            ("theorem c (h : 1 = 1) : 1 = 1 := h.symm\n", "TIER_TRIVIAL_1LINE", "TF_TERM_OR_OTHER"),
            ("theorem d : 1 = 1 := by\n  simp\n  rw [h]\n  exact h\n", "TIER_MEDIUM_MULTI", "TF_SIMP_RW"),
            ("theorem e : 1 = 1 := by\n  cases n\n  omega\n", "TIER_HARD_STRUCTURAL", "TF_INDUCTION_CASES"),
            ("theorem f : 1 = 1 := by\n  have h := x\n  omega\n", "TIER_MEDIUM_MULTI", "TF_OMEGA_ARITH"),
        ]
        for src, tier, fam in cases:
            d = blc.parse_file(blc.strip_comments(src))[0]
            self.assertEqual(d["proof_tier"], tier, src)
            self.assertEqual(d["tactic_family"], fam, src)
        long_proof = "theorem g : 1 = 1 := by\n" + "".join(f"  have h{i} := x\n" for i in range(7)) + "  exact h6\n"
        d = blc.parse_file(blc.strip_comments(long_proof))[0]
        self.assertEqual(d["proof_tier"], "TIER_HARD_STRUCTURAL")

    def test_15_goal_features_and_namespace(self) -> None:
        src = "namespace Ns\ntheorem t (h : 0 < n) : ∀ n : Nat, 0 < n + 1 → n ≠ 0 := by omega\nend Ns\n"
        d = blc.parse_file(blc.strip_comments(src))[0]
        self.assertEqual(d["full_name"], "Ns.t")
        f = d["features"]
        self.assertEqual(f["n_forall"], 1)
        self.assertEqual(f["n_arrow"], 1)
        self.assertEqual(f["n_hypotheses"], 1)
        self.assertTrue(f["has_nat"])
        self.assertGreaterEqual(f["n_arith"], 1)
        self.assertGreater(f["goal_token_len"], 5)

    def test_16_binder_default_proof_stripped(self) -> None:
        src = (
            "theorem t (n : Nat) (hn : 0 < n := by omega) : n ≠ 0 := by\n"
            "  exact Nat.ne_of_gt hn\n"
        )
        d = blc.parse_file(blc.strip_comments(src))[0]
        self.assertEqual(d["goal_text"], "theorem t (n : Nat) (hn : 0 < n) : n ≠ 0")
        self.assertNotIn("by", d["goal_text"])
        self.assertEqual(d["proof_lines"], 1)
        src2 = "theorem u (h : 1 = 1 := by exact (Eq.refl 1)) : 1 = 1 := h\n"
        d2 = blc.parse_file(blc.strip_comments(src2))[0]
        self.assertEqual(d2["goal_text"], "theorem u (h : 1 = 1) : 1 = 1")
        self.assertNotIn("Eq.refl", d2["goal_text"])
        src3 = (
            "theorem v {n t : ℕ} (ht : t < QOf n) : (poolL n)[t]'(by rw [length_poolL]; exact ht) ∈ pool n := ht\n"
        )
        d3 = blc.parse_file(blc.strip_comments(src3))[0]
        self.assertEqual(d3["goal_text"], "theorem v {n t : ℕ} (ht : t < QOf n) : (poolL n)[t]' ∈ pool n")
        self.assertNotIn("rw", d3["goal_text"])

    def test_17_duplicate_file_dedup(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            body = "theorem dup : 1 = 1 := rfl\n"
            (root / "track-s000-a").mkdir()
            (root / "track-s000-a" / "A.lean").write_text(body, encoding="utf-8")
            pub = root / "publish" / "suite" / "evidence" / "track-s000-a"
            pub.mkdir(parents=True)
            (pub / "A.lean").write_text(body, encoding="utf-8")
            kept, stats = blc.collect_sources(root)
            self.assertEqual(stats["files_duplicate_skipped"], 1)
            self.assertEqual(len(kept), 1)
            self.assertEqual(kept[0]["source"], "track")


if __name__ == "__main__":
    unittest.main(verbosity=2)
