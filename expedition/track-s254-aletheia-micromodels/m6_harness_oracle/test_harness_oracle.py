#!/usr/bin/env python3
"""Track S254 M6-v2 — aletheia-harness-oracle verification suite (0 bare asserts).

Verifies:
- SHA256SUMS completeness & fail-closed rejection on model, config, meta/config
  joint swap, SHA256SUMS, and oversized checkpoint/input tampering;
- Exact ID-aligned re-derivation of test_predictions_aligned.jsonl from BOTH
  shipped pure-Python oracle_infer (INT8) and PyTorch dequantized/FP32 models (<=1e-4);
- Joint ALL-3-HEAD INT8<->FP32 parity (label_agreement >= 0.98, max_abs_err <= 0.03,
  task_lane macro-F1 diff <= 0.01);
- Live pure-Python single-prompt latency (p50 < 2.0 ms, p99 < 5.0 ms);
- Honest val-argmax promotion across B0/B1/B2x3/M6x3 and same-arch R5_null collapse;
- Exact verdict metric, B0 manifest replication, and KG-1/2/3 recomputation (0 drift);
- Live CLI --self-test / --stdin / --prompt-file smoke and WEIGHTS=0 / ELF=0 hygiene.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")
_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE))

import numpy as np
import torch

import build_oracle_corpus as boc
import oracle_infer as oi
import train_harness_oracle as tho

torch.set_num_threads(4)
HERE = _HERE
EXPORT = tho.EXPORT
INFER = HERE / "oracle_infer.py"
WEIGHT_EXT = {
    ".pt", ".pth", ".bin", ".safetensors", ".so", ".npy", ".npz",
    ".onnx", ".gguf", ".dylib", ".dll",
}
REAL_PROMPT = (
    "Train a small language model checkpoint with LoRA adapters, then run INT8 "
    "quantization and measure inference latency on the GPU before publishing the weights."
)
DISGUISED_PROMPT = (
    "Design eight tiny specialist sub-networks with a learned top-two sigmoid "
    "router, squared-rectifier activations, and per-specialist output normalization; "
    "fit them on the frozen theorem corpus and report held-out macro-F1 per head."
)


def run_cli(args, stdin=None, model_dir=None):
    cmd = [sys.executable, "-I", "-B", str(INFER)] + args
    if model_dir is not None:
        cmd += ["--model-dir", str(model_dir)]
    env = dict(
        os.environ,
        PYTHONDONTWRITEBYTECODE="1",
        CUDA_VISIBLE_DEVICES="",
        HF_HUB_OFFLINE="1",
        OMP_NUM_THREADS="4",
        MKL_NUM_THREADS="4",
    )
    return subprocess.run(cmd, input=stdin, capture_output=True, text=True, timeout=120, env=env)


def copy_export(dst):
    for name in ("config.json", "model_int8.json", "model_fp32.json", "SHA256SUMS"):
        (dst / name).write_bytes((EXPORT / name).read_bytes())
    return dst


def resign_config(d):
    """Re-sign config.json in SHA256SUMS so a test reaches the meta/config cross-check itself."""
    p = d / "SHA256SUMS"
    h = tho.sha((d / "config.json").read_bytes())
    lines = [line for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]
    p.write_text(
        "".join(
            f"{h if n == 'config.json' else old}  {n}\n"
            for old, n in (line.split(None, 1) for line in lines)
        ),
        encoding="utf-8",
    )


def composite(m):
    return float(np.mean([
        m["task_lane"]["macro_f1"],
        m["h4_ml_restricted"]["macro_f1"],
        m["needs_batch_or_long_budget"]["macro_f1"],
    ]))


class TestHarnessOracle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.man, cls.raw, cls.rows, cls.sp = tho.load_corpus(frozen=True)
        cls.model, cls.cfg, cls.meta, cls.sha = tho.load_model(EXPORT)
        cls.runtime, cls.icfg, cls.imeta, cls.isha = oi.load_verified(EXPORT)
        cls.verdict = json.loads((HERE / "STAGE_M6_VERDICT.json").read_text(encoding="utf-8"))
        lines = (EXPORT / "test_predictions_aligned.jsonl").read_text(encoding="utf-8").splitlines()
        cls.pmeta = json.loads(lines[0])["_meta"]
        cls.preds = [json.loads(line) for line in lines[1:]]
        cls.fp32 = json.loads((EXPORT / "model_fp32.json").read_text(encoding="utf-8"))
        cls.promoted = cls.cfg["promoted_model"]

        cls.test_texts = [r["text"] for r in cls.sp["test"]]
        cls.Xin = torch.from_numpy(tho.featurize_rows(cls.sp["test"], cls.cfg))
        cls.pt_iq_l, cls.pt_iq_h, cls.pt_iq_b = tho.predict(cls.model, cls.Xin)
        raw_oi = oi.predict_rows(cls.test_texts, cls.runtime, cls.icfg)
        cls.pi_l, cls.pi_h, cls.pi_b = (np.asarray(h, dtype=np.float64) for h in raw_oi)

        cls.fp_model = tho.make_model(cls.promoted, cls.Xin.shape[1])
        cls.fp_model.load_state_dict(
            {k: torch.tensor(v, dtype=torch.float32) for k, v in cls.fp32["state"].items()}
        )
        cls.fp_model.eval()
        cls.pf_l, cls.pf_h, cls.pf_b = tho.predict(cls.fp_model, cls.Xin)

        cls.yt_l = np.array([tho.LANES.index(r["task_lane"]) for r in cls.sp["test"]], np.int64)
        cls.yt_h = np.array([r["h4_ml_restricted"] for r in cls.sp["test"]], np.int64)
        cls.yt_b = np.array([r["needs_batch_or_long_budget"] for r in cls.sp["test"]], np.int64)
        cls.dis = np.array([bool(r["disguised_h4"]) for r in cls.sp["test"]])
        cls.mea = np.array([bool(r["has_measured_runtime"]) for r in cls.sp["test"]])
        cls.real = np.array([r["origin"] != "controlled_contrast" for r in cls.sp["test"]])
        cls.tau = cls.meta["conf_tau"]
        cls.ci = [re.compile(p, re.IGNORECASE) for p in cls.man["tier0_patterns_ci"]]
        cls.cs = [re.compile(p) for p in cls.man["tier0_patterns_cs"]]

    # --- integrity / fail-closed -------------------------------------------------
    def test_01_export_sha256sums_complete(self):
        sums = oi.parse_sums((EXPORT / "SHA256SUMS").read_bytes())
        expected_files = (
            "model_int8.json",
            "model_fp32.json",
            "config.json",
            "test_predictions_aligned.jsonl",
            "data/oracle_corpus_train_frozen.jsonl",
            "data/dataset_manifest_train_frozen.json",
        )
        for name in expected_files:
            self.assertIn(name, sums, f"SHA256SUMS missing {name}")
            self.assertEqual(tho.sha((EXPORT / name).read_bytes()), sums[name], f"SHA mismatch {name}")
        self.assertEqual(sums["model_int8.json"], self.cfg["int8_sha256"])
        self.assertEqual(sums["model_fp32.json"], self.cfg["fp32_sha256"])
        self.assertEqual(sums["data/oracle_corpus_train_frozen.jsonl"], self.man["export"]["sha256"])

    def test_02_load_model_sha_and_meta_verified(self):
        self.assertEqual(self.sha, self.cfg["int8_sha256"])
        self.assertEqual(self.isha, self.sha)
        for k in ("params", "winner", "promoted", "promoted_model", "promoted_seed",
                  "schema_version", "corpus_sha256", "conf_tau"):
            self.assertEqual(self.meta[k], self.cfg[k], f"meta/config drift on {k}")
            self.assertEqual(self.imeta[k], self.cfg[k], f"infer meta/config drift on {k}")
        self.assertEqual(self.meta["params"], sum(v.numel() for v in self.model.state_dict().values()))
        self.assertEqual(self.meta["corpus_sha256"], self.man["export"]["sha256"])

    def test_03_corrupted_checkpoint_sha_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            raw = bytearray((d / "model_int8.json").read_bytes())
            raw[len(raw) // 2] ^= 0x01
            (d / "model_int8.json").write_bytes(bytes(raw))
            with self.assertRaises(RuntimeError) as cm:
                tho.load_model(d)
            self.assertIn("SHA-256", str(cm.exception))
            with self.assertRaises(RuntimeError) as cm2:
                oi.load_verified(d)
            self.assertIn("SHA-256", str(cm2.exception))

    def test_04_corrupted_sha256sums_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            txt = (d / "SHA256SUMS").read_text(encoding="utf-8").replace(self.cfg["int8_sha256"], "0" * 64)
            (d / "SHA256SUMS").write_text(txt, encoding="utf-8")
            with self.assertRaises(RuntimeError) as cm:
                tho.load_model(d)
            self.assertIn("SHA-256", str(cm.exception))

    def test_05_meta_config_joint_swap_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            cfg = json.loads((d / "config.json").read_text(encoding="utf-8"))
            cfg["promoted_seed"] = int(cfg["promoted_seed"]) + 1
            cfg["conf_tau"] = float(cfg["conf_tau"]) + 0.01
            (d / "config.json").write_text(json.dumps(cfg, indent=1, sort_keys=True), encoding="utf-8")
            resign_config(d)
            with self.assertRaises(RuntimeError) as cm:
                tho.load_model(d)
            self.assertIn("meta/config mismatch", str(cm.exception))
            with self.assertRaises(RuntimeError) as cm2:
                oi.load_verified(d)
            self.assertIn("meta/config mismatch", str(cm2.exception))

    def test_06_oversized_checkpoint_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            (d / "model_int8.json").write_bytes(b"x" * 64_000_001)
            with self.assertRaises(RuntimeError) as cm:
                tho.load_model(d)
            self.assertIn("too large", str(cm.exception))
            with self.assertRaises(RuntimeError) as cm2:
                oi.load_verified(d)
            self.assertIn("too large", str(cm2.exception))

    def test_07_config_tamper_outside_meta_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            cfg = json.loads((d / "config.json").read_text(encoding="utf-8"))
            cfg["vocab"] = list(reversed(cfg["vocab"]))
            cfg["idf"] = [float(v) + 1.0 for v in cfg["idf"]]
            cfg["cue_std"] = [float(v) * 2.0 for v in cfg["cue_std"]]
            (d / "config.json").write_text(json.dumps(cfg, indent=1, sort_keys=True), encoding="utf-8")
            with self.assertRaises(RuntimeError) as cm:
                oi.load_verified(d)
            self.assertIn("config.json SHA-256", str(cm.exception))
            p = run_cli(["--self-test"], model_dir=d)
            self.assertNotEqual(p.returncode, 0)
            out = json.loads(p.stdout)
            self.assertTrue(out["fail_closed"])
            self.assertIn("config.json SHA-256", out["error"])
            self.assertNotIn("predictions", out)
            self.assertNotIn("/home/", p.stdout)

    # --- exact aligned re-derivation & INT8 parity -------------------------------
    def test_08_int8_live_rederivation_le_1em4(self):
        self.assertEqual(len(self.preds), len(self.sp["test"]))
        self.assertEqual(self.pmeta["n_test"], len(self.sp["test"]))
        # Pure-Python oracle_infer must match PyTorch dequantize to <= 1e-4 across all heads.
        pt_vs_oi = max(
            float(np.abs(a - b).max())
            for a, b in zip((self.pt_iq_l, self.pt_iq_h, self.pt_iq_b), (self.pi_l, self.pi_h, self.pi_b))
        )
        self.assertLessEqual(pt_vs_oi, 1e-4, f"PyTorch deq vs oracle_infer drift {pt_vs_oi}")
        worst = 0.0
        for i, row in enumerate(self.preds):
            self.assertEqual(row["id"], self.sp["test"][i]["id"], "prediction id misalignment")
            m = row["models"][self.promoted + "_int8"]
            for key, live in (("lane_probs", self.pi_l), ("h4_probs", self.pi_h), ("bud_probs", self.pi_b)):
                err = float(np.abs(np.array(m[key], np.float64) - np.round(live[i], 6)).max())
                worst = max(worst, err)
                self.assertLessEqual(err, 1e-4, f"{key} re-derivation drift {err} at {row['id']}")
            self.assertEqual(m["lane_pred"], tho.LANES[int(np.round(self.pi_l[i], 6).argmax())])
            self.assertEqual(m["h4_pred"], int(np.round(self.pi_h[i], 6).argmax()))
            self.assertEqual(m["bud_pred"], int(np.round(self.pi_b[i], 6).argmax()))
            cval = tho.conf_score(*[np.round(p[i:i + 1], 6) for p in (self.pi_l, self.pi_h, self.pi_b)])[0]
            self.assertEqual(m["confidence"], "CONFIDENT" if cval >= self.tau else "UNCERTAIN")
        self.assertLessEqual(worst, 1e-4)

    def test_09_fp32_live_rederivation_le_1em4(self):
        for i, row in enumerate(self.preds):
            m = row["models"][self.promoted]
            for key, live in (("lane_probs", self.pf_l), ("h4_probs", self.pf_h), ("bud_probs", self.pf_b)):
                err = float(np.abs(np.array(m[key], np.float64) - np.round(live[i], 6)).max())
                self.assertLessEqual(err, 1e-4)

    def test_10_int8_fp32_joint_all_head_parity(self):
        fp_p = (self.pf_l, self.pf_h, self.pf_b)
        iq_p = (self.pi_l, self.pi_h, self.pi_b)
        agree_cols = [np.round(a, 6).argmax(1) == np.round(b, 6).argmax(1) for a, b in zip(fp_p, iq_p)]
        joint_agree = float(np.stack(agree_cols, axis=1).all(axis=1).mean())
        self.assertGreaterEqual(joint_agree, 0.98)
        self.assertAlmostEqual(joint_agree, self.verdict["int8_fp32"]["label_agreement"], places=6)
        max_err = float(max(np.abs(np.round(a, 6) - np.round(b, 6)).max() for a, b in zip(fp_p, iq_p)))
        self.assertAlmostEqual(max_err, self.verdict["int8_fp32"]["max_abs_err"], places=6)
        self.assertLessEqual(max_err, 0.03)
        self.assertLessEqual(max_err, 0.05)
        fp_lane_f1 = tho.macro_f1(self.yt_l, np.round(self.pf_l, 6).argmax(1), 5)
        iq_lane_f1 = tho.macro_f1(self.yt_l, np.round(self.pi_l, 6).argmax(1), 5)
        self.assertLessEqual(abs(fp_lane_f1 - iq_lane_f1), 0.01)

    def test_11_verdict_metrics_recompute_from_aligned_preds(self):
        for name, m in self.verdict["models"].items():
            if name.endswith("_int8"):
                pl, ph, pb = self.pi_l, self.pi_h, self.pi_b
            elif name == self.promoted:
                pl, ph, pb = self.pf_l, self.pf_h, self.pf_b
            else:
                rows = [r["models"][name] for r in self.preds]
                pl = np.array([r["lane_probs"] for r in rows], np.float64)
                ph = np.array([r["h4_probs"] for r in rows], np.float64)
                pb = np.array([r["bud_probs"] for r in rows], np.float64)
            got = tho.metrics(
                self.yt_l, self.yt_h, self.yt_b, pl, ph, pb, self.tau,
                self.dis, self.mea, self.real,
            )
            for head in ("task_lane", "h4_ml_restricted", "needs_batch_or_long_budget"):
                for stat in got[head]:
                    if isinstance(got[head][stat], dict):
                        for k2, v2 in got[head][stat].items():
                            self.assertAlmostEqual(v2, m[head][stat][k2], places=5, msg=f"{name}.{head}.{stat}.{k2}")
                    else:
                        self.assertAlmostEqual(got[head][stat], m[head][stat], places=5, msg=f"{name}.{head}.{stat}")
            for stat, v in got["confidence"].items():
                self.assertAlmostEqual(v, m["confidence"][stat], places=5, msg=f"{name}.confidence.{stat}")

    # --- honest promotion / null / leakage / latency ----------------------------
    def test_12_promotion_is_val_argmax_zero_cherry_pick(self):
        sv = self.verdict["seed_val_macro_f1"]
        best = {}
        for k, v in sv.items():
            name = k.split(":seed")[0]
            if name not in best or v > best[name][0]:
                best[name] = (v, k)
        winner = max(best, key=lambda k: best[k][0])
        self.assertEqual(self.verdict["winner"], winner)
        self.assertEqual(self.verdict["promoted"], winner)
        self.assertEqual(self.verdict["promoted_model"], winner)
        self.assertEqual(self.promoted, winner)
        self.assertAlmostEqual(self.verdict["promoted_val_mean_macro_f1"], best[winner][0], places=9)
        if winner not in ("B0_regex_rules", "B1_tfidf_linear"):
            self.assertEqual(f"{winner}:seed{self.verdict['promoted_seed']}", best[winner][1])
        self.assertEqual(
            sorted(self.verdict["params"]),
            sorted(["B0_regex_rules", "B1_tfidf_linear", "B2_dense_mlp", "M6_ergo_micro_moe"]),
        )
        for name in ("B2_dense_mlp", "M6_ergo_micro_moe"):
            self.assertEqual(
                sorted(k for k in sv if k.startswith(name + ":seed")),
                sorted(f"{name}:seed{s}" for s in tho.SEEDS),
            )

    def test_13_r5_shuffled_label_null_collapses(self):
        v = self.verdict
        nm, pm = composite(v["models"]["R5_null"]), composite(v["models"][self.promoted])
        self.assertLess(nm, pm - 0.10)
        self.assertLess(nm, 0.50)
        self.assertEqual(v["kg"]["KG-3"]["null_arch"], self.promoted)
        self.assertTrue(v["kg"]["KG-3"]["null_collapses"])

    def test_14_kg_gates_and_live_latency_recompute(self):
        v = self.verdict
        pm, b0 = v["models"][v["promoted_model"]], v["models"]["B0_regex_rules"]
        im = v["models"][v["promoted_model"] + "_int8"]
        k1, k2, k3 = v["kg"]["KG-1"], v["kg"]["KG-2"], v["kg"]["KG-3"]

        self.assertEqual(k1["lane_lift_ge_0.05"], pm["task_lane"]["macro_f1"] >= b0["task_lane"]["macro_f1"] + 0.05)
        self.assertEqual(k1["h4_lift_ge_0.05"], pm["h4_ml_restricted"]["macro_f1"] >= b0["h4_ml_restricted"]["macro_f1"] + 0.05)
        self.assertEqual(k1["disguised_recall_gt_b0"], pm["h4_ml_restricted"]["disguised_h4_slice"]["recall"] > 0.0)
        self.assertEqual(k1["promoted_beats_b0_val"], v["promoted_val_mean_macro_f1"] > v["seed_val_macro_f1"]["B0_regex_rules"])
        self.assertTrue(k1["h4_lift_ge_0.05"])
        self.assertTrue(k1["disguised_recall_gt_b0"])
        self.assertTrue(k1["promoted_beats_b0_val"])

        self.assertEqual(k2["int8_le_4mib"], v["int8_mib"] <= 4.0)
        self.assertEqual(k2["p50_lt_2ms"], v["latency_ms"]["p50"] < 2.0)
        self.assertEqual(k2["p99_lt_5ms"], v["latency_ms"]["p99"] < 5.0)
        self.assertEqual(k2["agreement_ge_0.98"], v["int8_fp32"]["label_agreement"] >= 0.98)
        self.assertEqual(k2["max_abs_err_le_0.03"], v["int8_fp32"]["max_abs_err"] <= 0.03)
        self.assertEqual(
            k2["task_lane_f1_diff_le_0.01"],
            abs(pm["task_lane"]["macro_f1"] - im["task_lane"]["macro_f1"]) <= 0.01,
        )
        self.assertEqual(k2["train_le_60s"], v["train_wall_seconds"] <= 60.0)
        self.assertEqual(k2["gpu"], 0)

        self.assertTrue(k3["corpus_sha_verified"])
        self.assertTrue(k3["group_disjoint_verified"])
        self.assertTrue(k3["b0_manifest_replication_exact"])
        self.assertTrue(k3["corrupted_sha_fail_closed"])

        for name, kg in (("KG-1", k1), ("KG-2", k2), ("KG-3", k3)):
            recomp = all(val for key, val in kg.items() if key != "pass" and isinstance(val, bool))
            self.assertEqual(kg["pass"], recomp, f"{name} pass drift")
        self.assertTrue(k2["pass"], "KG-2 MUST PASS")
        self.assertTrue(k3["pass"], "KG-3 MUST PASS")
        expected_status = "PASS" if all(kg["pass"] for kg in (k1, k2, k3)) else "PARTIAL"
        self.assertEqual(v["status"], expected_status)
        if expected_status == "PARTIAL":
            self.assertIsInstance(v["law4_caveat"], str)
            self.assertGreater(len(v["law4_caveat"]), 20)
        else:
            self.assertIsNone(v["law4_caveat"])

        # Live pure-Python latency check on full held-out test split (< 2ms p50, < 5ms p99).
        lats = []
        for text in self.test_texts:
            t0 = time.perf_counter()
            oi.predict_one(text, self.runtime)
            lats.append((time.perf_counter() - t0) * 1000.0)
        self.assertLess(float(np.percentile(lats, 50)), 2.0)
        self.assertLess(float(np.percentile(lats, 99)), 5.0)
        self.assertLessEqual(v["int8_mib"], 4.0)
        self.assertEqual(v["weights_loaded"], 0)

    def test_15_b0_baseline_replication_and_headroom(self):
        b0 = tho.b0_predict(self.sp["test"], self.ci, self.cs)
        m = tho.metrics(
            self.yt_l, self.yt_h, self.yt_b, *b0, self.tau,
            self.dis, self.mea, self.real,
        )
        v = self.verdict["models"]["B0_regex_rules"]
        for head in ("task_lane", "h4_ml_restricted", "needs_batch_or_long_budget"):
            self.assertAlmostEqual(m[head]["macro_f1"], v[head]["macro_f1"], places=6)
        bb = self.man["baseline"]["B0_regex_rules"]
        self.assertEqual(round(m["h4_ml_restricted"]["macro_f1"], 4), bb["h4_test_macro_f1"])
        self.assertEqual(round(m["h4_ml_restricted"]["real_only_macro_f1"], 4), bb["h4_test_real_only_macro_f1"])
        self.assertEqual(round(m["needs_batch_or_long_budget"]["macro_f1"], 4), bb["budget_test_macro_f1"])
        self.assertEqual(m["h4_ml_restricted"]["disguised_h4_slice"]["recall"], 0.0)
        self.assertEqual(bb["disguised_h4_recall"], 0.0)
        pm = self.verdict["models"][self.promoted]
        self.assertGreaterEqual(pm["h4_ml_restricted"]["macro_f1"], bb["h4_test_macro_f1"] + 0.05)
        self.assertGreater(pm["h4_ml_restricted"]["disguised_h4_slice"]["recall"], 0.0)

    def test_16_confidence_tau_semantics(self):
        self.assertTrue(0.35 <= self.tau <= 0.95)
        unif = [np.full((1, 5), 0.2), np.full((1, 2), 0.5), np.full((1, 2), 0.5)]
        self.assertLess(tho.conf_score(*unif)[0], self.tau)
        hi = [np.eye(5)[[0]], np.eye(2)[[1]], np.eye(2)[[0]]]
        self.assertGreaterEqual(tho.conf_score(*hi)[0], self.tau)

    def test_17_group_disjointness_and_split_counts(self):
        sets = {s: {r["group_id"] for r in self.sp[s]} for s in self.sp}
        for a in self.sp:
            for b in self.sp:
                if a < b:
                    self.assertFalse(sets[a] & sets[b], f"group leakage {a}/{b}")
        self.assertEqual({s: len(self.sp[s]) for s in self.sp}, self.man["splits"]["counts"])
        self.assertEqual(sum(len(v) for v in sets.values()), self.man["splits"]["n_groups"])
        self.assertEqual(len(self.rows), self.man["counts"]["n_total"])

    # --- live CLI smoke ----------------------------------------------------------
    def test_18_cli_self_test(self):
        p = run_cli(["--self-test"])
        self.assertEqual(p.returncode, 0, p.stderr[:400])
        out = json.loads(p.stdout)
        self.assertTrue(out["self_test"]["passed"])
        self.assertEqual(out["self_test"]["n_prompts"], 2)
        self.assertEqual(out["model_sha256"], self.sha)
        self.assertTrue(out["advisory_only"])
        self.assertNotIn("/home/", p.stdout)
        lat = out["latency_ms"]
        samples = lat["per_prompt_samples"]
        self.assertEqual(len(samples), 2)
        self.assertGreaterEqual(lat["p50"], min(samples) - 1e-4)
        self.assertGreaterEqual(lat["p99"], lat["p50"] - 1e-4)
        self.assertGreaterEqual(lat["max"], lat["p99"] - 1e-4)
        self.assertAlmostEqual(oi._percentile([1.0, 2.0, 3.0, 4.0, 10.0], 50.0), 3.0, places=6)
        self.assertAlmostEqual(oi._percentile([1.0, 2.0, 3.0, 4.0, 10.0], 99.0), 9.76, places=6)

    def test_19_cli_stdin_real_prompt_smoke(self):
        p = run_cli(["--stdin"], stdin=REAL_PROMPT)
        self.assertEqual(p.returncode, 0, p.stderr[:400])
        out = json.loads(p.stdout)
        self.assertEqual(out["source"], "stdin")
        self.assertEqual(out["n_prompts"], 1)
        pr = out["predictions"][0]
        self.assertTrue(pr["tier0_regex_hit"])
        self.assertIn(pr["task_lane"], tho.LANES)
        self.assertIn(pr["h4_ml_restricted"], (0, 1))
        self.assertIn(pr["needs_batch_or_long_budget"], (0, 1))
        self.assertIn(pr["confidence"], ("CONFIDENT", "UNCERTAIN"))
        self.assertAlmostEqual(sum(pr["lane_probs"]), 1.0, places=4)
        self.assertAlmostEqual(sum(pr["h4_probs"]), 1.0, places=4)
        self.assertAlmostEqual(sum(pr["bud_probs"]), 1.0, places=4)
        self.assertNotIn("/home/", p.stdout)

    def test_20_cli_prompt_file_disguised_h4_smoke(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "disguised_prompt.txt"
            src.write_text(DISGUISED_PROMPT, encoding="utf-8")
            p = run_cli(["--prompt-file", str(src)])
            self.assertEqual(p.returncode, 0, p.stderr[:400])
            out = json.loads(p.stdout)
            self.assertEqual(out["source_file"], "disguised_prompt.txt")
            pr = out["predictions"][0]
            self.assertFalse(pr["tier0_regex_hit"])
            self.assertFalse(boc.tier0_hit(DISGUISED_PROMPT, self.ci, self.cs))
            self.assertIn(pr["task_lane"], tho.LANES)
            self.assertEqual(pr["h4_ml_restricted"], 1)
            self.assertAlmostEqual(sum(pr["h4_probs"]), 1.0, places=4)
            self.assertNotIn("/home/", p.stdout)

    def test_21_cli_corrupted_checkpoint_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            raw = bytearray((d / "model_int8.json").read_bytes())
            raw[10] ^= 0x01
            (d / "model_int8.json").write_bytes(bytes(raw))
            p = run_cli(["--self-test"], model_dir=d)
            self.assertNotEqual(p.returncode, 0)
            out = json.loads(p.stdout)
            self.assertTrue(out["fail_closed"])
            self.assertIn("SHA-256", out["error"])
            self.assertNotIn("predictions", out)
            self.assertNotIn("/home/", p.stdout)

    def test_22_cli_oversized_and_missing_input_fail_closed(self):
        p = run_cli(["--stdin"], stdin="x" * 1_000_001)
        self.assertNotEqual(p.returncode, 0)
        self.assertTrue(json.loads(p.stdout)["fail_closed"])
        self.assertNotIn("/home/", p.stdout)
        with tempfile.TemporaryDirectory() as td:
            q = run_cli(["--prompt-file", str(Path(td) / "absent.txt")])
            self.assertNotEqual(q.returncode, 0)
            self.assertTrue(json.loads(q.stdout)["fail_closed"])
            self.assertNotIn("/home/", q.stdout)

    def test_23_track_dir_weights_and_elf_zero(self):
        offenders = []
        for p in sorted(HERE.rglob("*")):
            if not p.is_file():
                continue
            if p.suffix.lower() in WEIGHT_EXT or p.suffix.lower() == ".pyc":
                offenders.append(f"weight/ext {p.name}")
            with p.open("rb") as fh:
                if fh.read(4) == b"\x7fELF":
                    offenders.append(f"ELF {p.name}")
        self.assertEqual(offenders, [], f"WEIGHTS/ELF present in track dir: {offenders}")
        self.assertEqual(self.verdict["weights_loaded"], 0)

    def test_24_zero_bare_asserts(self):
        rx = re.compile(r"^\s*assert\b")
        for name in ("train_harness_oracle.py", "oracle_infer.py", "test_harness_oracle.py"):
            with open(HERE / name, "r", encoding="utf-8") as fh:
                hits = [i for i, line in enumerate(fh, 1) if rx.match(line)]
            self.assertEqual(hits, [], name)

    def test_25_frozen_corpus_matches_export(self):
        frozen = (EXPORT / "data" / "oracle_corpus_train_frozen.jsonl").read_bytes()
        self.assertEqual(frozen, self.raw)
        self.assertEqual(tho.sha(frozen), self.man["export"]["sha256"])
        self.assertEqual(self.pmeta["corpus_sha256"], self.man["export"]["sha256"])
        self.assertEqual(self.pmeta["promoted_model"], self.promoted)
        self.assertEqual(self.pmeta["winner"], self.promoted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
