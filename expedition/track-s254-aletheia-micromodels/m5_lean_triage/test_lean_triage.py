#!/usr/bin/env python3
"""Track S254 M5b — aletheia-lean-triage verification suite (0 bare asserts).

Covers: SHA-256 / meta joint-swap fail-closed, config.json hash fail-closed on tamper outside
the meta keys, exact id-aligned re-derivation of the exported held-out test predictions from
the shipped INT8 and FP32 checkpoints (<=1e-4), INT8<->FP32 label agreement (>=98%) plus
per-head (tier AND family) max prob error, honest val-argmax promotion, R5 shuffled-label null
collapse, quarantine + track/source-file disjointness + independent signature oracle, verdict
metric/KG recomputation, live CLI
--lean-file / --stdin / --self-test smoke, oversized-input fail-closed, and WEIGHTS=0 /
ELF=0 in the track directory. Advisory only: Tier-0 Lean kernel is the accept authority.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")
_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE))

import numpy as np
import torch

import build_lean_corpus as blc
import train_lean_triage as tlt

torch.set_num_threads(4)
HERE = _HERE
EXPORT = tlt.EXPORT
INFER = HERE / "lean_triage_infer.py"
WEIGHT_EXT = {".pt", ".pth", ".bin", ".safetensors", ".so", ".npy", ".npz", ".onnx", ".gguf", ".dylib", ".dll"}


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def run_cli(args, stdin=None, model_dir=None):
    cmd = [sys.executable, "-I", "-B", str(INFER)] + args
    if model_dir is not None:
        cmd += ["--model-dir", str(model_dir)]
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="4", MKL_NUM_THREADS="4")
    return subprocess.run(cmd, input=stdin, capture_output=True, text=True, timeout=300, env=env)


def copy_export(dst):
    for name in ("config.json", "model_int8.json", "model_fp32.json", "SHA256SUMS"):
        (dst / name).write_bytes((EXPORT / name).read_bytes())
    return dst


def resign_config(d):
    """Re-sign config.json in SHA256SUMS so a test reaches the meta/config cross-check itself."""
    p = d / "SHA256SUMS"
    h = tlt.sha((d / "config.json").read_bytes())
    p.write_text("".join(f"{h if n == 'config.json' else old}  {n}\n"
                         for old, n in (l.split(None, 1) for l in p.read_text().splitlines() if l.strip())))


class TestLeanTriage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.man, cls.rows, cls.sp, cls.q = tlt.load_corpus()
        cls.model, cls.cfg, cls.meta, cls.sha = tlt.load_model()
        cls.verdict = json.loads((HERE / "STAGE_M5_VERDICT.json").read_text())
        lines = (EXPORT / "test_predictions_aligned.jsonl").read_text().splitlines()
        cls.pmeta = json.loads(lines[0])["_meta"]
        cls.preds = [json.loads(l) for l in lines[1:]]
        cls.fp32 = json.loads((EXPORT / "model_fp32.json").read_text())
        cls.promoted = cls.cfg["promoted"]
        cls.px = "x_b1" if cls.promoted == "B1_tfidf_linear" else "x"
        xb, xb1 = [], []
        for r in cls.sp["test"]:
            a, b = tlt.featurize_text(r["goal_text"], cls.cfg)
            xb.append(a)
            xb1.append(b)
        cls.X, cls.X_b1 = torch.cat(xb, 0), torch.cat(xb1, 0)
        cls.Xin = cls.X_b1 if cls.px == "x_b1" else cls.X
        cls.pt_i, cls.pf_i, cls.pl_i = tlt.predict(cls.model, cls.Xin)
        cls.yt = np.array([tlt.TIERS.index(r["proof_tier"]) for r in cls.sp["test"]], np.int64)
        cls.yf = np.array([tlt.FAMS.index(r["tactic_family"]) for r in cls.sp["test"]], np.int64)
        cls.yl = np.array([r["proof_lines_log1p"] for r in cls.sp["test"]], np.float32)
        cls.fp_model = {"B1_tfidf_linear": tlt.LinearHead, "B2_dense_mlp": tlt.DenseMLP,
                        "M5_ergo_micro_moe": tlt.ErgoMoE}[cls.promoted]()
        cls.fp_model.load_state_dict({k: torch.tensor(v, dtype=torch.float32) for k, v in cls.fp32["state"].items()})
        cls.fp_model.eval()
        cls.pt_f, cls.pf_f, cls.pl_f = tlt.predict(cls.fp_model, cls.Xin)

    # --- integrity / fail-closed -------------------------------------------------
    def test_01_export_sha256sums_complete(self):
        sums = dict((n.lstrip("*"), h) for h, n in
                    (l.split(None, 1) for l in (EXPORT / "SHA256SUMS").read_text().splitlines() if l.strip()))
        for name in ("model_int8.json", "model_fp32.json", "config.json", "test_predictions_aligned.jsonl",
                     "data/lean_triage_corpus.jsonl"):
            self.assertIn(name, sums, f"SHA256SUMS missing {name}")
            self.assertEqual(tlt.sha((EXPORT / name).read_bytes()), sums[name], f"SHA mismatch {name}")
        self.assertEqual(sums["model_int8.json"], self.cfg["int8_sha256"])
        self.assertEqual(sums["model_fp32.json"], self.cfg["fp32_sha256"])
        self.assertEqual(sums["data/lean_triage_corpus.jsonl"], self.man["corpus_sha256"])

    def test_02_load_model_sha_and_meta_verified(self):
        self.assertEqual(self.sha, self.cfg["int8_sha256"])
        for k in ("params", "promoted", "promoted_seed", "schema_version", "corpus_sha256", "route_tau"):
            self.assertEqual(self.meta[k], self.cfg[k], f"meta/config drift on {k}")
        self.assertEqual(self.meta["params"], sum(v.numel() for v in self.model.state_dict().values()))
        self.assertEqual(self.meta["corpus_sha256"], self.man["corpus_sha256"])

    def test_03_corrupted_checkpoint_sha_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            raw = bytearray((d / "model_int8.json").read_bytes())
            raw[len(raw) // 2] ^= 0x01
            (d / "model_int8.json").write_bytes(bytes(raw))
            with self.assertRaises(RuntimeError) as cm:
                tlt.load_model(d)
            self.assertIn("SHA-256", str(cm.exception))

    def test_04_corrupted_sha256sums_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            txt = (d / "SHA256SUMS").read_text().replace(self.cfg["int8_sha256"], "0" * 64)
            (d / "SHA256SUMS").write_text(txt)
            with self.assertRaises(RuntimeError) as cm:
                tlt.load_model(d)
            self.assertIn("SHA-256", str(cm.exception))

    def test_05_meta_config_joint_swap_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            cfg = json.loads((d / "config.json").read_text())
            cfg["promoted_seed"] = int(cfg["promoted_seed"]) + 1
            cfg["route_tau"] = float(cfg["route_tau"]) + 0.01
            (d / "config.json").write_text(json.dumps(cfg, indent=1, sort_keys=True))
            resign_config(d)
            with self.assertRaises(RuntimeError) as cm:
                tlt.load_model(d)
            self.assertIn("meta/config mismatch", str(cm.exception))

    def test_06_oversized_input_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            (d / "model_int8.json").write_bytes(b"x" * 64_000_001)
            with self.assertRaises(RuntimeError) as cm:
                tlt.load_model(d)
            self.assertIn("too large", str(cm.exception))

    # --- exact aligned re-derivation --------------------------------------------
    def test_07_int8_live_rederivation_le_1em4(self):
        self.assertEqual(len(self.preds), len(self.sp["test"]))
        self.assertEqual(self.pmeta["n_test"], len(self.sp["test"]))
        worst = 0.0
        for i, row in enumerate(self.preds):
            self.assertEqual(row["id"], self.sp["test"][i]["id"], "prediction id misalignment")
            m = row["models"][self.promoted + "_int8"]
            for key, live in (("tier_probs", self.pt_i), ("fam_probs", self.pf_i)):
                err = float(np.abs(np.array(m[key], np.float64) - np.round(live[i], 6)).max())
                worst = max(worst, err)
                self.assertLessEqual(err, 1e-4, f"{key} re-derivation drift {err} at {row['id']}")
            self.assertLessEqual(abs(m["lines_pred"] - round(float(self.pl_i[i]), 6)), 1e-4)
            self.assertEqual(m["tier_pred"], tlt.TIERS[int(np.round(self.pt_i[i], 6).argmax())])
            self.assertEqual(m["fam_pred"], tlt.FAMS[int(np.round(self.pf_i[i], 6).argmax())])
            self.assertEqual(m["route_pred"], tlt.ROUTES[int(tlt.route_pred(np.round(self.pt_i[i:i + 1], 6), self.meta["route_tau"])[0])])
        self.assertLessEqual(worst, 1e-4)

    def test_08_fp32_live_rederivation_le_1em4(self):
        for i, row in enumerate(self.preds):
            m = row["models"][self.promoted]
            self.assertLessEqual(float(np.abs(np.array(m["tier_probs"]) - np.round(self.pt_f[i], 6)).max()), 1e-4)
            self.assertLessEqual(float(np.abs(np.array(m["fam_probs"]) - np.round(self.pf_f[i], 6)).max()), 1e-4)

    def test_09_int8_fp32_label_agreement_ge_98pct(self):
        a = (np.round(self.pt_f, 6).argmax(1) == np.round(self.pt_i, 6).argmax(1))
        b = (np.round(self.pf_f, 6).argmax(1) == np.round(self.pf_i, 6).argmax(1))
        agree = float((a & b).mean())
        self.assertGreaterEqual(agree, 0.98)
        self.assertAlmostEqual(agree, self.verdict["int8_fp32"]["label_agreement"], places=6)
        err_t = float(np.abs(np.round(self.pt_f, 6) - np.round(self.pt_i, 6)).max())
        err_f = float(np.abs(np.round(self.pf_f, 6) - np.round(self.pf_i, 6)).max())
        self.assertLessEqual(err_t, 0.05)
        self.assertLessEqual(err_f, 0.05)
        rec = self.verdict["int8_fp32"]
        self.assertAlmostEqual(rec.get("max_abs_err_tier_probs", rec.get("max_abs_err")), err_t, places=9)
        if "max_abs_err_fam_probs" in rec:
            self.assertAlmostEqual(rec["max_abs_err_fam_probs"], err_f, places=9)

    def test_10_verdict_metrics_recompute_from_aligned_preds(self):
        tau = self.verdict["route_tau"]
        for name, m in self.verdict["models"].items():
            if name.endswith("_int8"):
                pt, pf, pl = self.pt_i, self.pf_i, self.pl_i
            elif name == self.promoted:
                pt, pf, pl = self.pt_f, self.pf_f, self.pl_f
            else:
                rows = [r["models"][name] for r in self.preds]
                pt = np.array([r["tier_probs"] for r in rows], np.float64)
                pf = np.array([r["fam_probs"] for r in rows], np.float64)
                pl = np.array([r["lines_pred"] for r in rows], np.float64)
            got = tlt.metrics(self.yt, pt, self.yf, pf, self.yl, pl, tau)
            for head in ("proof_tier", "tactic_family"):
                for stat in ("macro_f1", "accuracy", "macro_auroc"):
                    self.assertAlmostEqual(got[head][stat], m[head][stat], places=5,
                                           msg=f"{name}.{head}.{stat} verdict drift")
            self.assertAlmostEqual(got["proof_lines_log1p"]["mae"], m["proof_lines_log1p"]["mae"], places=5)
            self.assertAlmostEqual(got["route"]["macro_f1"], m["route"]["macro_f1"], places=5)

    # --- honest promotion / null / leakage --------------------------------------
    def test_11_promotion_is_val_argmax_zero_cherry_pick(self):
        sv = self.verdict["seed_val_macro_f1"]
        best = {}
        for k, v in sv.items():
            name = k.split(":seed")[0]
            if name not in best or v > best[name][0]:
                best[name] = (v, k)
        winner = max(best, key=lambda k: best[k][0])
        self.assertEqual(self.verdict["promoted"], winner)
        self.assertEqual(self.promoted, winner)
        self.assertAlmostEqual(self.verdict["promoted_val_mean_macro_f1"], best[winner][0], places=9)
        if winner != "B1_tfidf_linear":
            self.assertEqual(f"{winner}:seed{self.verdict['promoted_seed']}", best[winner][1])
        self.assertEqual(sorted(self.verdict["params"]), sorted(["B1_tfidf_linear", "B2_dense_mlp", "M5_ergo_micro_moe"]))
        for name in ("B2_dense_mlp", "M5_ergo_micro_moe"):
            self.assertEqual(sorted(k for k in sv if k.startswith(name + ":seed")),
                             sorted(f"{name}:seed{s}" for s in tlt.SEEDS))

    def test_12_r5_shuffled_label_null_collapses(self):
        nm = self.verdict["models"]["R5_null"]["proof_tier"]["macro_f1"]
        pm = self.verdict["models"][self.promoted]["proof_tier"]["macro_f1"]
        self.assertLess(nm, 0.45)
        self.assertLess(nm, pm - 0.10)
        self.assertTrue(self.verdict["kg"]["KG-3"]["null_collapses"])

    def test_13_quarantine_absent_and_track_disjoint(self):
        qids = set(self.q["ids"])
        self.assertEqual(self.q["n_total"], len(qids))
        self.assertEqual(self.verdict["r5_quarantine"]["ids"], self.q["ids"])
        kept_ids = {r["id"] for r in self.preds}
        self.assertEqual(kept_ids & qids, set())
        self.assertEqual(len(self.preds), len(self.sp["test"]))
        sets = {s: {r["track_group"] for r in self.sp[s]} for s in self.sp}
        for a, b in (("train", "val"), ("train", "test"), ("val", "test")):
            self.assertEqual(sets[a] & sets[b], set(), f"track leakage {a}/{b}")
        for r in self.sp["test"]:
            self.assertFalse(tlt.r5_leak(r["goal_text"]), f"R5 leak retained: {r['id']}")

    def test_14_kg_gates_recompute_from_verdict(self):
        v = self.verdict
        pm, b0 = v["models"][v["promoted"]], v["models"]["B0_length_heur"]
        k1, k2, k3 = v["kg"]["KG-1"], v["kg"]["KG-2"], v["kg"]["KG-3"]
        self.assertEqual(k1["tier_lift_ge_0.05"], pm["proof_tier"]["macro_f1"] >= b0["proof_tier"]["macro_f1"] + 0.05)
        self.assertEqual(k1["family_lift_ge_0.05"], pm["tactic_family"]["macro_f1"] >= b0["tactic_family"]["macro_f1"] + 0.05)
        self.assertEqual(k1["lines_mae_le_b0"], pm["proof_lines_log1p"]["mae"] <= b0["proof_lines_log1p"]["mae"])
        self.assertEqual(k2["int8_le_4mib"], v["int8_mib"] <= 4.0)
        self.assertEqual(k2["p99_lt_3ms"], v["latency_ms"]["p99"] < 3.0)
        self.assertEqual(k2["agreement_ge_0.98"], v["int8_fp32"]["label_agreement"] >= 0.98)
        self.assertEqual(k2["train_le_60s"], v["train_wall_seconds"] <= 60.0)
        self.assertEqual(k2["gpu"], 0)
        for name, kg in (("KG-1", k1), ("KG-2", k2), ("KG-3", k3)):
            self.assertEqual(kg["pass"], all(x for x in kg.values() if isinstance(x, bool)), f"{name} pass drift")
        self.assertLessEqual(v["int8_mib"], 4.0)
        self.assertEqual(v["weights_loaded"], 0)

    def test_15_route_tau_semantics(self):
        tau = self.meta["route_tau"]
        self.assertTrue(0.35 <= tau <= 0.95)
        unif = np.full((1, 3), 1.0 / 3.0)
        got = tlt.ROUTES[int(tlt.route_pred(unif, tau)[0])]
        self.assertEqual(got, "UNCERTAIN" if tau > 1.0 / 3.0 else "ESCALATE_FRONTIER")
        hi = np.array([[0.0, 0.0, 1.0]])
        self.assertEqual(tlt.ROUTES[int(tlt.route_pred(hi, tau)[0])], "ESCALATE_FRONTIER")
        triv = np.array([[1.0, 0.0, 0.0]])
        self.assertEqual(tlt.ROUTES[int(tlt.route_pred(triv, tau)[0])], "ROUTE_PROVER_05B")

    # --- live CLI smoke ----------------------------------------------------------
    def test_16_cli_lean_file_smoke(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "Smoke.lean"
            src.write_text(
                "namespace Smoke\n"
                "theorem easy (n : Nat) : n + 0 = n := by simp\n"
                "theorem mid (a b : Nat) (h : a <= b) : a + 1 <= b + 1 := by omega\n"
                "theorem hard (n : Nat) : Finset.sum (Finset.range n) (fun i => i) = n * (n - 1) / 2 := by\n"
                "  induction n with\n  | zero => simp\n  | succ k ih => simp_all [Finset.sum_range_succ]; ring\n"
                "end Smoke\n", encoding="utf-8")
            p = run_cli(["--lean-file", str(src)])
            self.assertEqual(p.returncode, 0, p.stderr[:400])
            out = json.loads(p.stdout)
            self.assertEqual(out["n_theorems"], 3)
            self.assertEqual(out["model_sha256"], self.sha)
            self.assertEqual(out["source_file"], "Smoke.lean")
            self.assertTrue(out["advisory_only"])
            self.assertNotIn("/home/", p.stdout)
            for th in out["theorems"]:
                self.assertIn(th["proof_tier"], tlt.TIERS)
                self.assertIn(th["tactic_family"], tlt.FAMS)
                self.assertIn(th["route"], tlt.ROUTES)
                self.assertAlmostEqual(sum(th["p_tier"]), 1.0, places=4)
                self.assertAlmostEqual(sum(th["p_family"]), 1.0, places=4)
                self.assertNotIn(":=", th["theorem_name"])
            self.assertEqual(out["theorems"][2]["full_name"], "Smoke.hard")

    def test_17_cli_self_test(self):
        p = run_cli(["--self-test"])
        self.assertEqual(p.returncode, 0, p.stderr[:400])
        out = json.loads(p.stdout)
        self.assertTrue(out["self_test"]["passed"])
        self.assertEqual(out["self_test"]["n_parsed"], 3)
        self.assertEqual(out["model_sha256"], self.sha)
        self.assertNotIn("/home/", p.stdout)

    def test_18_cli_stdin_smoke(self):
        p = run_cli(["--stdin"], stdin="theorem stdin_ok : 1 = 1 := rfl\n")
        self.assertEqual(p.returncode, 0, p.stderr[:400])
        out = json.loads(p.stdout)
        self.assertEqual(out["source"], "stdin")
        self.assertEqual(out["n_theorems"], 1)
        self.assertIsNone(out["source_file"])
        self.assertNotIn("/home/", p.stdout)

    def test_19_cli_corrupted_sha_fail_closed(self):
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
            self.assertNotIn("theorems", out)
            self.assertNotIn("/home/", p.stdout)

    def test_20_cli_oversized_and_missing_input_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            big = Path(td) / "Big.lean"
            big.write_text("theorem t : 1 = 1 := rfl\n" + "-- pad\n" * 200000, encoding="utf-8")
            p = run_cli(["--lean-file", str(big)])
            self.assertNotEqual(p.returncode, 0)
            self.assertTrue(json.loads(p.stdout)["fail_closed"])
            self.assertNotIn("/home/", p.stdout)
            q = run_cli(["--lean-file", str(Path(td) / "absent.lean")])
            self.assertNotEqual(q.returncode, 0)
            self.assertTrue(json.loads(q.stdout)["fail_closed"])
            self.assertNotIn("/home/", q.stdout)

    def test_21_track_dir_weights_and_elf_zero(self):
        offenders = []
        for p in sorted(HERE.rglob("*")):
            if not p.is_file():
                continue
            if p.suffix.lower() in WEIGHT_EXT:
                offenders.append(f"weight/ext {p.name}")
            with p.open("rb") as fh:
                if fh.read(4) == b"\x7fELF":
                    offenders.append(f"ELF {p.name}")
        self.assertEqual(offenders, [], f"WEIGHTS/ELF present in track dir: {offenders}")
        self.assertEqual(self.verdict["weights_loaded"], 0)

    def test_22_b0_baseline_replication_and_headroom(self):
        b0 = tlt.b0_predict(self.sp)
        m = tlt.metrics(self.yt, b0[0], self.yf, b0[1], self.yl, b0[2], self.meta["route_tau"])
        v = self.verdict["models"]["B0_length_heur"]
        self.assertAlmostEqual(m["proof_tier"]["macro_f1"], v["proof_tier"]["macro_f1"], places=6)
        self.assertAlmostEqual(m["tactic_family"]["macro_f1"], v["tactic_family"]["macro_f1"], places=6)
        self.assertAlmostEqual(m["proof_lines_log1p"]["mae"], v["proof_lines_log1p"]["mae"], places=6)

    # --- blinded-audit P1/P2 closures --------------------------------------------
    def test_23_config_tamper_outside_meta_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            d = copy_export(Path(td))
            cfg = json.loads((d / "config.json").read_text())
            cfg["vocab"] = list(reversed(cfg["vocab"]))
            cfg["idf"] = [float(v) + 1.0 for v in cfg["idf"]]
            cfg["num_std"] = [float(v) * 2.0 for v in cfg["num_std"]]
            (d / "config.json").write_text(json.dumps(cfg, indent=1, sort_keys=True))
            with self.assertRaises(RuntimeError) as cm:
                tlt.load_model(d)
            self.assertIn("config.json SHA-256", str(cm.exception))
            p = run_cli(["--self-test"], model_dir=d)
            self.assertNotEqual(p.returncode, 0)
            out = json.loads(p.stdout)
            self.assertTrue(out["fail_closed"])
            self.assertIn("config.json SHA-256", out["error"])
            self.assertNotIn("theorems", out)
            self.assertNotIn("/home/", p.stdout)

    def test_24_file_level_split_disjointness(self):
        pair = {s: {(r["track_group"], r["file"]) for r in self.sp[s]} for s in self.sp}
        rel = {s: {r["file"] for r in self.sp[s]} for s in self.sp}
        full = {s: {(r["track_group"], r["file"]) for r in self.rows if r["split"] == s} for s in self.sp}
        for a, b in (("train", "val"), ("train", "test"), ("val", "test")):
            self.assertEqual(pair[a] & pair[b], set(), f"source-file leakage {a}/{b}")
            self.assertEqual(rel[a] & rel[b], set(), f"source-relpath leakage {a}/{b}")
            self.assertEqual(full[a] & full[b], set(), f"corpus file leakage {a}/{b}")
        owner = {}
        for r in self.rows:
            key = (r["track_group"], r["file"])
            self.assertEqual(owner.setdefault(key, r["split"]), r["split"], f"file spans splits: {key}")
        self.assertEqual(len(owner), self.man["n_files"])
        self.assertEqual(sum(len(v) for v in full.values()), len(owner))

    def test_25_r5_independent_signature_oracle(self):
        qids = set(self.q["ids"])
        flagged = set()
        for r in self.rows:
            g = r["goal_text"]
            self.assertNotIn(":=", g, f"assignment survived the signature split: {r['id']}")
            if set(blc._TOKEN_RE.findall(g)) & {"by", "sorry", "admit", "sorryAx"}:
                flagged.add(r["id"])
            self.assertEqual(blc.goal_features(g), r["features"], f"features not from shipped signature: {r['id']}")
        self.assertEqual(flagged & qids, flagged, "independent oracle flagged a row that was not quarantined")
        kept = {r["id"] for r in self.rows} - qids
        self.assertEqual(flagged & kept, set(), "R5 leak retained under the independent oracle")
        self.assertEqual(len(kept), len(self.rows) - self.q["n_total"])
        self.assertEqual(len(kept), sum(len(v) for v in self.sp.values()))


if __name__ == "__main__":
    unittest.main(verbosity=2)
