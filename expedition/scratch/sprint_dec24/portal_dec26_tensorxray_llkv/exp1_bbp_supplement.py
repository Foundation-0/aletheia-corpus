#!/usr/bin/env python3
"""EXP-1 supplementary post-hoc analysis (deterministic, R4-clean, CPU-only).

Complements exp1_bbp_cliff_check.py without touching its preregistered kill gate.
All correlations reuse exp1_bbp_cliff_check.spearman_perm (same 2000-shuffle
permutation test, deterministic per-test seeds, distinct seed tags).

Stage "cache" (instant, reads exp1_feature_table.json only):
  * rounded-vs-unrounded BBP: tensor-xray rounded top_svals to 5 decimals and
    s1/s2, s1/bulk to 3 decimals (PR to 2). Recompute within-down_proj Spearman
    vs tier1 LUT4 SQNR and vs IH4-minus-LUT4 gain for rounded variants and
    compare against unrounded (does the rounding bug change rho/p?).
  * global matched-control correlations across ALL W4 tensors
    (down_proj raw features + other_w4 rotated_h64 features, mirroring the
    tier1 rotate_down=False / rotate_other=True control) vs tier1 LUT4 SQNR
    and vs gain.
  * spectral rotation-invariance check: raw vs rotated_h64 spectral features
    (rotate_h64 right-multiplies by an orthogonal block-diag H64, so the
    singular spectrum -- and hence s1/s2, s1/bulk, PR, k95 -- is invariant;
    verified empirically to float64 precision).
  * BBP cliff-flag test: does s1/s2 >= 2.2 (or s1/bulk) flag Spark
    L35.down_proj (17.97 dB) / Nanbeige L21.down_proj (19.30 dB) within the
    down_proj population, and do cheaper entry statistics (kurtosis,
    max/RMS, col/row max/RMS) flag the cliff tensor better (rank-1)?

Stage "k95" (streams cached BF16 weights, raw variant only -- spectrum is
rotation-invariant): k95 = smallest k such that the top-k singular values
hold >= 95% of the Frobenius energy, for EVERY W4 matrix of both models;
Spearman within down_proj and global vs tier1 LUT4 SQNR and vs gain.
Cached to exp1_k95_table.json so replays are instant.
"""
import argparse
import gc
import json
import math
import os
import sys
import time
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
os.environ.setdefault("OMP_NUM_THREADS", str(min(16, os.cpu_count() or 1)))

PORTAL = Path(__file__).resolve().parent
sys.path.insert(0, str(PORTAL))

import numpy as np

import exp1_bbp_cliff_check as E

SUPP_OUT = PORTAL / "exp1_bbp_supplement.json"
K95_TABLE = PORTAL / "exp1_k95_table.json"

BBP_FEATURES = ["s1_over_s2", "s1_over_bulk"]
ROUND_VARIANTS = [("unrounded", None), ("round5", 5), ("round3", 3)]
PR_ROUND_VARIANTS = [("unrounded", None), ("round2", 2)]


def rnd(vec, nd):
    if nd is None:
        return list(vec)
    return [round(float(v), nd) for v in vec]


def stage_cache(table):
    out = {"schema": "exp1_bbp_supplement_v1", "cache_stage": {}}
    cache = out["cache_stage"]

    # ---- spectral rotation invariance (raw vs rotated_h64) ------------------
    inv = {}
    for name, m in table["models"].items():
        worst = 0.0
        worst_key = None
        for k, v in m["tensors"].items():
            for f in ("s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr", "top1_energy_frac"):
                a, b = v["raw"][f], v["rotated_h64"][f]
                d = abs(a - b) / max(abs(a), abs(b), 1e-300)
                if d > worst:
                    worst, worst_key = d, f"{k}/{f}"
        inv[name] = {"max_rel_diff": worst, "at": worst_key}
    cache["spectral_rotation_invariance"] = inv

    # ---- per-model correlation blocks ----------------------------------------
    cache["models"] = {}
    for name, m in table["models"].items():
        tensors = m["tensors"]
        down = sorted((k for k, v in tensors.items() if v["group"] == "down_proj"),
                      key=lambda k: (tensors[k]["layer"], k))
        other = sorted((k for k, v in tensors.items() if v["group"] == "other_w4"),
                       key=lambda k: (tensors[k]["layer"], k))
        allk = down + other

        def vec(keys, variant, feat):
            return [tensors[k][variant][feat] for k in keys]

        def tgt(keys, field):
            return [tensors[k][field] for k in keys]

        def matched_vec(keys, feat):
            # tier1 control: down_proj UNROTATED, other_w4 H64-ROTATED
            return [tensors[k]["raw" if tensors[k]["group"] == "down_proj" else "rotated_h64"][feat]
                    for k in keys]

        mo = {}
        # global matched control across ALL W4
        mo["global_matched"] = {}
        for f in E.PRIMARY_FEATURES + E.EXTRA_FEATURES:
            mo["global_matched"][f] = {
                "vs_tier1_lut4": E.corr_bundle(matched_vec(allk, f), tgt(allk, "tier1_lut4_sqnr_db"),
                                               f"SUPP|{name}|global_matched|{f}|tier1"),
                "vs_sqnr_gain": E.corr_bundle(matched_vec(allk, f), tgt(allk, "sqnr_gain_db"),
                                              f"SUPP|{name}|global_matched|{f}|gain"),
            }
        # within down_proj: rounded vs unrounded BBP (+PR) vs tier1 and gain
        mo["within_down_rounded"] = {}
        for f, variants in (("s1_over_s2", ROUND_VARIANTS), ("s1_over_bulk", ROUND_VARIANTS),
                            ("pr", PR_ROUND_VARIANTS)):
            mo["within_down_rounded"][f] = {}
            for vname, nd in variants:
                x = rnd(vec(down, "raw", f), nd)
                mo["within_down_rounded"][f][vname] = {
                    "vs_tier1_lut4": E.corr_bundle(x, tgt(down, "tier1_lut4_sqnr_db"),
                                                   f"SUPP|{name}|wd|{f}|{vname}|tier1"),
                    "vs_sqnr_gain": E.corr_bundle(x, tgt(down, "sqnr_gain_db"),
                                                  f"SUPP|{name}|wd|{f}|{vname}|gain"),
                }
        # ---- cliff-flag test --------------------------------------------------
        cliff_key = E.MODELS[name]["cliff_key"]
        ct = tensors[cliff_key]
        flag = {"key": cliff_key, "tier1_lut4_sqnr_db": ct["tier1_lut4_sqnr_db"],
                "tier2_ih4_sqnr_db": ct["tier2_ih4_sqnr_db"], "tests": {}}
        for f in ["s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr", "kurtosis",
                  "max_over_rms", "col_max_over_rms_max", "row_max_over_rms_max"]:
            vals = np.array([tensors[k]["raw"][f] for k in down])
            v = ct["raw"][f]
            flag["tests"][f] = {
                "value": v,
                "value_round5": round(v, 5),
                "pop_min": float(vals.min()), "pop_median": float(np.median(vals)),
                "pop_max": float(vals.max()),
                "rank_desc": int((vals > v).sum() + 1), "n": int(vals.size),
                "is_pop_max": bool(v >= vals.max()),
                "ge_2p2": bool(v >= 2.2),
            }
        # does the s1/s2 >= 2.2 threshold select low-SQNR down_proj tensors?
        thr = [(k, tensors[k]["raw"]["s1_over_s2"], tensors[k]["tier1_lut4_sqnr_db"])
               for k in down if tensors[k]["raw"]["s1_over_s2"] >= 2.2]
        rest = [tensors[k]["tier1_lut4_sqnr_db"] for k in down
                if tensors[k]["raw"]["s1_over_s2"] < 2.2]
        flag["s1s2_ge_2p2_selection"] = {
            "n_flagged": len(thr),
            "flagged": [{"key": k, "s1_over_s2": s, "tier1_lut4_sqnr_db": q} for k, s, q in thr],
            "mean_sqnr_flagged": (float(np.mean([q for _, _, q in thr])) if thr else None),
            "mean_sqnr_rest": float(np.mean(rest)) if rest else None,
            "cliff_among_flagged": any(k == cliff_key for k, _, _ in thr),
        }
        mo["cliff_flag_test"] = flag
        cache["models"][name] = mo

    E.write_json(SUPP_OUT, out)
    print(f"[supp:cache] wrote {SUPP_OUT}", flush=True)
    return out


def stage_k95(table, recompute=False):
    """k95 for every W4 matrix (raw; spectrum is rotation-invariant). Cached."""
    if K95_TABLE.is_file() and not recompute:
        print(f"[supp:k95] cache hit: {K95_TABLE}", flush=True)
        k95tab = json.loads(K95_TABLE.read_text())
    else:
        from safetensors import safe_open
        import torch
        torch.set_num_threads(min(16, os.cpu_count() or 1))
        k95tab = {"schema": "exp1_k95_table_v1", "models": {}}
        for name, m in table["models"].items():
            cfg = E.MODELS[name]
            keys = sorted(m["tensors"].keys())
            index = json.loads((cfg["snapshot"] / "model.safetensors.index.json").read_text())
            wmap = index["weight_map"]
            by_shard = {}
            for k in keys:
                by_shard.setdefault(wmap[k], []).append(k)
            vals = {}
            t0 = time.perf_counter()
            done = 0
            for shard in sorted(by_shard):
                with safe_open(str(cfg["snapshot"] / shard), framework="pt", device="cpu") as h:
                    for key in sorted(by_shard[shard]):
                        x = h.get_tensor(key).to(torch.float32).numpy().astype(np.float64)
                        mm, nn = x.shape
                        g = (x @ x.T) if mm <= nn else (x.T @ x)
                        ev = np.linalg.eigvalsh(g)[::-1]
                        ev = np.maximum(ev, 0.0)
                        del x, g
                        gc.collect()
                        tot = float(ev.sum())
                        E.require(tot > 0, f"{key}: zero energy")
                        c = np.cumsum(ev)
                        k95 = int(np.searchsorted(c, 0.95 * tot, side="left")) + 1
                        vals[key] = {"k95": k95, "min_dim": int(min(mm, nn))}
                        done += 1
                        if done % 20 == 0 or done == len(keys):
                            print(f"[supp:k95] {name} {done}/{len(keys)} "
                                  f"({time.perf_counter()-t0:.1f}s)", flush=True)
            k95tab["models"][name] = {"k95": vals}
            print(f"[supp:k95] {name} done: {len(vals)} matrices", flush=True)
        E.write_json(K95_TABLE, k95tab)
        print(f"[supp:k95] wrote {K95_TABLE} sha256={E.sha256_file(K95_TABLE)}", flush=True)

    # correlate k95 (raw == rotated, spectrum invariant) within down and global
    res = {"schema": "exp1_k95_analysis_v1", "models": {}}
    for name, m in table["models"].items():
        tensors = m["tensors"]
        k95 = k95tab["models"][name]["k95"]
        down = sorted((k for k, v in tensors.items() if v["group"] == "down_proj"),
                      key=lambda k: (tensors[k]["layer"], k))
        allk = sorted(tensors.keys())

        def kv(keys):
            return [k95[k]["k95"] for k in keys]

        def tv(keys, field):
            return [tensors[k][field] for k in keys]

        res["models"][name] = {
            "within_down_proj": {
                "vs_tier1_lut4": E.corr_bundle(kv(down), tv(down, "tier1_lut4_sqnr_db"),
                                               f"SUPP|{name}|k95|wd|tier1"),
                "vs_sqnr_gain": E.corr_bundle(kv(down), tv(down, "sqnr_gain_db"),
                                              f"SUPP|{name}|k95|wd|gain"),
            },
            "global_all_w4": {
                "vs_tier1_lut4": E.corr_bundle(kv(allk), tv(allk, "tier1_lut4_sqnr_db"),
                                               f"SUPP|{name}|k95|global|tier1"),
                "vs_sqnr_gain": E.corr_bundle(kv(allk), tv(allk, "sqnr_gain_db"),
                                              f"SUPP|{name}|k95|global|gain"),
            },
            "cliff_k95": {
                "key": E.MODELS[name]["cliff_key"],
                "k95": k95[E.MODELS[name]["cliff_key"]]["k95"],
                "down_pop_min": min(k95[k]["k95"] for k in down),
                "down_pop_max": max(k95[k]["k95"] for k in down),
                "down_pop_median": float(np.median([k95[k]["k95"] for k in down])),
            },
        }
    E.write_json(PORTAL / "exp1_k95_analysis.json", res)
    print(f"[supp:k95] wrote {PORTAL / 'exp1_k95_analysis.json'}", flush=True)
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", default="all", choices=["cache", "k95", "all"])
    ap.add_argument("--recompute", action="store_true")
    args = ap.parse_args()

    E.require(E.FEATURE_TABLE.is_file(), "missing feature table; run exp1 features first")
    table = json.loads(E.FEATURE_TABLE.read_text())
    if args.stage in ("cache", "all"):
        stage_cache(table)
    if args.stage in ("k95", "all"):
        stage_k95(table, recompute=args.recompute)


if __name__ == "__main__":
    main()
