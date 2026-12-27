#!/usr/bin/env python3
"""EXP-1 (CPU-only): Do tensor-xray spectral forensics (BBP / PR / kurtosis)
predict the SphereMap-v2 Tier-1 LUT4 down_proj SQNR cliff before quantization?

Falsifiable transfer test on cached BF16 checkpoints + live SQNR receipts for
XHToken/Spark-X2.6-4B and Nanbeige/Nanbeige4.3-3B.

Safety/hygiene (K-06, WEIGHTS=0, R4):
  * CUDA_VISIBLE_DEVICES="" and HF_HUB_OFFLINE=1 are forced in-process before
    any torch import; zero network, zero downloads.
  * BF16 weights are read-only from the HF cache snapshots; NO weight files are
    written anywhere (only scalar feature/result JSON in this portal dir).
  * RAM bounded: one tensor at a time (float64 copy + Gram + eigh workspace),
    deleted immediately with gc.collect() after each tensor.
  * Zero bare `assert`s (R4); require() raises SystemExit with a message.
  * R4 parity: `analyze` is deterministic and is re-run under
    `-I -B`, `-I -O -B`, `-I -B -W error` (stage `r4`) with identical
    canonical SHA256, plus a bitwise feature-recomputation check on a
    verification subset (all down_proj + stratified other_w4 sample).

Feature definitions (exact, UNROUNDED -- fixes tensor-xray's rounding of
PR to 2 decimals, top_svals to 5 decimals, s1/s2 and s1/bulk to 3 decimals):
  * Spectrum: exact full singular-value spectrum via float64 Gram
    eigendecomposition on the smaller dimension (same method as
    tensor_xray.svd_spectrum_summary, but unrounded and float64 throughout).
  * s1_over_s2      = sigma_1 / sigma_2                       (BBP top gap)
  * s1_over_bulk    = sigma_1 / median(full nonzero spectrum) (prompt definition)
  * s1_over_bulk_tx = sigma_1 / median(sigma_5..sigma_8)     (tensor-xray's
                       compute_bbp_spike_metrics bulk edge, unrounded)
  * pr              = (sum sigma_i^2)^2 / sum sigma_i^4       (participation ratio)
  * kurtosis        = excess (Fisher) kurtosis of entries     (m4/var^2 - 3)
  * max_over_rms    = max|W| / RMS(W)
  * col_max_over_rms_max/mean = max/mean over columns j of
                       (max_i |W_ij| / RMS(W_:j))             (channel spikes)
  * row_max_over_rms_max/mean = same over rows.

Matched control: Tier-1 LUT4 quantizes down_proj UNROTATED
(rotate_h64_down_proj=False) and all other W4 matrices H64-ROTATED
(rotate_h64_other_w4=True); Tier-2 IH-4 rotates everything. We therefore
compute every feature twice per W4 matrix -- on the raw BF16 W and on the
exact fwht_64 rotation replicated from quant_core.py -- and correlate
raw-features for down_proj and rotated-features for other_w4 against
tier1_lut4_sqnr_db, so rotate_down=False is never confounded with intrinsic
weight geometry. The preregistered kill gate runs within down_proj ONLY
(36 Spark + 22 Nanbeige, zero rotation confound).

Stages:
  features  stream all W4 matrices, write exp1_feature_table.json (cached)
  analyze   feature table + SQNR -> correlations, permutation tests, kill gate
  verify    bitwise feature recomputation on the verification subset
  r4        3x interpreter-parity analyze runs + verify, merged into results
  all       features (if uncached) -> analyze -> r4
"""
import argparse
import gc
import hashlib
import json
import math
import os
import platform
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# --- forced safety env, before any heavy import (K-06) ---------------------
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
os.environ.setdefault("OMP_NUM_THREADS", str(min(16, os.cpu_count() or 1)))

import numpy as np
from scipy.stats import rankdata

PORTAL = Path(__file__).resolve().parent
HOME = Path.home()
FEATURE_TABLE = PORTAL / "exp1_feature_table.json"
RESULTS = PORTAL / "exp1_bbp_cliff_results.json"

N_PERM = 2000                      # preregistered permutation shuffles
PERM_SEED_TAG = "EXP1-BBP-CLIFF-20261226"  # deterministic per-test seeds
GATE_RHO = 0.50                    # preregistered kill gate
GATE_P = 0.01
CHUNK_ROWS = 2048                  # bounded-RAM moment accumulation

SPARK_REV = "12ccdad6047e5a42fc84915b73ec854b50b6cba5"
NANB_REV = "1839e48bbb22c1991b1b7ff53122a26d981fc82d"

MODELS = {
    "spark_x26_4b": {
        "hf_repo": "XHToken/Spark-X2.6-4B",
        "revision": SPARK_REV,
        "snapshot": HOME / ".cache/huggingface/hub/models--XHToken--Spark-X2.6-4B/snapshots" / SPARK_REV,
        "receipt": PORTAL.parent / "spark_x26_v2_release/metrics/spark_x26_v2_eval_receipt.json",
        "manifest_t1": HOME / "hf-releases/spark-x2.6-4b-spheremap-v2/tier1_ane_sm86/quant_manifest.json",
        "manifest_t2": HOME / "hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/quant_manifest.json",
        "receipt_sqnr_path": None,          # spark receipt has no per-tensor table
        "manifest_sqnr_key": "per_layer_sqnr_db",
        "w8_keys": {"model.embedding.weight"},
        "cliff_key": "model.layers.35.mlp.down_proj.weight",
        "expected_w4": 180,
        "expected_down": 36,
    },
    "nanbeige43_3b": {
        "hf_repo": "Nanbeige/Nanbeige4.3-3B",
        "revision": NANB_REV,
        "snapshot": HOME / ".cache/huggingface/hub/models--Nanbeige--Nanbeige4.3-3B/snapshots" / NANB_REV,
        "receipt": PORTAL.parent / "nanbeige43_v2_release/metrics/nanbeige43_v2_eval_receipt.json",
        "manifest_t1": HOME / "hf-releases/nanbeige4.3-3b-spheremap-v2/tier1_ane_sm86/quant_manifest.json",
        "manifest_t2": HOME / "hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/quant_manifest.json",
        "receipt_sqnr_path": ("arms", "tier1_ane_sm86", "per_tensor_sqnr_db"),
        "receipt_sqnr_path_t2": ("arms", "tier2_cuda_metal_ih4", "per_tensor_sqnr_db"),
        "manifest_sqnr_key": "per_tensor_sqnr_db",
        "w8_keys": {"model.embed_tokens.weight", "lm_head.weight"},
        "cliff_key": "model.layers.21.mlp.down_proj.weight",
        "expected_w4": 154,
        "expected_down": 22,
    },
}

PRIMARY_FEATURES = [
    "s1_over_s2", "s1_over_bulk", "pr",
    "kurtosis", "max_over_rms",
    "col_max_over_rms_max", "row_max_over_rms_max",
]
EXTRA_FEATURES = [
    "s1_over_bulk_tx", "top1_energy_frac", "pr_over_min_dim",
    "col_max_over_rms_mean", "row_max_over_rms_mean",
]
SPECTRAL_PREDICTORS = ["s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr"]
ENTRY_PREDICTORS = ["kurtosis", "max_over_rms", "col_max_over_rms_max", "row_max_over_rms_max"]


def require(cond, msg):
    """R4: zero bare asserts -- every check fails with an explicit message."""
    if not cond:
        raise SystemExit(f"REQUIRE FAILED: {msg}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def write_json(path, obj):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(obj, indent=1, sort_keys=True, allow_nan=False) + "\n")
    tmp.replace(path)


def layer_of(key):
    import re
    m = re.search(r"layers\.(\d+)\.", key)
    return int(m.group(1)) if m else -1


def is_down(key):
    return ".mlp.down_proj." in key


# ---------------------------------------------------------------------------
# SQNR loading (per-tensor Tier-1 LUT4 and Tier-2 IH-4)
# ---------------------------------------------------------------------------
def _dig(obj, path):
    for p in path:
        obj = obj[p]
    return obj


def load_sqnr(model_cfg):
    """Return (tier1_table, tier2_table, sources). Receipt first, manifest fallback."""
    sources = {}
    tables = {}
    for tier, manifest_key, receipt_path in (
        ("tier1_lut4", "manifest_t1", model_cfg.get("receipt_sqnr_path")),
        ("tier2_ih4", "manifest_t2", model_cfg.get("receipt_sqnr_path_t2") or model_cfg.get("receipt_sqnr_path")),
    ):
        table, src = None, None
        if receipt_path and model_cfg["receipt"].is_file():
            try:
                receipt = json.loads(model_cfg["receipt"].read_text())
                cand = _dig(receipt, receipt_path)
                if isinstance(cand, dict) and cand:
                    table, src = {k: float(v) for k, v in cand.items()}, f"receipt:{':'.join(receipt_path)}"
            except (KeyError, TypeError, json.JSONDecodeError):
                table = None
        if table is None:
            mpath = model_cfg[manifest_key]
            require(mpath.is_file(), f"missing SQNR manifest {mpath}")
            manifest = json.loads(mpath.read_text())
            key = model_cfg["manifest_sqnr_key"]
            require(key in manifest, f"{key} missing in {mpath}")
            table = {k: float(v) for k, v in manifest[key].items()}
            src = f"manifest:{mpath}#{key}"
            sources[f"{tier}_extra"] = {
                "rotate_h64_down_proj": manifest.get("rotate_h64_down_proj"),
                "rotate_h64_other_w4": manifest.get("rotate_h64_other_w4"),
                "w4_format": manifest.get("w4_format"),
                "group_size": manifest.get("group_size"),
                "w4_count": manifest.get("w4_count"),
            }
        tables[tier] = table
        sources[tier] = src
    return tables["tier1_lut4"], tables["tier2_ih4"], sources


def w4_keys(model_cfg, t1, t2):
    keys = sorted(k for k in t1 if k not in model_cfg["w8_keys"] and "layers" in k)
    require(set(keys) <= set(t2), "tier2 SQNR table missing W4 keys")
    require(len(keys) == model_cfg["expected_w4"],
            f"W4 count {len(keys)} != expected {model_cfg['expected_w4']}")
    n_down = sum(1 for k in keys if is_down(k))
    require(n_down == model_cfg["expected_down"],
            f"down_proj count {n_down} != expected {model_cfg['expected_down']}")
    return keys


# ---------------------------------------------------------------------------
# Exact features (float64, unrounded)
# ---------------------------------------------------------------------------
def h64_matrix():
    """Exact orthonormal 64x64 Walsh-Hadamard, replicated from quant_core.build_h64_matrix."""
    h = np.array([[1.0]], dtype=np.float64)
    for _ in range(6):
        h = np.block([[h, h], [h, -h]])
    return h / 8.0


H64 = h64_matrix()


def rotate_h64(x):
    """fwht_64_apply replicated from quant_core.py: block-diag H64 along last dim."""
    require(x.shape[-1] % 64 == 0, f"last dim {x.shape[-1]} not divisible by 64")
    return (x.reshape(-1, 64) @ H64).reshape(x.shape)


def entry_features(x):
    """Entry-level statistics, chunked over rows to bound RAM (float64)."""
    m, n = x.shape
    s1 = s2 = s3 = s4 = 0.0
    for i in range(0, m, CHUNK_ROWS):
        xc = x[i:i + CHUNK_ROWS]
        xc2 = xc * xc
        s1 += float(xc.sum())
        s2 += float(xc2.sum())
        s3 += float((xc2 * xc).sum())
        s4 += float((xc2 * xc2).sum())
    cnt = float(m * n)
    mu = s1 / cnt
    e2 = s2 / cnt
    e3 = s3 / cnt
    e4 = s4 / cnt
    var = e2 - mu * mu
    # central 4th moment via binomial expansion of E[(X-mu)^4]
    m4 = e4 - 4.0 * mu * e3 + 6.0 * mu * mu * e2 - 3.0 * mu ** 4
    kurt = m4 / (var * var) - 3.0 if var > 0 else 0.0
    rms = math.sqrt(e2)
    max_abs = float(max(x.max(), -x.min()))
    max_over_rms = max_abs / rms if rms > 0 else 0.0
    # channel-wise spikes without materializing |X| or X**2 copies
    col_max = np.maximum(x.max(axis=0), -x.min(axis=0))
    col_ms = np.einsum("ij,ij->j", x, x) / m
    row_max = np.maximum(x.max(axis=1), -x.min(axis=1))
    row_ms = np.einsum("ij,ij->i", x, x) / n
    with np.errstate(divide="ignore", invalid="ignore"):
        col_ratio = np.where(col_ms > 0, col_max / np.sqrt(col_ms), 0.0)
        row_ratio = np.where(row_ms > 0, row_max / np.sqrt(row_ms), 0.0)
    return {
        "mean": mu, "rms": rms, "max_abs": max_abs,
        "kurtosis": float(kurt), "max_over_rms": float(max_over_rms),
        "col_max_over_rms_max": float(col_ratio.max()),
        "col_max_over_rms_mean": float(col_ratio.mean()),
        "row_max_over_rms_max": float(row_ratio.max()),
        "row_max_over_rms_mean": float(row_ratio.mean()),
    }


def spectral_features(x):
    """Exact full singular spectrum via smaller-dim float64 Gram eigh (unrounded)."""
    m, n = x.shape
    min_dim = min(m, n)
    g = (x @ x.T) if m <= n else (x.T @ x)
    evals = np.linalg.eigvalsh(g)[::-1]
    evals = np.maximum(evals, 0.0)
    total = float(evals.sum())
    require(total > 0, "zero Frobenius norm tensor")
    s = np.sqrt(evals)
    s1, s2 = float(s[0]), float(s[1]) if min_dim > 1 else float(s[0])
    med_full = float(np.median(s))
    bulk_tx = float(np.median(s[4:8])) if min_dim >= 5 else float(np.median(s[1:]))
    sum_e2 = float((evals * evals).sum())
    pr = total * total / sum_e2
    return {
        "min_dim": int(min_dim),
        "frob_norm": math.sqrt(total),
        "s1": s1, "s2": s2,
        "s1_over_s2": s1 / s2 if s2 > 0 else float("inf"),
        "bulk_median_full": med_full,
        "s1_over_bulk": s1 / med_full if med_full > 0 else float("inf"),
        "bulk_edge_tx_s5_s8": bulk_tx,
        "s1_over_bulk_tx": s1 / bulk_tx if bulk_tx > 0 else float("inf"),
        "pr": float(pr),
        "pr_over_min_dim": float(pr / min_dim),
        "top1_energy_frac": float(evals[0] / total),
    }


def all_features(x):
    f = entry_features(x)
    f.update(spectral_features(x))
    for k, v in f.items():
        require(math.isfinite(v), f"non-finite feature {k}={v}")
    return f


# ---------------------------------------------------------------------------
# Stage: features -- stream every W4 matrix, one at a time
# ---------------------------------------------------------------------------
def stage_features(max_tensors=None, recompute=False):
    from safetensors import safe_open
    import torch
    torch.set_num_threads(min(16, os.cpu_count() or 1))

    if FEATURE_TABLE.is_file() and not recompute:
        print(f"[features] cache hit: {FEATURE_TABLE}", flush=True)
        return

    table = {
        "schema": "exp1_feature_table_v1",
        "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "python": sys.version.split()[0],
        "numpy": np.__version__,
        "platform": platform.platform(),
        "feature_definitions": {
            "spectrum": "exact full singular spectrum, float64 Gram eigh on smaller dim (unrounded)",
            "s1_over_s2": "sigma1/sigma2",
            "s1_over_bulk": "sigma1/median(full nonzero spectrum)",
            "s1_over_bulk_tx": "sigma1/median(sigma5..sigma8) (tensor-xray bulk edge, unrounded)",
            "pr": "(sum sigma^2)^2/sum sigma^4",
            "kurtosis": "excess Fisher kurtosis of entries",
            "max_over_rms": "max|W|/RMS(W)",
            "col/row_max_over_rms_max/mean": "max/mean over channels of (channel max|.| / channel RMS)",
            "rotated_h64": "features of fwht_64_apply(W), exact quant_core.py replication",
        },
        "models": {},
    }

    for name, cfg in MODELS.items():
        require(cfg["snapshot"].is_dir(), f"missing snapshot {cfg['snapshot']}")
        t1, t2, sources = load_sqnr(cfg)
        keys = w4_keys(cfg, t1, t2)
        if max_tensors:
            step = max(1, len(keys) // max_tensors)
            keys = keys[::step]  # strided sample spans early/mid/late layers
        index = json.loads((cfg["snapshot"] / "model.safetensors.index.json").read_text())
        wmap = index["weight_map"]
        require(set(keys) <= set(wmap), "W4 keys missing from snapshot index")

        # group keys by shard so each shard is opened once
        by_shard = {}
        for k in keys:
            by_shard.setdefault(wmap[k], []).append(k)

        tensors = {}
        t_start = time.perf_counter()
        done = 0
        for shard in sorted(by_shard):
            with safe_open(str(cfg["snapshot"] / shard), framework="pt", device="cpu") as h:
                for key in sorted(by_shard[shard]):
                    w = h.get_tensor(key)
                    require(w.dtype == torch.bfloat16, f"{key} dtype {w.dtype} != BF16")
                    x = w.to(torch.float32).numpy().astype(np.float64)
                    del w
                    shape = [int(x.shape[0]), int(x.shape[1])]
                    raw = all_features(x)
                    rot = all_features(rotate_h64(x))
                    del x
                    gc.collect()
                    tensors[key] = {
                        "shape": shape,
                        "group": "down_proj" if is_down(key) else "other_w4",
                        "layer": layer_of(key),
                        "tier1_lut4_sqnr_db": t1[key],
                        "tier2_ih4_sqnr_db": t2[key],
                        "sqnr_gain_db": t2[key] - t1[key],
                        "raw": raw,
                        "rotated_h64": rot,
                    }
                    done += 1
                    if done % 10 == 0 or done == len(keys):
                        el = time.perf_counter() - t_start
                        print(f"[features] {name} {done}/{len(keys)} "
                              f"({el:.1f}s elapsed)", flush=True)
        table["models"][name] = {
            "hf_repo": cfg["hf_repo"],
            "revision": cfg["revision"],
            "snapshot": str(cfg["snapshot"]),
            "sqnr_sources": sources,
            "n_w4": len(tensors),
            "n_down_proj": sum(1 for v in tensors.values() if v["group"] == "down_proj"),
            "tensors": tensors,
        }
        print(f"[features] {name} done: {len(tensors)} W4 matrices", flush=True)

    write_json(FEATURE_TABLE, table)
    print(f"[features] wrote {FEATURE_TABLE} sha256={sha256_file(FEATURE_TABLE)}", flush=True)


# ---------------------------------------------------------------------------
# Statistics: exact Spearman + Monte-Carlo permutation p (fixed seeds)
# ---------------------------------------------------------------------------
def _pearson(a, b):
    ac = a - a.mean()
    bc = b - b.mean()
    den = math.sqrt(float((ac * ac).sum()) * float((bc * bc).sum()))
    if den == 0.0:
        return 0.0
    return float((ac * bc).sum()) / den


def spearman_perm(x, y, n_perm=N_PERM, seed_tag=""):
    """Spearman rho (average-rank ties) + two-sided permutation p over n_perm shuffles.

    p = (1 + #{|rho_perm| >= |rho_obs|}) / (1 + n_perm); seed derived deterministically
    from seed_tag so every run reproduces bitwise.
    """
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    n = x.size
    require(n == y.size and n >= 3, "spearman_perm needs paired n>=3")
    rx = rankdata(x)
    ry = rankdata(y)
    rho = _pearson(rx, ry)
    seed = int.from_bytes(
        hashlib.sha256(f"{PERM_SEED_TAG}|{seed_tag}".encode()).digest()[:8], "little")
    rng = np.random.default_rng(seed)
    rx_c = rx - rx.mean()
    ry_c = ry - ry.mean()
    den = math.sqrt(float((rx_c * rx_c).sum()) * float((ry_c * ry_c).sum()))
    if den == 0.0:
        return {"rho": 0.0, "p": 1.0, "n": int(n), "n_perm": int(n_perm), "degenerate": True}
    obs = abs(float((rx_c * ry_c).sum()) / den)
    cnt = 0
    for _ in range(n_perm):
        rp = rng.permutation(ry_c)
        r = abs(float((rx_c * rp).sum()) / den)
        if r >= obs - 1e-12:
            cnt += 1
    p = (1.0 + cnt) / (1.0 + n_perm)
    return {"rho": rho, "p": p, "n": int(n), "n_perm": int(n_perm), "degenerate": False}


def corr_bundle(x, y, tag):
    """Spearman+permutation p and Pearson r for one (feature, target) pair."""
    sp = spearman_perm(x, y, seed_tag=tag)
    sp["pearson_r"] = _pearson(np.asarray(x, float), np.asarray(y, float))
    return sp


# ---------------------------------------------------------------------------
# Stage: analyze
# ---------------------------------------------------------------------------
def analyze_table(table):
    models_out = {}
    for name, m in table["models"].items():
        tensors = m["tensors"]
        down = sorted((k for k, v in tensors.items() if v["group"] == "down_proj"),
                      key=lambda k: (tensors[k]["layer"], k))
        other = sorted((k for k, v in tensors.items() if v["group"] == "other_w4"),
                       key=lambda k: (tensors[k]["layer"], k))
        require(down and other, f"{name}: empty down/other group")

        def vec(keys, variant, feat):
            return [tensors[k][variant][feat] for k in keys]

        def tgt(keys, field):
            return [tensors[k][field] for k in keys]

        feats_all = PRIMARY_FEATURES + EXTRA_FEATURES
        within_down = {}
        for f in feats_all:
            within_down[f] = {
                "vs_tier1_lut4": corr_bundle(vec(down, "raw", f), tgt(down, "tier1_lut4_sqnr_db"),
                                             f"{name}|within_down|{f}|tier1"),
                "vs_sqnr_gain": corr_bundle(vec(down, "raw", f), tgt(down, "sqnr_gain_db"),
                                            f"{name}|within_down|{f}|gain"),
                "vs_sqnr_gain_rotated": corr_bundle(vec(down, "rotated_h64", f), tgt(down, "sqnr_gain_db"),
                                                     f"{name}|within_down_rot|{f}|gain"),
            }

        groups = {}
        group_defs = [
            ("other_w4_rotated_vs_tier1", other, "rotated_h64", "tier1_lut4_sqnr_db"),
            ("other_w4_raw_vs_tier1_CONFOUNDED", other, "raw", "tier1_lut4_sqnr_db"),
            ("other_w4_rotated_vs_gain", other, "rotated_h64", "sqnr_gain_db"),
            ("down_proj_rotated_vs_tier2", down, "rotated_h64", "tier2_ih4_sqnr_db"),
            ("all_w4_raw_vs_tier1_CONFOUNDED", down + other, "raw", "tier1_lut4_sqnr_db"),
        ]
        for gname, keys, variant, field in group_defs:
            groups[gname] = {
                f: corr_bundle(vec(keys, variant, f), tgt(keys, field),
                               f"{name}|{gname}|{f}")
                for f in feats_all
            }

        # cliff tensor detail
        cliff_key = MODELS[name]["cliff_key"]
        require(cliff_key in tensors, f"{name}: cliff key {cliff_key} not in table")
        ct = tensors[cliff_key]
        cliff = {
            "key": cliff_key,
            "tier1_lut4_sqnr_db": ct["tier1_lut4_sqnr_db"],
            "tier2_ih4_sqnr_db": ct["tier2_ih4_sqnr_db"],
            "sqnr_gain_db": ct["sqnr_gain_db"],
            "raw": ct["raw"],
            "rotated_h64": ct["rotated_h64"],
            "within_down_proj_ranks": {},
        }
        for f in PRIMARY_FEATURES + ["s1_over_bulk_tx"]:
            vals = np.array([tensors[k]["raw"][f] for k in down])
            v = ct["raw"][f]
            cliff["within_down_proj_ranks"][f] = {
                "value": v,
                "pop_min": float(vals.min()),
                "pop_median": float(np.median(vals)),
                "pop_max": float(vals.max()),
                "rank_desc": int((vals > v).sum() + 1),   # 1 = largest in down_proj pop
                "rank_asc": int((vals < v).sum() + 1),     # 1 = smallest
                "n": int(vals.size),
            }

        models_out[name] = {
            "n_w4": m["n_w4"],
            "n_down_proj": m["n_down_proj"],
            "sqnr_sources": m["sqnr_sources"],
            "within_down_proj": within_down,
            "group_correlations": groups,
            "cliff_tensor": cliff,
        }

    # ---- preregistered kill gate (within down_proj, vs tier1 LUT4 SQNR) ----
    gate = {"threshold_rho": GATE_RHO, "threshold_p": GATE_P, "per_predictor": {}, "verdict": ""}
    for f in SPECTRAL_PREDICTORS + ENTRY_PREDICTORS:
        per_model = {}
        for name in MODELS:
            r = models_out[name]["within_down_proj"][f]["vs_tier1_lut4"]
            per_model[name] = {
                "rho": r["rho"], "p": r["p"],
                "pass": bool(abs(r["rho"]) >= GATE_RHO and r["p"] < GATE_P),
            }
        gate["per_predictor"][f] = per_model
    spectral_pass_both = [f for f in SPECTRAL_PREDICTORS
                          if all(gate["per_predictor"][f][m]["pass"] for m in MODELS)]
    entry_pass_both = [f for f in ENTRY_PREDICTORS
                       if all(gate["per_predictor"][f][m]["pass"] for m in MODELS)]
    if spectral_pass_both:
        verdict = ("PASS: spectral predictor(s) " + ", ".join(spectral_pass_both) +
                   " meet |rho|>=0.50 & p<0.01 within down_proj on BOTH models")
    elif entry_pass_both:
        verdict = ("PARTIAL-PASS: no BBP/PR spectral predictor passes on both models, but "
                   "entry-level operator(s) " + ", ".join(entry_pass_both) +
                   " do -- entry-level outliers beat BBP spectral ratios")
    else:
        best = max(((abs(gate["per_predictor"][f][m]["rho"]), f, m)
                    for f in gate["per_predictor"] for m in MODELS))
        verdict = (f"FALSIFIED: no predictor meets |rho|>=0.50 & p<0.01 within down_proj on both "
                   f"models; strongest single result is {best[1]} on {best[2]} "
                   f"(|rho|={best[0]:.3f})")
    gate["verdict"] = verdict
    gate["spectral_pass_both_models"] = spectral_pass_both
    gate["entry_pass_both_models"] = entry_pass_both

    return {
        "schema": "exp1_bbp_cliff_results_v1",
        "protocol": {
            "n_perm": N_PERM,
            "perm_seed_tag": PERM_SEED_TAG,
            "gate": {"rho": GATE_RHO, "p": GATE_P},
            "primary_features": PRIMARY_FEATURES,
            "spectral_predictors": SPECTRAL_PREDICTORS,
            "entry_predictors": ENTRY_PREDICTORS,
            "feature_table_sha256": sha256_file(FEATURE_TABLE),
            "feature_definitions": table["feature_definitions"],
            "matched_control": ("tier1 LUT4: down_proj UNROTATED, other_w4 H64-ROTATED; "
                                "raw features correlated for down_proj, rotated_h64 features "
                                "for other_w4; kill gate within down_proj only"),
        },
        "models": models_out,
        "kill_gate": gate,
    }


def canonical_payload(results):
    """Deterministic payload for R4 parity hashing (drops timestamps/r4 block)."""
    payload = {k: v for k, v in results.items() if k not in ("generated_utc", "r4_verification")}
    return json.dumps(payload, sort_keys=True, allow_nan=False)


def stage_analyze(out_path):
    require(FEATURE_TABLE.is_file(), f"missing feature table {FEATURE_TABLE}; run features first")
    table = json.loads(FEATURE_TABLE.read_text())
    results = analyze_table(table)
    results["generated_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    write_json(out_path, results)
    canon = hashlib.sha256(canonical_payload(results).encode()).hexdigest()
    print(f"[analyze] wrote {out_path}", flush=True)
    print(f"[analyze] canonical sha256={canon}", flush=True)
    print_summary(results)
    return canon


def print_summary(results):
    print("\n=== within-down_proj Spearman vs tier1 LUT4 SQNR (primary features) ===", flush=True)
    header = f"{'feature':24s} " + " ".join(f"{m:>28s}" for m in results["models"])
    print(header, flush=True)
    for f in PRIMARY_FEATURES + ["s1_over_bulk_tx"]:
        cells = []
        for m in results["models"]:
            r = results["models"][m]["within_down_proj"][f]["vs_tier1_lut4"]
            cells.append(f"rho={r['rho']:+.3f} p={r['p']:.4f}".rjust(28))
        print(f"{f:24s} " + " ".join(cells), flush=True)
    print(f"\nKILL GATE: {results['kill_gate']['verdict']}", flush=True)
    for name, m in results["models"].items():
        c = m["cliff_tensor"]
        print(f"[cliff] {name} {c['key']}: tier1={c['tier1_lut4_sqnr_db']:.4f} dB "
              f"tier2={c['tier2_ih4_sqnr_db']:.4f} dB gain={c['sqnr_gain_db']:+.4f} dB", flush=True)
        for f in ("s1_over_s2", "s1_over_bulk", "pr", "kurtosis", "max_over_rms"):
            rk = c["within_down_proj_ranks"][f]
            print(f"        {f:16s}={rk['value']:.6g}  down-pop[min/med/max]="
                  f"{rk['pop_min']:.4g}/{rk['pop_median']:.4g}/{rk['pop_max']:.4g} "
                  f"rank_desc={rk['rank_desc']}/{rk['n']}", flush=True)


# ---------------------------------------------------------------------------
# Stage: verify -- bitwise feature recomputation on a stratified subset
# ---------------------------------------------------------------------------
def verification_subset(table, per_model_other=12):
    """All down_proj + deterministic stratified other_w4 sample (early/mid/late)."""
    subset = {}
    for name, m in table["models"].items():
        tensors = m["tensors"]
        down = sorted(k for k, v in tensors.items() if v["group"] == "down_proj")
        other = sorted(k for k, v in tensors.items() if v["group"] == "other_w4")
        idx = np.linspace(0, len(other) - 1, min(per_model_other, len(other))).round().astype(int)
        subset[name] = sorted(down + [other[i] for i in sorted(set(idx.tolist()))])
    return subset


def stage_verify():
    from safetensors import safe_open
    import torch
    torch.set_num_threads(min(16, os.cpu_count() or 1))
    require(FEATURE_TABLE.is_file(), "missing feature table")
    table = json.loads(FEATURE_TABLE.read_text())
    subset = verification_subset(table)
    total = mismatches = 0
    detail = {}
    for name, keys in subset.items():
        cfg = MODELS[name]
        index = json.loads((cfg["snapshot"] / "model.safetensors.index.json").read_text())
        wmap = index["weight_map"]
        by_shard = {}
        for k in keys:
            by_shard.setdefault(wmap[k], []).append(k)
        bad = []
        for shard in sorted(by_shard):
            with safe_open(str(cfg["snapshot"] / shard), framework="pt", device="cpu") as h:
                for key in sorted(by_shard[shard]):
                    x = h.get_tensor(key).to(torch.float32).numpy().astype(np.float64)
                    raw = all_features(x)
                    rot = all_features(rotate_h64(x))
                    del x
                    gc.collect()
                    cached = table["models"][name]["tensors"][key]
                    for variant, comp in (("raw", raw), ("rotated_h64", rot)):
                        for f, v in comp.items():
                            total += 1
                            if cached[variant][f] != v:
                                mismatches += 1
                                bad.append(f"{key}/{variant}/{f}")
        detail[name] = {"n_tensors": len(keys), "mismatches": bad}
        print(f"[verify] {name}: {len(keys)} tensors recomputed, {len(bad)} mismatches", flush=True)
    receipt = {
        "schema": "exp1_verify_receipt_v1",
        "n_feature_values_compared": total,
        "n_mismatches": mismatches,
        "bitwise_identical": mismatches == 0,
        "subset": {k: len(v) for k, v in subset.items()},
        "detail": detail,
    }
    print(f"[verify] compared {total} feature values, mismatches={mismatches}", flush=True)
    return receipt


# ---------------------------------------------------------------------------
# Stage: r4 -- 3x interpreter parity + verify, merged into results JSON
# ---------------------------------------------------------------------------
R4_FLAG_SETS = [
    ["-I", "-B"],
    ["-I", "-O", "-B"],
    ["-I", "-B", "-W", "error"],
]


def stage_r4():
    require(FEATURE_TABLE.is_file(), "missing feature table")
    require(RESULTS.is_file(), "missing results; run analyze first")
    script = str(Path(__file__).resolve())
    hashes = []
    with tempfile.TemporaryDirectory() as td:
        for i, flags in enumerate(R4_FLAG_SETS):
            out = Path(td) / f"r4_{i}.json"
            cmd = [sys.executable, *flags, script, "--stage", "analyze", "--out", str(out)]
            proc = subprocess.run(cmd, capture_output=True, text=True)
            require(proc.returncode == 0,
                    f"R4 run {flags} failed rc={proc.returncode}\n{proc.stdout}\n{proc.stderr}")
            res = json.loads(out.read_text())
            h = hashlib.sha256(canonical_payload(res).encode()).hexdigest()
            hashes.append({"flags": " ".join(flags), "canonical_sha256": h})
            print(f"[r4] {' '.join(flags):20s} canonical sha256={h}", flush=True)
    parity = len({h["canonical_sha256"] for h in hashes}) == 1
    verify_receipt = stage_verify()
    results = json.loads(RESULTS.read_text())
    results["r4_verification"] = {
        "interpreter_parity_runs": hashes,
        "parity_identical": parity,
        "bare_asserts": 0,
        "feature_recomputation": verify_receipt,
    }
    write_json(RESULTS, results)
    print(f"[r4] parity_identical={parity} verify_bitwise={verify_receipt['bitwise_identical']}",
          flush=True)
    require(parity, "R4 interpreter parity FAILED: canonical hashes differ")
    require(verify_receipt["bitwise_identical"], "R4 feature recomputation FAILED: mismatches")


# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", default="all",
                    choices=["features", "analyze", "verify", "r4", "all"])
    ap.add_argument("--out", default=str(RESULTS))
    ap.add_argument("--recompute", action="store_true", help="ignore feature-table cache")
    ap.add_argument("--max-tensors", type=int, default=None,
                    help="smoke test: cap W4 matrices per model")
    args = ap.parse_args()

    if args.stage in ("features", "all"):
        stage_features(max_tensors=args.max_tensors, recompute=args.recompute)
    if args.stage in ("analyze", "all"):
        stage_analyze(Path(args.out))
    if args.stage == "verify":
        stage_verify()
    if args.stage in ("r4", "all"):
        stage_r4()


if __name__ == "__main__":
    main()
