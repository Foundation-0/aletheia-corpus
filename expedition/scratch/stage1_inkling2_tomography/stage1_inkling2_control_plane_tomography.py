#!/usr/bin/env python3
"""
Stage-1 Live $0 Local Tomography: Inkling-2-Mini-Base vs Inkling-2-Mini (Post-Trained)

CPU-only, <2 GiB RAM, zero full-model download, $0 cloud cost.
Streams only targeted byte ranges via HTTP Range requests and compares
against the local post-trained safetensors file.

H4 COMPLIANCE: Zero Claude. Pure Python + torch + numpy + scipy + httpx2.

Optimized version: parallel HTTP via httpx2.Client + ThreadPoolExecutor,
torch.linalg.svdvals / eigvalsh for fast exact singular values,
cached controller deltas (no H4 re-fetch), vectorized permutation tests.
"""

import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""

import sys
import io
import json
import struct
import hashlib
import time
import math
import httpx2
import concurrent.futures
from pathlib import Path
from collections import defaultdict

import numpy as np
import torch
from scipy import stats

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

SEED = 42
N_PERM = 10000
ALPHA = 0.05
MAX_BYTES_BUDGET = 450 * 1024 * 1024  # 450 MiB
HTTP_WORKERS = 8
HTTP_TIMEOUT = 120.0

REMOTE_URL = "https://huggingface.co/thinkingmachines/Inkling-2-Mini-Base/resolve/main/model-00001-of-00001.safetensors"

LOCAL_BLOB = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/blobs/0f/0f21fc5a1580b73263dd9903596bddbd41692d40ded8a132a3027a2c8e4d1ead"

OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography")

DTYPE_SIZE = {
    "F32": 4, "BF16": 2, "F16": 2, "U8": 1, "I8": 1,
    "F8_E4M3": 1, "F8_E5M2": 1, "I32": 4, "I64": 8, "BOOL": 1,
}

# Architectural zones
ZONE_PRE_LOOP = "pre_loop"       # L0-5
ZONE_LOOPED = "looped"           # L6-17
ZONE_POST_NVFP4 = "post_nvfp4"   # L18-19
ZONE_TAIL_MXFP8 = "tail_mxfp8"   # L20-23

def layer_zone(L):
    if 0 <= L <= 5:
        return ZONE_PRE_LOOP
    elif 6 <= L <= 17:
        return ZONE_LOOPED
    elif 18 <= L <= 19:
        return ZONE_POST_NVFP4
    elif 20 <= L <= 23:
        return ZONE_TAIL_MXFP8
    raise ValueError(f"Bad layer {L}")

# ---------------------------------------------------------------------------
# HTTP Range Fetcher (parallel, connection-pooled via httpx2)
# ---------------------------------------------------------------------------

class RangeFetcher:
    def __init__(self, url, timeout=HTTP_TIMEOUT, workers=HTTP_WORKERS):
        self.orig_url = url
        self.timeout = timeout
        self.workers = workers
        self.total_bytes = 0
        self.n_requests = 0
        self._client = None
        self._resolved_url = None
        self._lock = None

    def _get_client(self):
        if self._client is None:
            self._client = httpx2.Client(
                timeout=httpx2.Timeout(self.timeout, connect=30.0),
                follow_redirects=True,
                limits=httpx2.Limits(max_connections=self.workers, max_keepalive_connections=self.workers),
            )
        return self._client

    def resolve_url(self):
        """Resolve redirects once to get the final CDN URL."""
        if self._resolved_url is not None:
            return self._resolved_url
        client = self._get_client()
        # HEAD request to resolve redirect without downloading body
        resp = client.head(self.orig_url, follow_redirects=True)
        self._resolved_url = str(resp.url)
        resp.close()
        return self._resolved_url

    def _fetch_one(self, start, end):
        """Fetch bytes [start, end] inclusive via HTTP Range. Thread-safe."""
        url = self.resolve_url()
        client = self._get_client()
        headers = {"Range": f"bytes={start}-{end}"}
        last_err = None
        for attempt in range(4):
            try:
                resp = client.get(url, headers=headers)
                if resp.status_code == 206:
                    data = resp.content
                elif resp.status_code == 200:
                    # Server ignored Range; slice manually
                    data = resp.content[start:end + 1]
                else:
                    raise RuntimeError(f"HTTP {resp.status_code} for range {start}-{end}")
                expected = end - start + 1
                if len(data) != expected:
                    raise ValueError(
                        f"Range fetch returned {len(data)} bytes, expected {expected} "
                        f"for {start}-{end}"
                    )
                resp.close()
                return data
            except Exception as e:
                last_err = e
                time.sleep(1.0 * (attempt + 1))
        raise RuntimeError(f"Failed to fetch {start}-{end} after 4 attempts: {last_err}")

    def fetch_many(self, ranges):
        """Fetch multiple ranges in parallel. ranges = list of (start, end_inclusive).
        Returns list of bytes in same order."""
        results = [None] * len(ranges)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.workers) as ex:
            future_to_idx = {
                ex.submit(self._fetch_one, s, e): i
                for i, (s, e) in enumerate(ranges)
            }
            for fut in concurrent.futures.as_completed(future_to_idx):
                idx = future_to_idx[fut]
                data = fut.result()
                results[idx] = data
                self.total_bytes += len(data)
                self.n_requests += 1
        return results

    def fetch(self, start, end):
        """Fetch single range [start, end] inclusive."""
        data = self._fetch_one(start, end)
        self.total_bytes += len(data)
        self.n_requests += 1
        return data

    def close(self):
        if self._client is not None:
            self._client.close()
            self._client = None

# ---------------------------------------------------------------------------
# Safetensors Header
# ---------------------------------------------------------------------------

def read_local_header(path):
    with open(path, "rb") as f:
        hdr_len = struct.unpack("<Q", f.read(8))[0]
        hdr = json.loads(f.read(hdr_len))
    return hdr, hdr_len

def verify_headers_match(local_hdr, remote_hdr):
    local_keys = {k for k in local_hdr if k != "__metadata__"}
    remote_keys = {k for k in remote_hdr if k != "__metadata__"}
    if local_keys != remote_keys:
        only_l = local_keys - remote_keys
        only_r = remote_keys - local_keys
        raise ValueError(f"Key mismatch: only_local={len(only_l)} only_remote={len(only_r)}")
    mismatches = []
    for k in sorted(local_keys):
        l, r = local_hdr[k], remote_hdr[k]
        if (l["dtype"] != r["dtype"] or l["shape"] != r["shape"]
                or l["data_offsets"] != r["data_offsets"]):
            mismatches.append(k)
    if mismatches:
        raise ValueError(f"Header mismatch on {len(mismatches)} tensors: {mismatches[:5]}")
    return len(local_keys)

# ---------------------------------------------------------------------------
# Tensor Selection & Tagging
# ---------------------------------------------------------------------------

def build_tensor_plan(hdr, hdr_len):
    """Build the list of (name, family, tags, byte_start, byte_end, slice_info)."""
    plan = []
    data_base = 8 + hdr_len

    def add(name, family, tags, num_experts=None):
        if name not in hdr:
            raise ValueError(f"Tensor not in header: {name}")
        info = hdr[name]
        off_start, off_end = info["data_offsets"]
        abs_start = data_base + off_start
        abs_end = data_base + off_end
        slice_info = None
        if num_experts is not None:
            shape = info["shape"]
            if shape[0] != 128:
                raise ValueError(f"Expected fused 128 experts for {name}, got {shape}")
            bpe = DTYPE_SIZE[info["dtype"]]
            elems_per_exp = 1
            for d in shape[1:]:
                elems_per_exp *= d
            bytes_per_exp = elems_per_exp * bpe
            slice_len = num_experts * bytes_per_exp
            abs_end = abs_start + slice_len
            slice_info = {"num_experts": num_experts, "total_experts": 128,
                          "bytes_per_expert": bytes_per_exp}
        plan.append({
            "name": name,
            "family": family,
            "tags": tags,
            "dtype": info["dtype"],
            "shape": info["shape"],
            "abs_start": abs_start,
            "abs_end": abs_end,
            "slice_info": slice_info,
            "nbytes": abs_end - abs_start,
        })

    # --- 1. Controllers (144 tensors, L6-L17) ---
    for k in sorted(hdr.keys()):
        if ".controllers." in k:
            parts = k.split(".")
            L = int(parts[3])
            comp = parts[5]
            role = parts[6].replace("_weight", "")
            add(k, "controller", {
                "layer": L, "zone": layer_zone(L),
                "component": comp, "role": role,
            })

    # --- 2. attn_res + cross_pass ---
    for k in sorted(hdr.keys()):
        if "attn_res" in k or "cross_pass" in k:
            tags = {"kind": "attn_res" if "attn_res" in k else "cross_pass"}
            parts = k.split(".")
            if parts[-1].isdigit():
                tags["layer"] = int(parts[-1])
                tags["zone"] = layer_zone(int(parts[-1]))
            add(k, "attn_res_cross", tags)

    # --- 3. Router gates (24 layers, weight only — skip bias to save bytes) ---
    for k in sorted(hdr.keys()):
        if ".mlp.gate.weight" in k:
            parts = k.split(".")
            L = int(parts[3])
            add(k, "router", {"layer": L, "zone": layer_zone(L), "kind": "weight"})

    # --- 4. RMSNorm weights ---
    for k in sorted(hdr.keys()):
        if ("norm" in k and k.endswith(".weight") and "visual" not in k
                and "clip" not in k):
            parts = k.split(".")
            if parts[2] == "layers":
                L = int(parts[3])
                tags = {"layer": L, "zone": layer_zone(L), "norm_type": parts[4]}
            else:
                tags = {"layer": -1, "zone": "global", "norm_type": parts[-2]}
            add(k, "norm", tags)

    # --- 5. Attention projections (6 layers per task spec) ---
    ATTN_LAYERS = [0, 6, 11, 17, 19, 22]
    ATTN_PROJS = {
        "attn.wq_du.weight": "q",
        "attn.wk_dv.weight": "k",
        "attn.wv_dv.weight": "v",
        "attn.wo_ud.weight": "o",
    }
    for L in ATTN_LAYERS:
        for proj_path, proj_tag in ATTN_PROJS.items():
            k = f"model.llm.layers.{L}.{proj_path}"
            add(k, "attn_proj", {
                "layer": L, "zone": layer_zone(L), "proj": proj_tag,
            })

    # --- 6. Expert weights (6 layers, first 4 experts to stay under 450 MiB) ---
    EXPERT_LAYERS = [0, 5, 11, 17, 19, 22]
    N_EXP = 4
    EXPERT_SUFFIXES = ["w13_weight", "w13_weight_scale", "w2_weight", "w2_weight_scale"]
    for L in EXPERT_LAYERS:
        for suffix in EXPERT_SUFFIXES:
            k = f"model.llm.layers.{L}.mlp.experts.{suffix}"
            is_scale = "scale" in suffix
            add(k, "expert", {
                "layer": L, "zone": layer_zone(L),
                "tensor_kind": suffix,
                "is_scale": is_scale,
                "num_experts": N_EXP,
            }, num_experts=N_EXP)

    return plan

# ---------------------------------------------------------------------------
# Local File Reader
# ---------------------------------------------------------------------------

class LocalReader:
    def __init__(self, path):
        self.f = open(path, "rb")

    def read(self, start, end):
        self.f.seek(start)
        data = self.f.read(end - start)
        if len(data) != end - start:
            raise ValueError(f"Local read returned {len(data)}, expected {end-start}")
        return data

    def close(self):
        self.f.close()

# ---------------------------------------------------------------------------
# Dtype Conversion Helpers (float32 throughout for speed)
# ---------------------------------------------------------------------------

def bytes_to_tensor(data, dtype, shape):
    if dtype == "BF16":
        t = torch.frombuffer(bytearray(data), dtype=torch.uint16).view(torch.bfloat16)
    elif dtype == "F32":
        t = torch.frombuffer(bytearray(data), dtype=torch.float32)
    elif dtype == "F16":
        t = torch.frombuffer(bytearray(data), dtype=torch.uint16).view(torch.float16)
    elif dtype == "U8":
        t = torch.frombuffer(bytearray(data), dtype=torch.uint8)
    elif dtype == "F8_E4M3":
        t = torch.frombuffer(bytearray(data), dtype=torch.uint8).view(torch.float8_e4m3fn)
    elif dtype == "I32":
        t = torch.frombuffer(bytearray(data), dtype=torch.int32)
    else:
        raise ValueError(f"Unsupported dtype {dtype}")
    return t.reshape(shape)

def to_float32(t, dtype):
    if dtype == "BF16":
        return t.float().numpy()
    elif dtype == "F32":
        return t.numpy()
    elif dtype == "F16":
        return t.float().numpy()
    elif dtype == "F8_E4M3":
        return t.float().numpy()
    elif dtype == "U8":
        return t.numpy().astype(np.float32)
    raise ValueError(f"Cannot cast {dtype} to float32")

# ---------------------------------------------------------------------------
# Fast Exact Singular Values via torch
# ---------------------------------------------------------------------------

def fast_singular_values(M, is_delta=False):
    """Compute all singular values of 2D numpy array M using torch.
    Uses eigvalsh(M @ M.T) on the smaller dimension for speed.
    Returns float32 numpy array of singular values, sorted descending."""
    m, n = M.shape
    t = torch.from_numpy(np.ascontiguousarray(M, dtype=np.float32))
    if m <= n:
        # M is m×n with m <= n: compute eigvalsh(M @ M.T) which is m×m
        G = t @ t.T
        eigvals = torch.linalg.eigvalsh(G)
        # eigvalsh returns ascending; clamp negatives to 0 and sqrt
        eigvals = torch.clamp(eigvals, min=0.0)
        s = torch.sqrt(eigvals).flip(0)
    else:
        # M is m×n with m > n: compute eigvalsh(M.T @ M) which is n×n
        G = t.T @ t
        eigvals = torch.linalg.eigvalsh(G)
        eigvals = torch.clamp(eigvals, min=0.0)
        s = torch.sqrt(eigvals).flip(0)
    return s.numpy()

def fast_svdvals(M):
    """Compute singular values using torch.linalg.svdvals (direct, more stable
    for ill-conditioned matrices). Falls back to eigvalsh approach for speed
    when the smaller dimension is tiny."""
    m, n = M.shape
    min_mn = min(m, n)
    t = torch.from_numpy(np.ascontiguousarray(M, dtype=np.float32))
    if min_mn <= 128:
        # Tiny: eigvalsh on the small Gram matrix is fastest and exact
        return fast_singular_values(M)
    else:
        # Larger: use torch.linalg.svdvals directly (multi-threaded BLAS)
        s = torch.linalg.svdvals(t)
        return s.numpy()

# ---------------------------------------------------------------------------
# Statistical Computations (float32 throughout)
# ---------------------------------------------------------------------------

def compute_matrix_stats(W_base, W_post, dtype, shape):
    """Compute rel_frob, rel_spec, cos_sim, effective rank, spectral invariants.
    Uses float32 + torch for fast exact SVD."""
    W_base = W_base.astype(np.float32)
    W_post = W_post.astype(np.float32)
    dW = W_post - W_base

    norm_base = float(np.linalg.norm(W_base.ravel()))
    norm_dW = float(np.linalg.norm(dW.ravel()))
    rel_frob = norm_dW / norm_base if norm_base > 0 else 0.0

    dot = float(np.sum(W_base * W_post, dtype=np.float64))
    nb = float(np.linalg.norm(W_base.ravel()))
    np_ = float(np.linalg.norm(W_post.ravel()))
    cos_sim = dot / (nb * np_) if nb > 0 and np_ > 0 else 0.0

    if W_base.ndim > 2:
        orig_shape = W_base.shape
        W_base_2d = W_base.reshape(orig_shape[0], -1)
        dW_2d = dW.reshape(orig_shape[0], -1)
    elif W_base.ndim == 1:
        W_base_2d = W_base.reshape(1, -1)
        dW_2d = dW.reshape(1, -1)
    else:
        W_base_2d = W_base
        dW_2d = dW

    m, n = W_base_2d.shape
    min_mn = min(m, n)

    s_dW = fast_svdvals(dW_2d)
    s_base = fast_svdvals(W_base_2d)

    sigma1_dW = float(s_dW[0]) if len(s_dW) > 0 else 0.0
    sigma1_base = float(s_base[0]) if len(s_base) > 0 else 0.0
    rel_spec = sigma1_dW / sigma1_base if sigma1_base > 0 else 0.0

    s2 = s_dW.astype(np.float64) ** 2
    sum_s2 = float(np.sum(s2))
    sum_s4 = float(np.sum(s2 ** 2))
    if sum_s4 > 0:
        PR = (sum_s2 ** 2) / sum_s4
    else:
        PR = 0.0
    norm_erank = PR / min_mn if min_mn > 0 else 0.0

    if sum_s2 > 0:
        top1_frac = float(s2[0] / sum_s2)
        top8_frac = float(np.sum(s2[:8]) / sum_s2) if len(s2) >= 8 else 1.0
    else:
        top1_frac = 0.0
        top8_frac = 0.0

    if sum_s2 > 0:
        trace_power_ratio = sum_s4 / (sum_s2 ** 2)
        top1_dominance = float(s2[0] / sum_s2)
    else:
        trace_power_ratio = 0.0
        top1_dominance = 0.0

    return {
        "rel_frob": rel_frob,
        "rel_spec": rel_spec,
        "cos_sim": cos_sim,
        "pr": float(PR),
        "norm_erank": float(norm_erank),
        "top1_energy_frac": top1_frac,
        "top8_energy_frac": top8_frac,
        "trace_power_ratio": float(trace_power_ratio),
        "top1_dominance": top1_dominance,
        "sigma1_dW": sigma1_dW,
        "sigma1_base": sigma1_base,
        "fro_dW": norm_dW,
        "fro_base": norm_base,
        "shape": list(shape),
    }

# ---------------------------------------------------------------------------
# Quantization-Specific Stats
# ---------------------------------------------------------------------------

def compute_nvfp4_stats(base_bytes, post_bytes, shape, num_experts):
    base_arr = np.frombuffer(base_bytes, dtype=np.uint8)
    post_arr = np.frombuffer(post_bytes, dtype=np.uint8)

    if len(base_arr) != len(post_arr):
        raise ValueError(f"NVFP4 byte length mismatch: {len(base_arr)} vs {len(post_arr)}")

    byte_diff = (base_arr != post_arr)
    byte_diff_rate = float(np.mean(byte_diff))

    base_hi = (base_arr >> 4) & 0xF
    base_lo = base_arr & 0xF
    post_hi = (post_arr >> 4) & 0xF
    post_lo = post_arr & 0xF

    nibble_diff_hi = (base_hi != post_hi)
    nibble_diff_lo = (base_lo != post_lo)
    total_nibbles = 2 * len(base_arr)
    changed_nibbles = int(np.sum(nibble_diff_hi) + np.sum(nibble_diff_lo))
    nibble_flip_rate = changed_nibbles / total_nibbles

    def nibble_to_signed(n):
        return np.where(n >= 8, n - 16, n)

    delta_hi = nibble_to_signed(post_hi[nibble_diff_hi]).astype(np.float64) - \
               nibble_to_signed(base_hi[nibble_diff_hi]).astype(np.float64)
    delta_lo = nibble_to_signed(post_lo[nibble_diff_lo]).astype(np.float64) - \
               nibble_to_signed(base_lo[nibble_diff_lo]).astype(np.float64)
    all_deltas = np.concatenate([delta_hi, delta_lo]) if len(delta_hi) + len(delta_lo) > 0 else np.array([0.0])

    return {
        "byte_diff_rate": byte_diff_rate,
        "nibble_flip_rate": float(nibble_flip_rate),
        "total_bytes": int(len(base_arr)),
        "changed_bytes": int(np.sum(byte_diff)),
        "total_nibbles": int(total_nibbles),
        "changed_nibbles": changed_nibbles,
        "nibble_delta_mean": float(np.mean(all_deltas)),
        "nibble_delta_std": float(np.std(all_deltas)),
        "nibble_delta_abs_mean": float(np.mean(np.abs(all_deltas))),
        "nibble_delta_hist": {
            str(i): int(np.sum(all_deltas == i)) for i in range(-15, 16)
        },
    }

def compute_scale_stats(base_bytes, post_bytes, dtype, shape):
    base_t = bytes_to_tensor(base_bytes, dtype, shape)
    post_t = bytes_to_tensor(post_bytes, dtype, shape)

    base_f = to_float32(base_t, dtype).astype(np.float64)
    post_f = to_float32(post_t, dtype).astype(np.float64)

    base_arr = np.frombuffer(base_bytes, dtype=np.uint8)
    post_arr = np.frombuffer(post_bytes, dtype=np.uint8)
    byte_changed = (base_arr != post_arr)
    pct_changed = float(np.mean(byte_changed))

    eps = 1e-12
    denom = np.abs(base_f) + eps
    rel_shift = np.abs(post_f - base_f) / denom
    meaningful = np.abs(base_f) > 1e-6
    if np.any(meaningful):
        rel_shift_mean = float(np.mean(rel_shift[meaningful]))
        rel_shift_median = float(np.median(rel_shift[meaningful]))
        rel_shift_max = float(np.max(rel_shift[meaningful]))
    else:
        rel_shift_mean = rel_shift_median = rel_shift_max = 0.0

    fro_delta = float(np.linalg.norm(post_f - base_f))
    fro_base = float(np.linalg.norm(base_f))
    rel_frob_scale = fro_delta / fro_base if fro_base > 0 else 0.0

    return {
        "pct_scales_changed": pct_changed,
        "rel_shift_mean": rel_shift_mean,
        "rel_shift_median": rel_shift_median,
        "rel_shift_max": rel_shift_max,
        "rel_frob": rel_frob_scale,
        "fro_delta": fro_delta,
        "fro_base": fro_base,
        "num_scales": int(base_f.size),
        "num_changed": int(np.sum(byte_changed)),
    }

def compute_mxfp8_stats(base_bytes, post_bytes, shape):
    base_arr = np.frombuffer(base_bytes, dtype=np.uint8)
    post_arr = np.frombuffer(post_bytes, dtype=np.uint8)

    byte_flip = (base_arr != post_arr)
    byte_flip_rate = float(np.mean(byte_flip))

    base_t = torch.frombuffer(bytearray(base_bytes), dtype=torch.uint8).view(torch.float8_e4m3fn)
    post_t = torch.frombuffer(bytearray(post_bytes), dtype=torch.uint8).view(torch.float8_e4m3fn)
    base_f = base_t.float().numpy().astype(np.float64)
    post_f = post_t.float().numpy().astype(np.float64)

    dW = post_f - base_f
    fro_dW = float(np.linalg.norm(dW))
    fro_base = float(np.linalg.norm(base_f))
    rel_frob = fro_dW / fro_base if fro_base > 0 else 0.0

    dot = float(np.sum(base_f * post_f))
    nb = float(np.linalg.norm(base_f))
    np_ = float(np.linalg.norm(post_f))
    cos_sim = dot / (nb * np_) if nb > 0 and np_ > 0 else 0.0

    return {
        "byte_flip_rate": byte_flip_rate,
        "rel_frob": rel_frob,
        "cos_sim": cos_sim,
        "fro_dW": fro_dW,
        "fro_base": fro_base,
        "total_bytes": int(len(base_arr)),
        "changed_bytes": int(np.sum(byte_flip)),
    }

# ---------------------------------------------------------------------------
# Statistical Tests (vectorized)
# ---------------------------------------------------------------------------

def mann_whitney_u(x, y):
    if len(x) == 0 or len(y) == 0:
        return {"U": 0.0, "p_value": 1.0, "n1": len(x), "n2": len(y)}
    result = stats.mannwhitneyu(x, y, alternative="two-sided")
    return {
        "U": float(result.statistic),
        "p_value": float(result.pvalue),
        "n1": len(x),
        "n2": len(y),
        "median_x": float(np.median(x)),
        "median_y": float(np.median(y)),
        "mean_x": float(np.mean(x)),
        "mean_y": float(np.mean(y)),
    }

def permutation_test(x, y, n_perm=N_PERM, seed=SEED):
    """Vectorized permutation test for difference in medians.
    Uses numpy broadcasting to compute all permutations at once."""
    rng = np.random.default_rng(seed)
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    observed = float(np.median(x) - np.median(y))
    combined = np.concatenate([x, y])
    n_x = len(x)
    n_total = len(combined)

    # Generate all permutation indices at once: (n_perm, n_total)
    # For each permutation, we shuffle and take first n_x as group x
    # Vectorized approach: generate random keys and argsort
    count = 0
    batch_size = 1000
    n_batches = (n_perm + batch_size - 1) // batch_size
    for b in range(n_batches):
        sz = min(batch_size, n_perm - b * batch_size)
        # Random matrix (sz, n_total), argsort along axis 1 gives permutations
        rand_keys = rng.standard_normal((sz, n_total))
        perm_indices = np.argsort(rand_keys, axis=1)
        permuted = combined[perm_indices]  # (sz, n_total)
        perm_x = permuted[:, :n_x]
        perm_y = permuted[:, n_x:]
        perm_diffs = np.median(perm_x, axis=1) - np.median(perm_y, axis=1)
        count += int(np.sum(np.abs(perm_diffs) >= abs(observed)))

    p_value = (count + 1) / (n_perm + 1)
    return {
        "observed_diff": observed,
        "p_value": float(p_value),
        "n_perm": n_perm,
    }

def kruskal_wallis(*groups):
    groups = [g for g in groups if len(g) > 0]
    if len(groups) < 2:
        return {"H": 0.0, "p_value": 1.0, "n_groups": len(groups)}
    result = stats.kruskal(*groups)
    return {
        "H": float(result.statistic),
        "p_value": float(result.pvalue),
        "n_groups": len(groups),
        "group_sizes": [len(g) for g in groups],
        "group_medians": [float(np.median(g)) for g in groups],
    }

def holm_bonferroni(p_values, alpha=ALPHA):
    n = len(p_values)
    if n == 0:
        return []
    indexed = sorted(enumerate(p_values), key=lambda x: x[1])
    results = [None] * n
    for rank, (idx, p) in enumerate(indexed):
        corrected = min(1.0, p * (n - rank))
        reject = corrected < alpha
        results[idx] = {"reject": reject, "corrected_p": float(corrected),
                        "raw_p": float(p)}
    return results

# ---------------------------------------------------------------------------
# Main Execution
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    np.random.seed(SEED)
    torch.manual_seed(SEED)
    torch.set_num_threads(min(8, os.cpu_count() or 4))

    OUT_DIR.mkdir(parents=True, exist_ok=True)

    script_path = Path(__file__)
    script_sha256 = hashlib.sha256(script_path.read_bytes()).hexdigest()

    print("=" * 70)
    print("Stage-1 Inkling-2 Mini Control-Plane Tomography (OPTIMIZED)")
    print("=" * 70)

    # --- Step 1: Read local header ---
    print("\n[1/7] Reading local safetensors header...")
    local_hdr, local_hdr_len = read_local_header(LOCAL_BLOB)
    print(f"  Local header: {local_hdr_len} bytes, {len(local_hdr)} entries")

    # --- Step 2: Fetch & verify remote header ---
    print("\n[2/7] Fetching remote header for verification...")
    fetcher = RangeFetcher(REMOTE_URL)
    # Fetch first 8 bytes for header length
    data8 = fetcher.fetch(0, 7)
    hdr_len = struct.unpack("<Q", data8[:8])[0]
    hdr_bytes = fetcher.fetch(8, 8 + hdr_len - 1)
    remote_hdr = json.loads(hdr_bytes)
    remote_hdr_len = hdr_len
    print(f"  Remote header: {remote_hdr_len} bytes, {len(remote_hdr)} entries")

    if local_hdr_len != remote_hdr_len:
        raise ValueError(f"Header length mismatch: local={local_hdr_len} remote={remote_hdr_len}")

    n_tensors = verify_headers_match(local_hdr, remote_hdr)
    print(f"  VERIFIED: {n_tensors} tensors, byte-aligned twins")

    # --- Step 3: Build tensor plan ---
    print("\n[3/7] Building tensor selection plan...")
    plan = build_tensor_plan(local_hdr, local_hdr_len)
    total_bytes = sum(p["nbytes"] for p in plan)
    total_mib = total_bytes / (1024 * 1024)
    print(f"  Planned tensors: {len(plan)}")
    print(f"  Total bytes: {total_bytes:,} ({total_mib:.1f} MiB)")

    if total_bytes > MAX_BYTES_BUDGET:
        raise ValueError(f"Byte budget exceeded: {total_mib:.1f} MiB > {MAX_BYTES_BUDGET / (1024*1024)} MiB")

    family_bytes = defaultdict(int)
    family_count = defaultdict(int)
    for p in plan:
        family_bytes[p["family"]] += p["nbytes"]
        family_count[p["family"]] += 1
    for fam in sorted(family_bytes):
        print(f"    {fam:20s}: {family_count[fam]:4d} tensors, {family_bytes[fam] / (1024*1024):8.1f} MiB")

    # --- Step 4: Parallel stream & compare ---
    print("\n[4/7] Streaming and comparing tensors (parallel, 8 workers)...")
    local_reader = LocalReader(LOCAL_BLOB)

    # Build fetch ranges
    fetch_ranges = [(p["abs_start"], p["abs_end"] - 1) for p in plan]

    t_fetch_start = time.time()
    remote_data_list = fetcher.fetch_many(fetch_ranges)
    t_fetch_elapsed = time.time() - t_fetch_start
    print(f"  Fetched {len(plan)} ranges in {t_fetch_elapsed:.1f}s "
          f"({fetcher.total_bytes / (1024*1024):.1f} MiB, {fetcher.n_requests} requests)")

    results = []
    controller_deltas = {}  # (layer, comp, role) -> dW flattened FP32 (cached for H4)

    t_compute_start = time.time()
    for i, p in enumerate(plan):
        name = p["name"]
        fam = p["family"]
        dtype = p["dtype"]
        shape = p["shape"]

        remote_data = remote_data_list[i]
        local_data = local_reader.read(p["abs_start"], p["abs_end"])

        entry = {
            "name": name,
            "family": fam,
            "tags": p["tags"],
            "dtype": dtype,
            "shape": shape,
            "nbytes": p["nbytes"],
            "byte_identical": remote_data == local_data,
        }

        if remote_data == local_data:
            entry["identical"] = True
            entry["stats"] = None
            results.append(entry)
            continue

        entry["identical"] = False

        # Compute effective shape for sliced tensors (e.g. first N experts)
        eff_shape = shape
        if p["slice_info"] is not None:
            n_exp = p["slice_info"]["num_experts"]
            eff_shape = [n_exp] + list(shape[1:])

        try:
            if fam == "expert" and not p["tags"]["is_scale"]:
                if dtype == "U8":
                    num_exp = p["tags"]["num_experts"]
                    entry["stats"] = compute_nvfp4_stats(
                        local_data, remote_data, eff_shape, num_exp)
                    entry["stats"]["quant_format"] = "NVFP4"
                elif dtype == "F8_E4M3":
                    entry["stats"] = compute_mxfp8_stats(
                        local_data, remote_data, eff_shape)
                    entry["stats"]["quant_format"] = "MXFP8"
                else:
                    raise ValueError(f"Unexpected expert dtype {dtype}")
            elif fam == "expert" and p["tags"]["is_scale"]:
                entry["stats"] = compute_scale_stats(
                    local_data, remote_data, dtype, eff_shape)
            elif dtype in ("BF16", "F32", "F16"):
                base_t = bytes_to_tensor(local_data, dtype, shape)
                post_t = bytes_to_tensor(remote_data, dtype, shape)
                base_f = to_float32(base_t, dtype)
                post_f = to_float32(post_t, dtype)
                entry["stats"] = compute_matrix_stats(base_f, post_f, dtype, shape)
                # Cache controller deltas for H4 (no re-fetch!)
                if fam == "controller":
                    dW = (post_f - base_f).flatten()
                    L = p["tags"]["layer"]
                    comp = p["tags"]["component"]
                    role = p["tags"]["role"]
                    controller_deltas[(L, comp, role)] = dW
            elif dtype == "U8":
                entry["stats"] = compute_nvfp4_stats(
                    local_data, remote_data, shape, 1)
            elif dtype == "F8_E4M3":
                entry["stats"] = compute_mxfp8_stats(
                    local_data, remote_data, shape)
            else:
                entry["stats"] = {"error": f"Unhandled dtype {dtype}"}
        except Exception as e:
            entry["stats"] = {"error": str(e)}

        results.append(entry)

        if (i + 1) % 50 == 0 or i == len(plan) - 1:
            n_ident = sum(1 for r in results if r.get("identical"))
            n_diff = sum(1 for r in results if not r.get("identical"))
            print(f"  [{i+1}/{len(plan)}] ident={n_ident} diff={n_diff}")

    t_compute_elapsed = time.time() - t_compute_start
    print(f"  Computed stats in {t_compute_elapsed:.1f}s")
    local_reader.close()

    # --- Step 5: Aggregate statistics ---
    print("\n[5/7] Aggregating statistics...")

    def get_rel_frob(entry):
        s = entry.get("stats")
        if s is None or "error" in s:
            return None
        return s.get("rel_frob")

    def get_norm_erank(entry):
        s = entry.get("stats")
        if s is None or "error" in s:
            return None
        return s.get("norm_erank")

    h1_control_rel_frob = []
    h1_control_erank = []
    h1_attention_rel_frob = []
    h1_attention_erank = []
    h1_router_rel_frob = []
    h1_router_erank = []

    h2_by_role = defaultdict(list)
    h2_by_component = defaultdict(list)
    h2_by_role_erank = defaultdict(list)

    h3_zone_family = defaultdict(lambda: defaultdict(list))

    h5_nvfp4_nibble_rates = []
    h5_nvfp4_scale_change_rates = []
    h5_mxfp8_byte_flip_rates = []

    for entry in results:
        fam = entry["family"]
        tags = entry["tags"]
        stats_ = entry.get("stats")

        if stats_ is None or "error" in stats_:
            continue

        rf = get_rel_frob(entry)
        er = get_norm_erank(entry)
        zone = tags.get("zone", "unknown")

        if fam == "controller":
            if rf is not None:
                h1_control_rel_frob.append(rf)
            if er is not None:
                h1_control_erank.append(er)
            role = tags.get("role")
            comp = tags.get("component")
            if rf is not None and role:
                h2_by_role[role].append(rf)
                h2_by_role_erank[role].append(er if er is not None else 0.0)
            if rf is not None and comp:
                h2_by_component[comp].append(rf)
        elif fam == "attn_res_cross":
            if rf is not None:
                h1_control_rel_frob.append(rf)
            if er is not None:
                h1_control_erank.append(er)
        elif fam == "attn_proj":
            if rf is not None:
                h1_attention_rel_frob.append(rf)
            if er is not None:
                h1_attention_erank.append(er)
        elif fam == "router":
            if rf is not None:
                h1_router_rel_frob.append(rf)
            if er is not None:
                h1_router_erank.append(er)

        if rf is not None:
            h3_zone_family[zone][fam].append(rf)

        if fam == "expert":
            if stats_.get("quant_format") == "NVFP4":
                h5_nvfp4_nibble_rates.append(stats_["nibble_flip_rate"])
            elif stats_.get("quant_format") == "MXFP8":
                h5_mxfp8_byte_flip_rates.append(stats_["byte_flip_rate"])
            if tags.get("is_scale"):
                h5_nvfp4_scale_change_rates.append(stats_.get("pct_scales_changed", 0.0))

    # --- Step 6: Hypothesis tests ---
    print("\n[6/7] Running hypothesis tests...")

    all_p_values = []
    hypotheses = {}

    # H1: Control-Plane Concentration
    print("  H1: Control-plane concentration...")
    h1_attn_vs_ctrl = mann_whitney_u(h1_control_rel_frob, h1_attention_rel_frob)
    h1_router_vs_ctrl = mann_whitney_u(h1_control_rel_frob, h1_router_rel_frob)
    h1_perm_attn = permutation_test(h1_control_rel_frob, h1_attention_rel_frob)
    h1_perm_router = permutation_test(h1_control_rel_frob, h1_router_rel_frob)
    h1_erank_attn = mann_whitney_u(h1_control_erank, h1_attention_erank)
    h1_erank_router = mann_whitney_u(h1_control_erank, h1_router_erank)

    hypotheses["H1"] = {
        "description": "Control-plane (controllers + attn_res) shows higher rel_frob than attention/router",
        "control_n": len(h1_control_rel_frob),
        "attention_n": len(h1_attention_rel_frob),
        "router_n": len(h1_router_rel_frob),
        "control_median_rel_frob": float(np.median(h1_control_rel_frob)) if h1_control_rel_frob else None,
        "attention_median_rel_frob": float(np.median(h1_attention_rel_frob)) if h1_attention_rel_frob else None,
        "router_median_rel_frob": float(np.median(h1_router_rel_frob)) if h1_router_rel_frob else None,
        "mw_control_vs_attention": h1_attn_vs_ctrl,
        "mw_control_vs_router": h1_router_vs_ctrl,
        "perm_control_vs_attention": h1_perm_attn,
        "perm_control_vs_router": h1_perm_router,
        "mw_erank_control_vs_attention": h1_erank_attn,
        "mw_erank_control_vs_router": h1_erank_router,
    }
    all_p_values.extend([
        h1_attn_vs_ctrl["p_value"],
        h1_router_vs_ctrl["p_value"],
        h1_perm_attn["p_value"],
        h1_perm_router["p_value"],
    ])

    # H2: forget vs gain vs down asymmetry
    print("  H2: Loop controller role asymmetry...")
    h2_roles = ["down", "forget", "gain"]
    h2_groups = [h2_by_role[r] for r in h2_roles if h2_by_role[r]]
    h2_kw = kruskal_wallis(*h2_groups)
    h2_pairwise = {}
    for i, r1 in enumerate(h2_roles):
        for r2 in h2_roles[i+1:]:
            if h2_by_role[r1] and h2_by_role[r2]:
                key = f"{r1}_vs_{r2}"
                h2_pairwise[key] = mann_whitney_u(h2_by_role[r1], h2_by_role[r2])
                all_p_values.append(h2_pairwise[key]["p_value"])
    h2_comp_kw = kruskal_wallis(*[h2_by_component[c] for c in ["attn", "k", "v", "mlp"] if h2_by_component[c]])
    all_p_values.append(h2_kw["p_value"])
    all_p_values.append(h2_comp_kw["p_value"])

    hypotheses["H2"] = {
        "description": "forget/gain/down roles show asymmetric rel_frob within loop controllers",
        "role_counts": {r: len(h2_by_role[r]) for r in h2_roles},
        "role_medians": {r: float(np.median(h2_by_role[r])) if h2_by_role[r] else None for r in h2_roles},
        "role_means": {r: float(np.mean(h2_by_role[r])) if h2_by_role[r] else None for r in h2_roles},
        "kruskal_wallis_roles": h2_kw,
        "pairwise": h2_pairwise,
        "component_counts": {c: len(h2_by_component[c]) for c in ["attn", "k", "v", "mlp"]},
        "component_medians": {c: float(np.median(h2_by_component[c])) if h2_by_component[c] else None for c in ["attn", "k", "v", "mlp"]},
        "kruskal_wallis_components": h2_comp_kw,
    }

    # H3: Architectural zone gradient
    print("  H3: Architectural zone gradient...")
    h3_results = {}
    zones = [ZONE_PRE_LOOP, ZONE_LOOPED, ZONE_POST_NVFP4, ZONE_TAIL_MXFP8]
    for fam in ["router", "norm", "attn_proj", "controller", "expert"]:
        zone_groups = []
        zone_labels = []
        for z in zones:
            vals = h3_zone_family[z].get(fam, [])
            if vals:
                zone_groups.append(vals)
                zone_labels.append(z)
        if len(zone_groups) >= 2:
            kw = kruskal_wallis(*zone_groups)
            h3_results[fam] = {
                "zones": zone_labels,
                "counts": [len(g) for g in zone_groups],
                "medians": [float(np.median(g)) for g in zone_groups],
                "means": [float(np.mean(g)) for g in zone_groups],
                "kruskal_wallis": kw,
            }
            all_p_values.append(kw["p_value"])

    hypotheses["H3"] = {
        "description": "rel_frob varies by architectural zone (pre_loop/looped/post_nvfp4/tail_mxfp8)",
        "by_family": h3_results,
    }

    # H4: Subspace orthogonality of controller deltas (using CACHED deltas — no re-fetch!)
    print("  H4: Controller subspace orthogonality (cached deltas)...")
    h4_cosines = []
    h4_null_cosines = []
    rng = np.random.default_rng(SEED)

    components = ["attn", "k", "v", "mlp"]
    roles = ["down", "forget", "gain"]
    for L in range(6, 18):
        for role in roles:
            deltas = {}
            for comp in components:
                key = (L, comp, role)
                if key in controller_deltas:
                    deltas[comp] = controller_deltas[key]
            comps_present = list(deltas.keys())
            for i, c1 in enumerate(comps_present):
                for c2 in comps_present[i+1:]:
                    d1, d2 = deltas[c1], deltas[c2]
                    if len(d1) != len(d2):
                        continue
                    n1 = np.linalg.norm(d1)
                    n2 = np.linalg.norm(d2)
                    if n1 == 0 or n2 == 0:
                        continue
                    cos = float(np.dot(d1, d2) / (n1 * n2))
                    h4_cosines.append(cos)
                    sign = rng.choice([-1.0, 1.0], size=len(d2))
                    d2_null = d2 * sign
                    n2n = np.linalg.norm(d2_null)
                    if n2n > 0:
                        cos_null = float(np.dot(d1, d2_null) / (n1 * n2n))
                        h4_null_cosines.append(cos_null)

    if h4_cosines and h4_null_cosines:
        h4_mw = mann_whitney_u(h4_cosines, h4_null_cosines)
        h4_perm = permutation_test(h4_cosines, h4_null_cosines)
        all_p_values.append(h4_mw["p_value"])
        all_p_values.append(h4_perm["p_value"])
    else:
        h4_mw = {"p_value": 1.0, "U": 0.0}
        h4_perm = {"p_value": 1.0, "observed_diff": 0.0}

    hypotheses["H4"] = {
        "description": "Controller delta subspaces are non-orthogonal (cos > null)",
        "n_pairs": len(h4_cosines),
        "mean_cosine": float(np.mean(h4_cosines)) if h4_cosines else None,
        "median_cosine": float(np.median(h4_cosines)) if h4_cosines else None,
        "mean_null_cosine": float(np.mean(h4_null_cosines)) if h4_null_cosines else None,
        "median_null_cosine": float(np.median(h4_null_cosines)) if h4_null_cosines else None,
        "mw_vs_null": h4_mw,
        "perm_vs_null": h4_perm,
    }

    # H5: NVFP4 nibble-flip vs scale-shift vs MXFP8
    print("  H5: NVFP4 nibble-flip vs scale-shift vs MXFP8...")
    h5_nvfp4_nibble_mean = float(np.mean(h5_nvfp4_nibble_rates)) if h5_nvfp4_nibble_rates else None
    h5_nvfp4_nibble_median = float(np.median(h5_nvfp4_nibble_rates)) if h5_nvfp4_nibble_rates else None
    h5_scale_change_mean = float(np.mean(h5_nvfp4_scale_change_rates)) if h5_nvfp4_scale_change_rates else None
    h5_scale_change_median = float(np.median(h5_nvfp4_scale_change_rates)) if h5_nvfp4_scale_change_rates else None
    h5_mxfp8_flip_mean = float(np.mean(h5_mxfp8_byte_flip_rates)) if h5_mxfp8_byte_flip_rates else None
    h5_mxfp8_flip_median = float(np.median(h5_mxfp8_byte_flip_rates)) if h5_mxfp8_byte_flip_rates else None

    if h5_nvfp4_nibble_rates and h5_mxfp8_byte_flip_rates:
        h5_mw = mann_whitney_u(h5_nvfp4_nibble_rates, h5_mxfp8_byte_flip_rates)
        all_p_values.append(h5_mw["p_value"])
    else:
        h5_mw = {"p_value": 1.0}

    hypotheses["H5"] = {
        "description": "NVFP4 nibble-flip rate vs block-scale shift vs MXFP8 byte-flip rate",
        "nvfp4_nibble_flip_rates": h5_nvfp4_nibble_rates,
        "nvfp4_nibble_mean": h5_nvfp4_nibble_mean,
        "nvfp4_nibble_median": h5_nvfp4_nibble_median,
        "nvfp4_scale_change_rates": h5_nvfp4_scale_change_rates,
        "nvfp4_scale_change_mean": h5_scale_change_mean,
        "nvfp4_scale_change_median": h5_scale_change_median,
        "mxfp8_byte_flip_rates": h5_mxfp8_byte_flip_rates,
        "mxfp8_byte_flip_mean": h5_mxfp8_flip_mean,
        "mxfp8_byte_flip_median": h5_mxfp8_flip_median,
        "mw_nvfp4_vs_mxfp8": h5_mw,
    }

    # Holm-Bonferroni correction
    print("  Applying Holm-Bonferroni correction...")
    hb_results = holm_bonferroni(all_p_values)
    n_rejected = sum(1 for r in hb_results if r["reject"])
    print(f"  {n_rejected}/{len(hb_results)} tests reject at alpha={ALPHA}")

    # --- Step 7: Build results JSON ---
    print("\n[7/7] Writing results...")

    t_elapsed = time.time() - t_start

    family_summaries = {}
    for fam in sorted(set(p["family"] for p in plan)):
        entries = [r for r in results if r["family"] == fam]
        n_total = len(entries)
        n_identical = sum(1 for r in entries if r.get("identical"))
        n_changed = n_total - n_identical

        rel_frobs = []
        norm_eranks = []
        cos_sims = []
        for r in entries:
            s = r.get("stats")
            if s and "error" not in s:
                if "rel_frob" in s:
                    rel_frobs.append(s["rel_frob"])
                if "norm_erank" in s:
                    norm_eranks.append(s["norm_erank"])
                if "cos_sim" in s:
                    cos_sims.append(s["cos_sim"])

        family_summaries[fam] = {
            "n_tensors": n_total,
            "n_identical": n_identical,
            "n_changed": n_changed,
            "pct_changed": 100.0 * n_changed / n_total if n_total > 0 else 0.0,
            "rel_frob_median": float(np.median(rel_frobs)) if rel_frobs else None,
            "rel_frob_mean": float(np.mean(rel_frobs)) if rel_frobs else None,
            "rel_frob_max": float(np.max(rel_frobs)) if rel_frobs else None,
            "norm_erank_median": float(np.median(norm_eranks)) if norm_eranks else None,
            "cos_sim_median": float(np.median(cos_sims)) if cos_sims else None,
        }

    # Split controllers by role for the findings table
    controller_role_summaries = {}
    for role in ["down", "forget", "gain"]:
        entries = [r for r in results if r["family"] == "controller" and r["tags"].get("role") == role]
        rel_frobs = []
        rel_specs = []
        cos_sims = []
        norm_eranks = []
        for r in entries:
            s = r.get("stats")
            if s and "error" not in s:
                if "rel_frob" in s:
                    rel_frobs.append(s["rel_frob"])
                if "rel_spec" in s:
                    rel_specs.append(s["rel_spec"])
                if "cos_sim" in s:
                    cos_sims.append(s["cos_sim"])
                if "norm_erank" in s:
                    norm_eranks.append(s["norm_erank"])
        controller_role_summaries[role] = {
            "n_tensors": len(entries),
            "n_changed": sum(1 for r in entries if not r.get("identical")),
            "rel_frob_median": float(np.median(rel_frobs)) if rel_frobs else None,
            "rel_spec_median": float(np.median(rel_specs)) if rel_specs else None,
            "cos_sim_median": float(np.median(cos_sims)) if cos_sims else None,
            "norm_erank_median": float(np.median(norm_eranks)) if norm_eranks else None,
        }

    # Attention by projection
    attn_proj_summaries = {}
    for proj in ["q", "k", "v", "o"]:
        entries = [r for r in results if r["family"] == "attn_proj" and r["tags"].get("proj") == proj]
        rel_frobs = []
        rel_specs = []
        cos_sims = []
        norm_eranks = []
        for r in entries:
            s = r.get("stats")
            if s and "error" not in s:
                if "rel_frob" in s:
                    rel_frobs.append(s["rel_frob"])
                if "rel_spec" in s:
                    rel_specs.append(s["rel_spec"])
                if "cos_sim" in s:
                    cos_sims.append(s["cos_sim"])
                if "norm_erank" in s:
                    norm_eranks.append(s["norm_erank"])
        attn_proj_summaries[proj] = {
            "n_tensors": len(entries),
            "n_changed": sum(1 for r in entries if not r.get("identical")),
            "rel_frob_median": float(np.median(rel_frobs)) if rel_frobs else None,
            "rel_spec_median": float(np.median(rel_specs)) if rel_specs else None,
            "cos_sim_median": float(np.median(cos_sims)) if cos_sims else None,
            "norm_erank_median": float(np.median(norm_eranks)) if norm_eranks else None,
        }

    zone_summaries = {}
    for zone in zones:
        entries = [r for r in results if r["tags"].get("zone") == zone]
        rel_frobs = []
        for r in entries:
            s = r.get("stats")
            if s and "error" not in s and "rel_frob" in s:
                rel_frobs.append(s["rel_frob"])
        zone_summaries[zone] = {
            "n_tensors": len(entries),
            "rel_frob_median": float(np.median(rel_frobs)) if rel_frobs else None,
            "rel_frob_mean": float(np.mean(rel_frobs)) if rel_frobs else None,
        }

    output = {
        "meta": {
            "script_sha256": script_sha256,
            "script_name": script_path.name,
            "timestamp_unix": t_start,
            "runtime_seconds": t_elapsed,
            "fetch_seconds": t_fetch_elapsed,
            "compute_seconds": t_compute_elapsed,
            "seed": SEED,
            "n_permutations": N_PERM,
            "alpha": ALPHA,
            "local_file": LOCAL_BLOB,
            "local_file_size": os.path.getsize(LOCAL_BLOB),
            "remote_url": REMOTE_URL,
            "header_length": local_hdr_len,
            "n_tensors_total": n_tensors,
            "n_tensors_sampled": len(plan),
            "total_bytes_planned": total_bytes,
            "total_bytes_downloaded": fetcher.total_bytes,
            "total_mib_downloaded": fetcher.total_bytes / (1024 * 1024),
            "n_http_requests": fetcher.n_requests,
            "cpu_only": True,
            "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        },
        "family_summaries": family_summaries,
        "controller_role_summaries": controller_role_summaries,
        "attn_proj_summaries": attn_proj_summaries,
        "zone_summaries": zone_summaries,
        "hypotheses": hypotheses,
        "holm_bonferroni": {
            "n_tests": len(all_p_values),
            "n_rejected": n_rejected,
            "alpha": ALPHA,
            "results": hb_results,
        },
        "per_tensor_results": results,
    }

    results_path = OUT_DIR / "STAGE1_RESULTS.json"
    with open(results_path, "w") as f:
        json.dump(output, f, indent=1, default=str)
    print(f"  Results written to {results_path}")

    fetcher.close()

    print(f"\n  Runtime: {t_elapsed:.1f}s (fetch={t_fetch_elapsed:.1f}s, compute={t_compute_elapsed:.1f}s)")
    print(f"  Downloaded: {fetcher.total_bytes / (1024*1024):.1f} MiB in {fetcher.n_requests} requests")

    # Print summary
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    for fam, s in family_summaries.items():
        rf_str = f"{s['rel_frob_median']:.6f}" if s['rel_frob_median'] is not None else "N/A"
        print(f"  {fam:20s}: {s['n_changed']:4d}/{s['n_tensors']:4d} changed "
              f"({s['pct_changed']:5.1f}%)  rel_frob_med={rf_str}")
    print(f"\n  Holm-Bonferroni: {n_rejected}/{len(all_p_values)} tests reject")
    print(f"  Total downloaded: {fetcher.total_bytes / (1024*1024):.1f} MiB")
    print(f"  Runtime: {t_elapsed:.1f}s")


if __name__ == "__main__":
    main()
