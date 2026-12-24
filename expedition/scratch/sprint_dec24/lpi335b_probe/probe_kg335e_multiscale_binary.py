#!/usr/bin/env python3
"""KG-335E: Multi-Scale Binary 0/1 Temporal Register Falsification Probe (LPI-335b).

Zero-cloud-cost ($0.00), CPU-only, deterministic, R4 3-mode clean, zero bare asserts.
Tests four levels of abstraction on real cached Qwen2.5-1.5B activations + Hopper H200
G6 wave-occupancy physics, incorporating Astra's tightened nulls (KG-335D):

  - Level 3 (KG-335E-WEIGHT): Real 28-layer Qwen2.5-1.5B (T=512 multi-domain tokens:
      128 Code-1 + 128 Prose + 128 Math + 128 Code-2) Binary Weight-Occurrence Raster
      (WBR-8, g=128 & g=64 tiles):
        (a) Exact Fraction WBR-8 two-level coding vs dense, uniform null, Astra's
            row-preserving null, and tile-marginal/token-order temporal null + exact
            Astra crossover q > (a + 1/C)/8.
        (b) 1-bit POPCNT(W_a & W_b) co-activation graph recovery vs FP32 correlation
            AND causal handover POPCNT(W_a & (W_b >> 1)) vs time-reversed null
            POPCNT(W_a & (W_b << 1)) and 100-seed token-order shuffled null.
        (c) Strictly causal Zero-Float Binary-Raster Weight Prefetcher vs static
            magnitude, running frequency, and 1-step persistence (recall, energy
            capture, waste, exact-semantics & lossy HBM bytes saved).
  - Level 2 (KG-335E-GPU): Hopper H200 (P=132 SMs, 65536 regs/SM, 228 KB SMEM/SM,
      4800 GB/s HBM) Qwen3-4B (qkv/o/gate_up/down) G6 split_K (11/13) vs pow2 (8/32)
      vs split_K=1 binary SM void raster, hole-filling co-scheduling vs Astra's strict
      continuous work-conserving CUDA multi-stream baseline + reg/SMEM/HBM collisions.
  - Level 1 (KG-335E-PULSE): 1-Bit Sigma-Delta / Lindley pulse-carry coding on real
      Qwen2.5-1.5B bursty activation streams vs synchronous 4/8-bit PCM (binary & Gray)
      and lossy threshold clipping + exact Nyquist/OSR slew-rate & AER T4 obstructions.
  - Level 4 (KG-335E-CREATIVE):
      (i)   Dyadic Temporal OR-Mipmap (1 -> 8 -> 64 -> 512 octree in time) on real
            Qwen2.5-1.5B attention sparsity (336 Q-heads & 56 GQA KV-heads): exact
            0-false-skip speedup vs Astra row-preserving null + online causal check.
      (ii)  Differential XOR Weight-Cloud Piano Roll across domain boundaries vs
            residual-norm & FP32 cosine-jump + round-trip verified uint8 TWCR-v1 wire
            schema for transverse-interp GUI.
      (iii) Binary [AND-Core, OR-Hull] Interval Lattice & 1-bit Boolean modular domain
            slicing vs continuous FP32 LPI-333b differential circuit support.

Run verification (3-mode R4 parity):
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B probe_kg335e_multiscale_binary.py
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -O -B probe_kg335e_multiscale_binary.py /tmp/opt.json
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -W error probe_kg335e_multiscale_binary.py /tmp/warn.json
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import random
import struct
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

import torch
import torch.nn.functional as F
from safetensors import safe_open
from tokenizers import Tokenizer

SCRIPT_DIR = Path(__file__).resolve().parent
OUT_DEFAULT = SCRIPT_DIR / "KG335E_RESULTS.json"
MODEL_SNAP = Path(
    "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/"
    "snapshots/8faed761d45a263340a0528343f099c05c9a4323"
)

# Real Qwen2.5-1.5B architecture constants (verified against config.json)
QWEN_LAYERS = 28
QWEN_HIDDEN = 1536
QWEN_FFN = 8960
QWEN_Q_HEADS = 12
QWEN_KV_HEADS = 2
QWEN_HEAD_DIM = 128
QWEN_ROPE_THETA = 1000000.0
QWEN_RMS_EPS = 1e-6

# Sequence geometry: T = 512 = 4 * 128 = 8^3 (exact 4-level dyadic octree!)
SEG_LEN = 128
T_TOTAL = 512
WBR_WINDOW = 8
N_ROWS = T_TOTAL // WBR_WINDOW  # 64 rows of 8 ticks
TILE_G128 = 128
N_TILES_G128 = QWEN_FFN // TILE_G128  # 70 tiles/layer
TILE_G64 = 64
N_TILES_G64 = QWEN_FFN // TILE_G64  # 140 tiles/layer
SAMPLED_LAYERS = (0, 5, 11, 17, 22, 27)
GRANULARITY_LAYERS = (0, 7, 14, 21, 27)

# Deterministic real multi-domain corpus blocks (each >160 tokens, sliced to exact 128)
TEXT_CODE_1 = """from fractions import Fraction

def waves(width, split_k, num_sms):
    return -((-width * split_k) // num_sms)

def slack(width, split_k, num_sms):
    return (-width * split_k) % num_sms

def slack_records(width, num_sms, max_split):
    su, ru = 1, (-width) % num_sms
    sl, rl = 1, width % num_sms
    records = [(su, ru)]
    if ru == 0:
        return records
    while su + sl <= max_split:
        cand = su + sl
        if ru >= rl:
            su, ru = cand, ru - rl
            records.append((su, ru))
            if ru == 0:
                return records
        else:
            sl, rl = cand, rl - ru
    return records

def lower_convex_hull(records):
    hull = []
    for s, r in records:
        while len(hull) >= 2:
            s1, r1 = hull[-2]
            s2, r2 = hull[-1]
            if (r2 - r1) * (s - s1) >= (r - r1) * (s2 - s1):
                hull.pop()
            else:
                break
        hull.append((s, r))
    return hull

def optimal_split_factor(width, num_sms, max_split, alpha):
    hull = lower_convex_hull(slack_records(width, num_sms, max_split))
    best_s = hull[0][0]
    best_cost = Fraction(waves(width, best_s, num_sms), best_s)
    for s, _ in hull:
        c = Fraction(waves(width, s, num_sms), s) + alpha * (1 - Fraction(1, s))
        if c < best_cost:
            best_cost = c
            best_s = s
    return best_s
"""

TEXT_PROSE = """In the early decades of electrical telegraphy, engineers confronted a stark physical asymmetry between silence and impulse. Sending a pulse required charging the capacitance of miles of copper wire against ground, whereas leaving the line quiet consumed almost nothing. Operators soon noticed that messages were not uniformly scattered in time; bursts of dense signaling alternated with long quiescent gaps while relays settled or stations waited for handshakes. Decades later, Claude Shannon formalized the distinction between symbol rate and information rate by proving that unequal letter durations shift the optimal source distribution away from uniformity toward an exponential Gibbs measure. Modern neural accelerators face a surprisingly parallel bottleneck. Although silicon transistors can execute trillions of fused multiply-add operations per second, feeding those arithmetic units from off-chip high-bandwidth memory dominates both latency and energy. During autoregressive decoding at small batch sizes, every token pulls billions of weight parameters across narrow memory channels, leaving vast swaths of compute pipelines idle whenever memory controllers stall or wave tails fall short of the full processor grid. Understanding whether temporal silence in neural weights and attention maps carries genuine structural predictability, rather than mere static frequency skew, determines whether event-driven sparse hardware can surpass dense streaming kernels.
"""

TEXT_MATH = """Theorem 1 (Unequal-Cost Channel Capacity). Let an alphabet consist of two letters with strictly positive costs c_0 = 1 and c_1 = k > 1. Define the unique real root rho > 1 of the characteristic equation rho^(-1) + rho^(-k) = 1, and define the Gibbs distribution g_i = rho^(-c_i) for i in {0, 1}. For any probability distribution u on {0, 1}, the Shannon entropy H(u) satisfies the exact identity H(u) = E_u[c] * log_2(rho) - D_KL(u || g), where D_KL(u || g) >= 0 with equality if and only if u = g. Consequently, the maximum bits per unit cost equals log_2(rho), strictly exceeding the uniform rate 2 / (1 + k) for every k > 1.

Lemma 2 (Lindley Backlog Recursion and Charge Conservation). Let A_t >= 0 denote the non-negative arrival charge at discrete step t = 0, 1, ..., N - 1, and let q > 0 denote the unit pulse quantum. Define the causal carry state recursively by u_t = u_{t-1} + A_t - q * b_t with u_{-1} = 0 and binary firing indicator b_t = 1 if u_{t-1} + A_t >= q else 0. Summing the telescopic difference u_t - u_{t-1} from t = 0 to N - 1 yields q * sum_{t=0}^{N-1} b_t = sum_{t=0}^{N-1} A_t - u_{N-1}. Therefore, whenever the long-run arrival rate stays strictly below q and u_t remains bounded by a constant M, the time-averaged pulse rate converges to the exact mean arrival rate with error O(M / N) and zero dropped charge quanta.
"""

TEXT_CODE_2 = """import struct
from collections import deque

class OctreeTemporalMipmap:
    def __init__(self, length, fanout=8):
        if length <= 0 or fanout != 8:
            raise ValueError("length must be positive and fanout must be 8")
        self.length = length
        self.levels = []

    def build(self, bits):
        cur = [1 if v else 0 for v in bits]
        self.levels = [cur]
        while len(cur) > 1:
            nxt = []
            for idx in range(0, len(cur), 8):
                chunk = cur[idx : idx + 8]
                nxt.append(1 if any(chunk) else 0)
            self.levels.append(nxt)
            cur = nxt
        return len(self.levels)

    def query_active_indices(self):
        if not self.levels or self.levels[-1][0] == 0:
            return [], 1
        visited = 1
        active = []
        stack = [(len(self.levels) - 1, 0)]
        while stack:
            lvl, pos = stack.pop()
            if lvl == 0:
                active.append(pos)
                continue
            child_lvl = lvl - 1
            base = pos * 8
            child_arr = self.levels[child_lvl]
            limit = min(base + 8, len(child_arr))
            for c_idx in range(limit - 1, base - 1, -1):
                visited += 1
                if child_arr[c_idx]:
                    stack.append((child_lvl, c_idx))
        return active, visited

def encode_wire_header(n_layers, n_tiles, tick_start, payload_len, flags):
    return struct.pack("<4sBBHHII", b"TWCR", 1, flags, n_layers, n_tiles, tick_start, payload_len)
"""


def check(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def setup_environment() -> None:
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    check(
        os.environ.get("CUDA_VISIBLE_DEVICES", "") == "" and not torch.cuda.is_initialized(),
        "R4 violation: must run CPU-only with CUDA_VISIBLE_DEVICES=''",
    )
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    has_assert = any(isinstance(node, ast.Assert) for node in ast.walk(tree))
    check(not has_assert, "R4 violation: bare assert statement found in probe source")


def rfloat(val: float, digits: int = 6) -> float:
    if math.isnan(val) or math.isinf(val):
        raise RuntimeError(f"Non-finite numeric value detected: {val}")
    return round(float(val), digits)


def ranks_with_ties(values: list[float]) -> list[float]:
    n = len(values)
    order = sorted(range(n), key=lambda idx: values[idx])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        v = values[order[i]]
        while j + 1 < n and values[order[j + 1]] == v:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_rank
        i = j + 1
    return ranks


def pearson_corr(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    check(n == len(ys) and n >= 2, "pearson_corr requires equal lengths >= 2")
    mx = sum(xs) / n
    my = sum(ys) / n
    num = 0.0
    vx = 0.0
    vy = 0.0
    for x, y in zip(xs, ys):
        dx = x - mx
        dy = y - my
        num += dx * dy
        vx += dx * dx
        vy += dy * dy
    if vx <= 0.0 or vy <= 0.0:
        return 0.0
    return num / math.sqrt(vx * vy)


def spearman_corr(xs: list[float], ys: list[float]) -> float:
    return pearson_corr(ranks_with_ties(xs), ranks_with_ties(ys))


def roc_auc_exact(scores: list[float], labels: list[int]) -> float:
    check(len(scores) == len(labels), "roc_auc length mismatch")
    pos = [s for s, y in zip(scores, labels) if y == 1]
    neg = [s for s, y in zip(scores, labels) if y == 0]
    check(len(pos) > 0 and len(neg) > 0, "roc_auc requires both classes")
    wins = 0.0
    for p in pos:
        for n in neg:
            if p > n:
                wins += 1.0
            elif p == n:
                wins += 0.5
    return wins / (len(pos) * len(neg))


def binom_two_sided_tail_normal(k: int, n: int) -> float:
    """Exact two-sided p-value for Binomial(n, 0.5) when n<=200 else exact erfc."""
    if n <= 0:
        return 1.0
    if n <= 200:
        lo = min(k, n - k)
        total = 0
        for i in range(0, lo + 1):
            total += math.comb(n, i)
        p = 2.0 * total / (1 << n)
        return min(1.0, p)
    z = abs(k - 0.5 * n) / (0.5 * math.sqrt(n))
    return math.erfc(z / math.sqrt(2.0))


# =============================================================================
# REAL CACHED QWEN2.5-1.5B FORWARD PASS (PURE PYTORCH, ZERO WARNINGS)
# =============================================================================

def load_token_sequence() -> tuple[list[int], dict[str, Any]]:
    tok_path = MODEL_SNAP / "tokenizer.json"
    cfg_path = MODEL_SNAP / "config.json"
    st_path = MODEL_SNAP / "model.safetensors"
    check(tok_path.is_file() and cfg_path.is_file() and st_path.is_file(),
          f"Cached Qwen2.5-1.5B files missing under {MODEL_SNAP}")

    cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
    check(
        cfg["num_hidden_layers"] == QWEN_LAYERS
        and cfg["hidden_size"] == QWEN_HIDDEN
        and cfg["intermediate_size"] == QWEN_FFN
        and cfg["num_attention_heads"] == QWEN_Q_HEADS
        and cfg["num_key_value_heads"] == QWEN_KV_HEADS,
        "Qwen2.5-1.5B config mismatch",
    )

    tok = Tokenizer.from_file(str(tok_path))
    segments_raw = [
        ("code_1", TEXT_CODE_1),
        ("prose", TEXT_PROSE),
        ("math", TEXT_MATH),
        ("code_2", TEXT_CODE_2),
    ]
    all_ids: list[int] = []
    seg_info: list[dict[str, Any]] = []
    for name, txt in segments_raw:
        ids = tok.encode(txt).ids
        check(len(ids) >= SEG_LEN, f"Segment {name} only tokenized to {len(ids)} < {SEG_LEN}")
        sliced = ids[:SEG_LEN]
        start = len(all_ids)
        all_ids.extend(sliced)
        seg_info.append({
            "name": name,
            "start": start,
            "end": start + SEG_LEN,
            "raw_len": len(ids),
            "first_tokens": [tok.id_to_token(i) for i in sliced[:6]],
        })

    check(len(all_ids) == T_TOTAL, f"Expected T={T_TOTAL}, got {len(all_ids)}")

    # Pin safetensors header SHA-256 + file size + resolved blob digest
    with st_path.open("rb") as fh:
        header_len = struct.unpack("<Q", fh.read(8))[0]
        header_bytes = fh.read(header_len)
    st_resolved = st_path.resolve()
    meta = {
        "model_snapshot": str(MODEL_SNAP),
        "config_sha256": sha256_file(cfg_path),
        "tokenizer_sha256": sha256_file(tok_path),
        "safetensors_blob_name": st_resolved.name,
        "safetensors_size_bytes": st_resolved.stat().st_size,
        "safetensors_header_sha256": sha256_bytes(header_bytes),
        "token_ids_sha256": sha256_bytes(json.dumps(all_ids).encode("utf-8")),
        "T": T_TOTAL,
        "segments": seg_info,
        "domain_boundaries": [SEG_LEN, 2 * SEG_LEN, 3 * SEG_LEN],
    }
    return all_ids, meta


def run_qwen_trace(token_ids: list[int]) -> dict[str, Any]:
    """Single deterministic CPU forward pass collecting exact real activations.

    Collects:
      - tile_energy_g128: [28, 512, 70] exact L2 contribution per 128-neuron tile
      - tile_weight_norm_g128: [28, 70] static ||W_down[:, tile]||_F
      - tile_energy_g64: dict[layer -> [512, 140]] for GRANULARITY_LAYERS
      - resid_states: [512, 1536] final pre-norm residual + per-layer norm deltas
      - attn_q_masks & attn_kv_masks & attn_causal_stats across ALL 28 layers
      - pulse_streams: real bursty MLP neuron, tile energy, and residual channel streams
      - segment_nll / segment_ppl verifying genuine language modeling coherence
    """
    st_path = MODEL_SNAP / "model.safetensors"
    ids_t = torch.tensor(token_ids, dtype=torch.long)

    tile_energy_g128 = torch.empty((QWEN_LAYERS, T_TOTAL, N_TILES_G128), dtype=torch.float32)
    tile_wnorm_g128 = torch.empty((QWEN_LAYERS, N_TILES_G128), dtype=torch.float32)
    tile_energy_g64: dict[int, torch.Tensor] = {}

    # Attention thresholds for Level 4(i) exact OR-mipmap & online causal check
    attn_thresholds = (0.001, 0.01, 0.05)
    # Per-layer, per-threshold mipmap statistics collected on the fly (avoids keeping 28*12*512*512 in RAM!)
    attn_q_bitrows: dict[float, list[list[int]]] = {th: [] for th in attn_thresholds}
    attn_kv_bitrows: dict[float, list[list[int]]] = {th: [] for th in attn_thresholds}
    # For online causal check: measure missed mass at step t when using:
    #   (1) monotonic historical OR-mipmap of [0..t-1] (catches local-hit saturation!)
    #   (2) SOP-27 T3 fix: non-local sliding-window [t-32..t-1] (dist>8) + sink(0..3) + local(t-7..t)
    online_causal_acc: dict[float, dict[str, float]] = {
        th: {"q_missed_mass_sum": 0.0, "q_kept_frac_sum": 0.0, "q_count": 0.0,
             "kv_missed_mass_sum": 0.0, "kv_kept_frac_sum": 0.0, "kv_count": 0.0,
             "q_block8_missed_sum": 0.0, "q_block8_kept_sum": 0.0,
             "q_t3_nonlocal_missed_sum": 0.0, "q_t3_nonlocal_kept_sum": 0.0,
             "kv_t3_nonlocal_missed_sum": 0.0, "kv_t3_nonlocal_kept_sum": 0.0}
        for th in attn_thresholds
    }

    # Residual trajectory for Level 4(ii) baseline comparison
    layer_resid_norms = torch.empty((QWEN_LAYERS, T_TOTAL), dtype=torch.float32)
    layer_resid_deltas = torch.empty((QWEN_LAYERS, T_TOTAL - 1), dtype=torch.float32)
    layer_resid_cos_jumps = torch.empty((QWEN_LAYERS, T_TOTAL - 1), dtype=torch.float32)

    # Real bursty streams for Level 1 pulse coding (collected from L0, L7, L14, L21, L27)
    pulse_mlp_neurons: list[list[float]] = []
    pulse_tile_energies: list[list[float]] = []
    pulse_resid_channels: list[list[float]] = []

    with torch.no_grad():
        with safe_open(str(st_path), framework="pt", device="cpu") as f:
            emb = f.get_tensor("model.embed_tokens.weight")
            x = emb[ids_t].float()  # [T, 1536]

            pos = torch.arange(T_TOTAL, dtype=torch.float32)
            inv_freq = 1.0 / (
                QWEN_ROPE_THETA ** (torch.arange(0, QWEN_HEAD_DIM, 2, dtype=torch.float32) / QWEN_HEAD_DIM)
            )
            freqs = torch.outer(pos, inv_freq)
            cos = torch.cat([freqs, freqs], dim=-1).cos()[None, :, :]  # [1, T, 128]
            sin = torch.cat([freqs, freqs], dim=-1).sin()[None, :, :]
            causal_mask = torch.triu(torch.full((T_TOTAL, T_TOTAL), float("-inf")), diagonal=1)

            def apply_rope(u: torch.Tensor) -> torch.Tensor:
                u1 = u[..., :64]
                u2 = u[..., 64:]
                return u * cos + torch.cat([-u2, u1], dim=-1) * sin

            def rms_norm(u: torch.Tensor, w: torch.Tensor) -> torch.Tensor:
                return (u * torch.rsqrt(u.pow(2).mean(dim=-1, keepdim=True) + QWEN_RMS_EPS)) * w

            # Query slice for exact 512-key mipmap evaluation: final token t=511 + quarter points t=255, 383
            # And full causal online evaluation across t in [64..511] on stride 8 (56 query steps per head)
            online_steps = list(range(64, T_TOTAL, 8))

            for l in range(QWEN_LAYERS):
                p = f"model.layers.{l}."
                h = rms_norm(x, f.get_tensor(p + "input_layernorm.weight").float())
                q = F.linear(
                    h,
                    f.get_tensor(p + "self_attn.q_proj.weight").float(),
                    f.get_tensor(p + "self_attn.q_proj.bias").float(),
                )
                k = F.linear(
                    h,
                    f.get_tensor(p + "self_attn.k_proj.weight").float(),
                    f.get_tensor(p + "self_attn.k_proj.bias").float(),
                )
                v = F.linear(
                    h,
                    f.get_tensor(p + "self_attn.v_proj.weight").float(),
                    f.get_tensor(p + "self_attn.v_proj.bias").float(),
                )
                q = apply_rope(q.view(T_TOTAL, QWEN_Q_HEADS, QWEN_HEAD_DIM).transpose(0, 1))
                k = apply_rope(k.view(T_TOTAL, QWEN_KV_HEADS, QWEN_HEAD_DIM).transpose(0, 1)).repeat_interleave(
                    QWEN_Q_HEADS // QWEN_KV_HEADS, dim=0
                )
                v = v.view(T_TOTAL, QWEN_KV_HEADS, QWEN_HEAD_DIM).transpose(0, 1).repeat_interleave(
                    QWEN_Q_HEADS // QWEN_KV_HEADS, dim=0
                )
                scores = (q @ k.transpose(-2, -1)) / math.sqrt(float(QWEN_HEAD_DIM)) + causal_mask
                att = F.softmax(scores, dim=-1)  # [12, 512, 512]

                # Capture Level 4(i) exact attention sparsity traces for ALL 28 layers!
                # Final query t=511 sees all 512 keys (exact 8^3 octree!)
                att_last = att[:, T_TOTAL - 1, :]  # [12, 512]
                att_last_kv = att_last.view(QWEN_KV_HEADS, 6, T_TOTAL).amax(dim=1)  # [2, 512]

                # Precompute cumulative max over past queries for online causal mipmap check
                # cum_hist[h, t, k] = max_{u < t} att[h, u, k]
                for th in attn_thresholds:
                    q_bits = (att_last > th).to(torch.uint8).tolist()
                    kv_bits = (att_last_kv > th).to(torch.uint8).tolist()
                    attn_q_bitrows[th].extend(q_bits)
                    attn_kv_bitrows[th].extend(kv_bits)

                    # Strict online causal historical OR-mipmap on representative layers (every 4th layer = 7 layers)
                    if l % 4 == 0:
                        att_hit = (att > th)  # [12, 512, 512]
                        att_kv_hit = att_hit.view(QWEN_KV_HEADS, 6, T_TOTAL, T_TOTAL).any(dim=1)  # [2, 512, 512]
                        att_kv_mass = att.view(QWEN_KV_HEADS, 6, T_TOTAL, T_TOTAL).mean(dim=1)  # [2, 512, 512]
                        # Running OR over past queries t' < t
                        running_q = torch.zeros((QWEN_Q_HEADS, T_TOTAL), dtype=torch.bool)
                        running_kv = torch.zeros((QWEN_KV_HEADS, T_TOTAL), dtype=torch.bool)
                        prev_t = 0
                        acc = online_causal_acc[th]
                        for t_q in online_steps:
                            running_q |= att_hit[:, prev_t:t_q, :].any(dim=1)
                            running_kv |= att_kv_hit[:, prev_t:t_q, :].any(dim=1)
                            prev_t = t_q
                            # Always include current token t_q itself (causal self-key)
                            cur_q_mask = running_q[:, : t_q + 1].clone()
                            cur_q_mask[:, t_q] = True
                            missed_q = (att[:, t_q, : t_q + 1] * (~cur_q_mask).float()).sum(dim=-1)
                            kept_q = cur_q_mask.float().mean(dim=-1)
                            acc["q_missed_mass_sum"] += float(missed_q.sum().item())
                            acc["q_kept_frac_sum"] += float(kept_q.sum().item())
                            acc["q_count"] += float(QWEN_Q_HEADS)

                            # Level-1 (8-token block) OR-mipmap causal mask
                            n_blk = (t_q + 1 + 7) // 8
                            pad_len = n_blk * 8 - (t_q + 1)
                            padded = F.pad(cur_q_mask, (0, pad_len), value=False)
                            blk_mask = padded.view(QWEN_Q_HEADS, n_blk, 8).any(dim=-1)
                            exp_mask = blk_mask.repeat_interleave(8, dim=-1)[:, : t_q + 1]
                            missed_b8 = (att[:, t_q, : t_q + 1] * (~exp_mask).float()).sum(dim=-1)
                            kept_b8 = exp_mask.float().mean(dim=-1)
                            acc["q_block8_missed_sum"] += float(missed_b8.sum().item())
                            acc["q_block8_kept_sum"] += float(kept_b8.sum().item())

                            cur_kv_mask = running_kv[:, : t_q + 1].clone()
                            cur_kv_mask[:, t_q] = True
                            missed_kv = (att_kv_mass[:, t_q, : t_q + 1] * (~cur_kv_mask).float()).sum(dim=-1)
                            kept_kv = cur_kv_mask.float().mean(dim=-1)
                            acc["kv_missed_mass_sum"] += float(missed_kv.sum().item())
                            acc["kv_kept_frac_sum"] += float(kept_kv.sum().item())
                            acc["kv_count"] += float(QWEN_KV_HEADS)

                            # SOP-27 T3 Inversion: sliding 32-step window of NON-LOCAL hits (dist > 8)
                            # quantized to 8-token L1 blocks + always keep sink [0..7] + local [t_q-7..t_q]
                            w_lo = max(0, t_q - 32)
                            # Build non-local hit mask over queries u in [w_lo, t_q) for keys k < u - 8
                            nl_q = torch.zeros((QWEN_Q_HEADS, t_q + 1), dtype=torch.bool)
                            nl_kv = torch.zeros((QWEN_KV_HEADS, t_q + 1), dtype=torch.bool)
                            for u_q in range(w_lo, t_q):
                                k_lim = max(0, u_q - 8)
                                if k_lim > 0:
                                    nl_q[:, :k_lim] |= att_hit[:, u_q, :k_lim]
                                    nl_kv[:, :k_lim] |= att_kv_hit[:, u_q, :k_lim]
                            # Always retain first 8 sink keys and most recent 8 local keys
                            nl_q[:, : min(8, t_q + 1)] = True
                            nl_q[:, max(0, t_q - 7) : t_q + 1] = True
                            nl_kv[:, : min(8, t_q + 1)] = True
                            nl_kv[:, max(0, t_q - 7) : t_q + 1] = True
                            # Lift to 8-token L1 OR-mipmap blocks (exact block-level skipping!)
                            pad_q = F.pad(nl_q, (0, pad_len), value=False)
                            blk_nl_q = pad_q.view(QWEN_Q_HEADS, n_blk, 8).any(dim=-1).repeat_interleave(8, dim=-1)[:, : t_q + 1]
                            pad_kv = F.pad(nl_kv, (0, pad_len), value=False)
                            blk_nl_kv = pad_kv.view(QWEN_KV_HEADS, n_blk, 8).any(dim=-1).repeat_interleave(8, dim=-1)[:, : t_q + 1]
                            acc["q_t3_nonlocal_missed_sum"] += float(
                                (att[:, t_q, : t_q + 1] * (~blk_nl_q).float()).sum().item()
                            )
                            acc["q_t3_nonlocal_kept_sum"] += float(blk_nl_q.float().mean(dim=-1).sum().item())
                            acc["kv_t3_nonlocal_missed_sum"] += float(
                                (att_kv_mass[:, t_q, : t_q + 1] * (~blk_nl_kv).float()).sum().item()
                            )
                            acc["kv_t3_nonlocal_kept_sum"] += float(blk_nl_kv.float().mean(dim=-1).sum().item())

                out = (att @ v).transpose(0, 1).contiguous().view(T_TOTAL, QWEN_HIDDEN)
                x = x + F.linear(out, f.get_tensor(p + "self_attn.o_proj.weight").float())

                h2 = rms_norm(x, f.get_tensor(p + "post_attention_layernorm.weight").float())
                gate = F.silu(F.linear(h2, f.get_tensor(p + "mlp.gate_proj.weight").float()))
                up = F.linear(h2, f.get_tensor(p + "mlp.up_proj.weight").float())
                mlp_act = gate * up  # [T, 8960]
                w_down = f.get_tensor(p + "mlp.down_proj.weight").float()  # [1536, 8960]
                col_norm2 = w_down.pow(2).sum(dim=0)  # [8960]

                # Exact tile contribution energy: sqrt(sum_{j in tile} (h_j * ||W_down[:, j]||_2)^2)
                elem_e2 = mlp_act.pow(2) * col_norm2[None, :]  # [T, 8960]
                tile_energy_g128[l] = elem_e2.view(T_TOTAL, N_TILES_G128, TILE_G128).sum(dim=-1).sqrt()
                tile_wnorm_g128[l] = col_norm2.view(N_TILES_G128, TILE_G128).sum(dim=-1).sqrt()
                if l in GRANULARITY_LAYERS:
                    tile_energy_g64[l] = elem_e2.view(T_TOTAL, N_TILES_G64, TILE_G64).sum(dim=-1).sqrt()

                x = x + F.linear(mlp_act, w_down)

                # Residual stream transition metrics for Level 4(ii)
                norms = x.norm(dim=-1)
                layer_resid_norms[l] = norms
                layer_resid_deltas[l] = (x[1:] - x[:-1]).norm(dim=-1)
                x_unit = x / (norms[:, None] + 1e-12)
                layer_resid_cos_jumps[l] = 1.0 - (x_unit[1:] * x_unit[:-1]).sum(dim=-1)

                # Extract real bursty streams from 5 depth-spaced layers for Level 1
                if l in GRANULARITY_LAYERS:
                    # Exclude token 0 sink when selecting top-variance bursty channels
                    abs_mlp = mlp_act[1:].abs()  # [511, 8960]
                    # Pick 12 real channels spanning high/med/low burstiness (by kurtosis/sparsity)
                    means = abs_mlp.mean(dim=0)
                    maxs = abs_mlp.amax(dim=0)
                    peak_to_mean = maxs / (means + 1e-8)
                    # Select 12 deterministic stride-spaced indices from top-200 active neurons
                    top_act = torch.topk(means, k=200).indices
                    order_burst = top_act[torch.argsort(peak_to_mean[top_act], descending=True)]
                    pick_idx = [int(order_burst[i * 15].item()) for i in range(12)]
                    for j in pick_idx:
                        pulse_mlp_neurons.append(mlp_act[1:, j].abs().tolist())
                    # 12 real tile energy streams (t=1..511)
                    for c_i in range(0, N_TILES_G128, 6):
                        if len(pulse_tile_energies) < 60:
                            pulse_tile_energies.append(tile_energy_g128[l, 1:, c_i].tolist())
                    # 12 real residual channel absolute streams (t=1..511)
                    for d_i in range(0, QWEN_HIDDEN, 128):
                        pulse_resid_channels.append(x[1:, d_i].abs().tolist())

            x_final = rms_norm(x, f.get_tensor("model.norm.weight").float())
            logits = F.linear(x_final, emb.float())  # [T, V]
            token_nlls = F.cross_entropy(logits[:-1], ids_t[1:], reduction="none")

    seg_ppls: dict[str, dict[str, float]] = {}
    seg_names = ("code_1", "prose", "math", "code_2")
    for idx, name in enumerate(seg_names):
        s = idx * SEG_LEN
        e = min((idx + 1) * SEG_LEN, T_TOTAL - 1)
        mean_nll = float(token_nlls[s:e].mean().item())
        seg_ppls[name] = {"nll": rfloat(mean_nll, 4), "ppl": rfloat(math.exp(mean_nll), 3)}
    overall_nll = float(token_nlls.mean().item())

    return {
        "tile_energy_g128": tile_energy_g128,
        "tile_wnorm_g128": tile_wnorm_g128,
        "tile_energy_g64": tile_energy_g64,
        "attn_q_bitrows": attn_q_bitrows,
        "attn_kv_bitrows": attn_kv_bitrows,
        "online_causal_acc": online_causal_acc,
        "layer_resid_norms": layer_resid_norms,
        "layer_resid_deltas": layer_resid_deltas,
        "layer_resid_cos_jumps": layer_resid_cos_jumps,
        "pulse_mlp_neurons": pulse_mlp_neurons,
        "pulse_tile_energies": pulse_tile_energies,
        "pulse_resid_channels": pulse_resid_channels,
        "model_coherence": {
            "overall_nll": rfloat(overall_nll, 4),
            "overall_ppl": rfloat(math.exp(overall_nll), 3),
            "by_segment": seg_ppls,
        },
    }


# =============================================================================
# LEVEL 3 (KG-335E-WEIGHT): WBR-8 CODING, BITWISE GRAPH/HANDOVER, PREFETCHER
# =============================================================================

def binarize_global_threshold(energies: torch.Tensor, target_density: float) -> torch.Tensor:
    """Binarize [L, T, C] per layer using exact quantile threshold on t=1..T-1."""
    L, T, C = energies.shape
    out = torch.zeros((L, T, C), dtype=torch.uint8)
    for l in range(L):
        flat = energies[l, 1:, :].reshape(-1)
        k_fire = max(1, int(round(target_density * flat.numel())))
        # Exact k-th largest threshold (exclude token 0 from calibration, apply to all t)
        kth = torch.kthvalue(flat, flat.numel() - k_fire + 1).values
        out[l] = (energies[l] >= kth).to(torch.uint8)
    return out


def binarize_per_token_topk(energies: torch.Tensor, k_per_layer: int) -> torch.Tensor:
    """Binarize [L, T, C] keeping exact top-k tiles per token per layer."""
    L, T, C = energies.shape
    out = torch.zeros((L, T, C), dtype=torch.uint8)
    idx = torch.topk(energies, k=k_per_layer, dim=-1).indices  # [L, T, k]
    out.scatter_(2, idx, 1)
    return out


def wbr8_exact_accounting(bin_grid: list[list[int]]) -> dict[str, Any]:
    """Exact Fraction two-level WBR-8 bit accounting on [T, C] binary raster.

    Rows are R = T // 8 windows of 8 ticks each. Each cell (r, c) is an 8-bit byte.
    Rate/cell = 1/C + a + 8*(1 - q); strict saving iff q > (a + 1/C)/8 (Astra KG-335D).
    """
    T = len(bin_grid)
    C = len(bin_grid[0])
    check(T % 8 == 0 and C >= 1, "WBR-8 requires T divisible by 8 and C >= 1")
    R = T // 8
    raw_bits = T * C
    active_rows = 0
    nonzero_bytes = 0
    total_ones = 0
    row_ones: list[int] = []
    for r in range(R):
        r_active = False
        r_count = 0
        for c in range(C):
            byte_val = 0
            for b in range(8):
                bit = bin_grid[r * 8 + b][c]
                if bit:
                    byte_val |= 1 << b
                    r_count += 1
            if byte_val != 0:
                nonzero_bytes += 1
                r_active = True
        if r_active:
            active_rows += 1
        row_ones.append(r_count)
        total_ones += r_count

    enc_bits = R + active_rows * C + 8 * nonzero_bytes
    total_cells = R * C
    empty_cells = total_cells - nonzero_bytes
    a_frac = Fraction(active_rows, R)
    q_frac = Fraction(empty_cells, total_cells)
    q_thresh_astra = (a_frac + Fraction(1, C)) / 8
    q_thresh_naive = Fraction(C + 1, 8 * C)
    saving_frac = Fraction(raw_bits - enc_bits, raw_bits)

    # Exact verification of Astra's equivalence theorem
    check(
        (enc_bits < raw_bits) == (q_frac > q_thresh_astra),
        "Astra crossover theorem mismatch!",
    )

    return {
        "T": T,
        "C": C,
        "R": R,
        "total_ones": total_ones,
        "density": rfloat(total_ones / raw_bits),
        "raw_bits": raw_bits,
        "enc_bits": enc_bits,
        "active_rows": active_rows,
        "nonzero_bytes": nonzero_bytes,
        "empty_cells": empty_cells,
        "a_active_row_frac": rfloat(float(a_frac)),
        "q_empty_cell_frac": rfloat(float(q_frac)),
        "q_thresh_astra_exact": str(q_thresh_astra),
        "q_thresh_astra": rfloat(float(q_thresh_astra)),
        "q_thresh_naive_all_active": rfloat(float(q_thresh_naive)),
        "beats_dense": enc_bits < raw_bits,
        "saving_vs_dense_pct": rfloat(100.0 * float(saving_frac), 4),
        "bits_per_event": rfloat(enc_bits / max(1, total_ones), 4),
        "row_ones": row_ones,
    }


def wbr8_null_suite(bin_grid: list[list[int]], n_seeds: int = 100, base_seed: int = 33500) -> dict[str, Any]:
    """Evaluate WBR-8 against 3 progressively tighter nulls (100 seeds each):
      1. Null-U (Uniform global shuffle): preserves total ones only.
      2. Null-R (Astra row-preserving shuffle): preserves exact 1-count in EVERY 8-tick row.
      3. Null-Tok (Token-order shuffle): permutes the T token vectors intact, preserving BOTH
         static per-tile frequency skew AND spatial co-activation, destroying ONLY temporal
         clustering! Decomposes saving into Spatial Skew vs True Temporal Clustering.
    """
    T = len(bin_grid)
    C = len(bin_grid[0])
    R = T // 8
    real = wbr8_exact_accounting(bin_grid)
    real_bits = real["enc_bits"]
    row_ones = real["row_ones"]
    total_ones = real["total_ones"]
    total_slots = T * C
    row_slots = 8 * C

    # Pre-extract each token's active column list for fast Null-Tok
    tok_active: list[list[int]] = [
        [c for c in range(C) if bin_grid[t][c]] for t in range(T)
    ]

    null_u_bits: list[int] = []
    null_r_bits: list[int] = []
    null_tok_bits: list[int] = []

    for s in range(n_seeds):
        rng = random.Random(base_seed + s)

        # 1. Null-U: sample total_ones distinct slots out of T*C
        # Fast exact sampling of cell occupancy via drawing without replacement
        # Since total_slots can be 512*70 = 35840 and total_ones ~3584, sample is super fast!
        chosen_u = rng.sample(range(total_slots), total_ones)
        cells_u: set[int] = set()
        rows_u: set[int] = set()
        for slot in chosen_u:
            t_idx = slot // C
            c_idx = slot - t_idx * C
            r_idx = t_idx >> 3
            rows_u.add(r_idx)
            cells_u.add(r_idx * C + c_idx)
        null_u_bits.append(R + len(rows_u) * C + 8 * len(cells_u))

        # 2. Null-R (Astra tightened row-preserving null): exact row_ones[r] in each 8-tick row
        nz_r = 0
        act_r = 0
        for r_idx, k_r in enumerate(row_ones):
            if k_r == 0:
                continue
            act_r += 1
            chosen_row = rng.sample(range(row_slots), k_r)
            # Each slot s in [0, 8C) maps to column s % C
            cols_hit = {slot % C for slot in chosen_row}
            nz_r += len(cols_hit)
        null_r_bits.append(R + act_r * C + 8 * nz_r)

        # 3. Null-Tok (token-order shuffle: preserves exact spatial vectors + tile marginals)
        perm = list(range(T))
        rng.shuffle(perm)
        nz_tok = 0
        act_tok = 0
        for r_idx in range(R):
            cols_hit: set[int] = set()
            base_t = r_idx * 8
            for off in range(8):
                cols_hit.update(tok_active[perm[base_t + off]])
            if cols_hit:
                act_tok += 1
                nz_tok += len(cols_hit)
        null_tok_bits.append(R + act_tok * C + 8 * nz_tok)

    def summarize(vals: list[int]) -> dict[str, Any]:
        mean_v = sum(vals) / len(vals)
        wins = sum(1 for v in vals if real_bits < v)
        rel_saving = 100.0 * (mean_v - real_bits) / mean_v if mean_v > 0 else 0.0
        return {
            "mean_bits": rfloat(mean_v, 2),
            "min_bits": min(vals),
            "max_bits": max(vals),
            "real_wins": wins,
            "n_seeds": len(vals),
            "rel_saving_pct": rfloat(rel_saving, 4),
        }

    su = summarize(null_u_bits)
    sr = summarize(null_r_bits)
    st = summarize(null_tok_bits)

    # Exact additive decomposition of bits saved vs Astra Null-R:
    # (Null-R - Real) = (Null-R - Null-Tok) [Spatial tile skew] + (Null-Tok - Real) [True temporal clustering]
    total_vs_r = sr["mean_bits"] - real_bits
    spatial_part = sr["mean_bits"] - st["mean_bits"]
    temporal_part = st["mean_bits"] - real_bits

    return {
        "real": {k: v for k, v in real.items() if k != "row_ones"},
        "null_uniform": su,
        "null_astra_row_preserving": sr,
        "null_token_order_temporal": st,
        "decomposition_vs_astra_null_r": {
            "total_bits_saved": rfloat(total_vs_r, 2),
            "spatial_skew_bits": rfloat(spatial_part, 2),
            "true_temporal_clustering_bits": rfloat(temporal_part, 2),
            "spatial_share_pct": rfloat(100.0 * spatial_part / total_vs_r, 2) if abs(total_vs_r) > 1e-9 else 0.0,
            "temporal_share_pct": rfloat(100.0 * temporal_part / total_vs_r, 2) if abs(total_vs_r) > 1e-9 else 0.0,
        },
    }


def evaluate_level3_weight_raster(trace: dict[str, Any]) -> dict[str, Any]:
    energies = trace["tile_energy_g128"]  # [28, 512, 70]
    wnorms = trace["tile_wnorm_g128"]  # [28, 70]
    energies_g64 = trace["tile_energy_g64"]

    # Primary binary rasters: global threshold (5%, 10%, 20%) and fixed per-token top-k (4, 7, 14 of 70)
    bin_thr_05 = binarize_global_threshold(energies, 0.05)
    bin_thr_10 = binarize_global_threshold(energies, 0.10)
    bin_thr_20 = binarize_global_threshold(energies, 0.20)
    bin_topk_04 = binarize_per_token_topk(energies, 4)   # 5.71%
    bin_topk_07 = binarize_per_token_topk(energies, 7)   # 10.0%
    bin_topk_14 = binarize_per_token_topk(energies, 14)  # 20.0%

    # --- Part 3(a): WBR-8 Coding + Tightened Null Decomposition ---
    # Aggregate all 28 layers into full-model [512, 1960] binary raster for exact accounting,
    # and run 100-seed null suites on representative layers + full stacked 28-layer model (50 seeds for 1960-wide)
    def flatten_all_layers(b: torch.Tensor) -> list[list[int]]:
        # [28, 512, 70] -> [512, 1960]
        return b.permute(1, 0, 2).reshape(T_TOTAL, QWEN_LAYERS * N_TILES_G128).tolist()

    coding_regimes: dict[str, Any] = {}
    regime_specs = [
        ("thr_p05_all28L_g128", flatten_all_layers(bin_thr_05), 30, 33510),
        ("thr_p10_all28L_g128", flatten_all_layers(bin_thr_10), 30, 33520),
        ("thr_p20_all28L_g128", flatten_all_layers(bin_thr_20), 30, 33530),
        ("topk_k04_all28L_g128", flatten_all_layers(bin_topk_04), 30, 33540),
        ("topk_k07_all28L_g128", flatten_all_layers(bin_topk_07), 30, 33550),
        ("topk_k14_all28L_g128", flatten_all_layers(bin_topk_14), 30, 33560),
    ]
    for name, grid, ns, seed in regime_specs:
        coding_regimes[name] = wbr8_null_suite(grid, n_seeds=ns, base_seed=seed)

    # Full 100-seed null suite on layer-level (L14 mid-layer, g=128 vs g=64 tile granularity ablation)
    l14_g128_thr10 = bin_thr_10[14].tolist()
    l14_g64_thr10 = binarize_global_threshold(energies_g64[14].unsqueeze(0), 0.10)[0].tolist()
    granularity_check = {
        "L14_g128_thr10_100seeds": wbr8_null_suite(l14_g128_thr10, n_seeds=100, base_seed=33600),
        "L14_g64_thr10_100seeds": wbr8_null_suite(l14_g64_thr10, n_seeds=100, base_seed=33700),
    }

    # Token-0 sink diagnostic (LPI-333b T1 lesson!)
    t0_active_frac = float(bin_thr_10[:, 0, :].float().mean().item())
    t1_511_active_frac = float(bin_thr_10[:, 1:, :].float().mean().item())
    token0_diagnostic = {
        "thr10_t0_active_frac": rfloat(t0_active_frac),
        "thr10_t1_511_active_frac": rfloat(t1_511_active_frac),
        "t0_sink_inflation_ratio": rfloat(t0_active_frac / max(1e-9, t1_511_active_frac), 3),
    }

    # --- Part 3(b): Bitwise Co-Activation POPCNT(W_a & W_b) & Causal Handover W_a & (W_b >> 1) ---
    # Pack t=1..511 (511 bits, excluding token-0 sink!) into Python ints for exact C POPCNT
    T_ACT = T_TOTAL - 1  # 511
    mask_fwd = (1 << (T_ACT - 1)) - 1  # bits 0..509

    def pack_tile_bits(mat_tc: torch.Tensor) -> list[int]:
        # mat_tc: [T_ACT, C] uint8 -> list of C ints where bit t = mat_tc[t, c]
        arr = mat_tc.tolist()
        C = len(arr[0])
        out = [0] * C
        for t, row in enumerate(arr):
            bit = 1 << t
            for c, v in enumerate(row):
                if v:
                    out[c] |= bit
        return out

    coact_by_layer: dict[str, Any] = {}
    handover_by_layer: dict[str, Any] = {}

    for l in SAMPLED_LAYERS:
        # Use p=10% thresholded binary raster on t=1..511
        b_mat = bin_thr_10[l, 1:, :]  # [511, 70]
        e_mat = energies[l, 1:, :]    # [511, 70]
        W = pack_tile_bits(b_mat)
        counts = [w.bit_count() for w in W]

        # Exact FP32 Pearson correlation matrix across 70 tiles
        e_centered = e_mat - e_mat.mean(dim=0, keepdim=True)
        e_norm = e_centered.norm(dim=0, keepdim=True).clamp_min(1e-12)
        fp32_corr = (e_centered.T @ e_centered) / (e_norm.T @ e_norm)

        fp32_vals: list[float] = []
        popcnt_raw: list[float] = []
        popcnt_dice: list[float] = []
        for a in range(N_TILES_G128):
            for b in range(a + 1, N_TILES_G128):
                inter = (W[a] & W[b]).bit_count()
                denom = counts[a] + counts[b]
                fp32_vals.append(float(fp32_corr[a, b].item()))
                popcnt_raw.append(float(inter))
                popcnt_dice.append(2.0 * inter / denom if denom > 0 else 0.0)

        rho_raw = spearman_corr(popcnt_raw, fp32_vals)
        rho_dice = spearman_corr(popcnt_dice, fp32_vals)
        n_pairs = len(fp32_vals)
        top_fp32_50 = set(sorted(range(n_pairs), key=lambda i: fp32_vals[i], reverse=True)[:50])
        top_fp32_100 = set(sorted(range(n_pairs), key=lambda i: fp32_vals[i], reverse=True)[:100])
        top_dice_50 = set(sorted(range(n_pairs), key=lambda i: popcnt_dice[i], reverse=True)[:50])
        top_dice_100 = set(sorted(range(n_pairs), key=lambda i: popcnt_dice[i], reverse=True)[:100])
        top_raw_50 = set(sorted(range(n_pairs), key=lambda i: popcnt_raw[i], reverse=True)[:50])

        coact_by_layer[f"L{l:02d}"] = {
            "n_pairs": n_pairs,
            "spearman_popcnt_raw_vs_fp32": rfloat(rho_raw, 4),
            "spearman_popcnt_dice_vs_fp32": rfloat(rho_dice, 4),
            "top50_recall_dice": rfloat(len(top_fp32_50 & top_dice_50) / 50.0, 4),
            "top100_recall_dice": rfloat(len(top_fp32_100 & top_dice_100) / 100.0, 4),
            "top50_recall_raw": rfloat(len(top_fp32_50 & top_raw_50) / 50.0, 4),
        }

        # Causal Handover t -> t+1: H_fwd(a, b) = POPCNT((W_a & mask_fwd) & (W_b >> 1))
        # Time-reversed null: H_rev(a, b) = POPCNT((W_a >> 1) & (W_b & mask_fwd)) = H_fwd(b, a)
        # Note: for off-diagonal pairs a < b, H_fwd(a,b) vs H_rev(a,b) tests DIRECTIONAL asymmetry!
        # Also test total off-diagonal temporal coupling sum_{a!=b} H_fwd(a,b) vs 100-seed Null-Tok!
        def handover_stats(bits_list: list[int]) -> tuple[int, int, float, int, float]:
            diag_sum = 0
            off_sum = 0
            asym_l1 = 0
            sig_asym_pairs = 0
            max_z = 0.0
            for a in range(N_TILES_G128):
                wa_t = bits_list[a] & mask_fwd
                diag_sum += (wa_t & (bits_list[a] >> 1)).bit_count()
                for b in range(a + 1, N_TILES_G128):
                    hf = (wa_t & (bits_list[b] >> 1)).bit_count()
                    hr = ((bits_list[b] & mask_fwd) & (bits_list[a] >> 1)).bit_count()
                    off_sum += hf + hr
                    diff = abs(hf - hr)
                    asym_l1 += diff
                    tot = hf + hr
                    if tot >= 6:
                        z = diff / math.sqrt(float(tot))
                        if z > max_z:
                            max_z = z
                        if binom_two_sided_tail_normal(hf, tot) < 0.01:
                            sig_asym_pairs += 1
            mean_asym_ratio = asym_l1 / max(1, off_sum)
            return diag_sum, off_sum, mean_asym_ratio, sig_asym_pairs, max_z

        r_diag, r_off, r_asym_ratio, r_sig_pairs, r_max_z = handover_stats(W)

        # 100-seed token-order shuffle null (preserves all spatial correlations, destroys t -> t+1)
        rng_h = random.Random(33800 + l)
        b_rows = b_mat.tolist()
        null_diags: list[int] = []
        null_offs: list[int] = []
        null_sigs: list[int] = []
        null_maxzs: list[float] = []
        for _ in range(100):
            perm = list(range(T_ACT))
            rng_h.shuffle(perm)
            # Pack permuted bit-vectors fast
            W_p = [0] * N_TILES_G128
            for t_new, t_old in enumerate(perm):
                row = b_rows[t_old]
                bit = 1 << t_new
                for c, v in enumerate(row):
                    if v:
                        W_p[c] |= bit
            nd, no, _, nsig, nmz = handover_stats(W_p)
            null_diags.append(nd)
            null_offs.append(no)
            null_sigs.append(nsig)
            null_maxzs.append(nmz)

        handover_by_layer[f"L{l:02d}"] = {
            "real_self_persistence_popcnt": r_diag,
            "null_tok_self_persistence_mean": rfloat(sum(null_diags) / 100.0, 2),
            "self_persistence_lift_vs_null": rfloat(r_diag / max(1e-9, sum(null_diags) / 100.0), 4),
            "self_persistence_wins_of_100": sum(1 for x in null_diags if r_diag > x),
            "real_offdiag_handover_popcnt": r_off,
            "null_tok_offdiag_mean": rfloat(sum(null_offs) / 100.0, 2),
            "offdiag_lift_vs_null": rfloat(r_off / max(1e-9, sum(null_offs) / 100.0), 4),
            "offdiag_wins_of_100": sum(1 for x in null_offs if r_off > x),
            "real_directional_asym_l1_ratio": rfloat(r_asym_ratio, 4),
            "real_sig_asym_pairs_p01": r_sig_pairs,
            "null_tok_sig_asym_pairs_mean": rfloat(sum(null_sigs) / 100.0, 2),
            "sig_asym_beats_null_of_100": sum(1 for x in null_sigs if r_sig_pairs > x),
            "real_max_asym_z": rfloat(r_max_z, 3),
            "null_tok_max_asym_z_p95": rfloat(sorted(null_maxzs)[94], 3),
            "null_tok_max_asym_z_mean": rfloat(sum(null_maxzs) / 100.0, 3),
        }

    # Also test cross-layer (L14@t -> L15@t+1) AND intra-token depth (L14@t -> L15@t) handover!
    W_l14 = pack_tile_bits(bin_thr_10[14, 1:, :])
    W_l15 = pack_tile_bits(bin_thr_10[15, 1:, :])
    depth_same_tok = sum((W_l14[a] & W_l15[b]).bit_count() for a in range(N_TILES_G128) for b in range(N_TILES_G128))
    cross_fwd = 0
    cross_rev = 0
    cross_sig = 0
    for a in range(N_TILES_G128):
        wa_t = W_l14[a] & mask_fwd
        wa_sh = W_l14[a] >> 1
        for b in range(N_TILES_G128):
            hf = (wa_t & (W_l15[b] >> 1)).bit_count()
            hr = ((W_l15[b] & mask_fwd) & wa_sh).bit_count()
            cross_fwd += hf
            cross_rev += hr
            tot = hf + hr
            if tot >= 6 and binom_two_sided_tail_normal(hf, tot) < 0.01:
                cross_sig += 1
    cross_layer_handover = {
        "pair": "L14->L15",
        "intra_token_same_t_popcnt": depth_same_tok,
        "cross_time_fwd_popcnt": cross_fwd,
        "cross_time_rev_popcnt": cross_rev,
        "cross_time_sig_asym_pairs_p01": cross_sig,
        "total_directed_pairs": N_TILES_G128 * N_TILES_G128,
        "sig_pair_rate_pct": rfloat(100.0 * cross_sig / (N_TILES_G128 * N_TILES_G128), 3),
    }

    # --- Part 3(c): Strictly Causal Zero-Float Binary-Raster Weight Prefetcher (ALL 28 Layers) ---
    # Target at step t+1: top-B active tiles (test B=7 [10%] and B=14 [20%] of 70 tiles/layer).
    # Evaluate strictly causally on t_eval = 128..510 (383 steps, across Prose [128..255],
    # Math [256..383], and Code-2 [384..510]; warmup is Code-1 [1..127]!).
    # ZERO floats used in WBR-8 prefetcher: pure integer bitmasks + online integer handover counts!
    prefetch_results: dict[str, Any] = {}
    # Exact MLP layer bytes for Qwen2.5-1.5B (3 matrices: gate, up, down; 1536 x 8960 each)
    # 70 tiles of 128 neurons each; 1 tile = 3 * 1536 * 128 = 589,824 params
    tile_params = 3 * QWEN_HIDDEN * TILE_G128
    tile_bytes_bf16 = tile_params * 2            # 1,179,648 B = 1.18 MB
    tile_bytes_w4 = (tile_params // 2) + (3 * (QWEN_HIDDEN // 128) * TILE_G128 * 2)  # W4 + fp16 g128 scales
    dense_layer_bytes_w4 = tile_bytes_w4 * N_TILES_G128
    # Binary metadata per layer per token: 70 bytes (1 byte WBR-8 recency per tile) + 70*70*2 B table (amortized)
    meta_bytes_per_layer_step = N_TILES_G128  # 70 bytes

    for budget_b in (7, 14):
        target_mask = binarize_per_token_topk(energies, budget_b)  # [28, 512, 70]
        # Static magnitude top-B indices per layer
        static_mag_top = torch.topk(wnorms, k=budget_b, dim=-1).indices.tolist()  # [28, B]

        predictors = (
            "static_magnitude",
            "causal_running_freq",
            "naive_1step_persistence",
            "wbr8_recency_only",
            "wbr8_handover_only",
            "wbr8_full_zero_float",
            "oracle_top_b_ceiling",
        )
        # Track overall & per-domain (prose, math, code_2) hit counts and energy captured
        stats: dict[str, dict[str, dict[str, float]]] = {
            p: {
                dom: {"hits": 0.0, "total_targets": 0.0, "energy_cap": 0.0, "energy_tot": 0.0}
                for dom in ("all_eval", "prose", "math", "code_2")
            }
            for p in predictors
        }

        # Run strictly causal online simulation across ALL 28 layers
        for l in range(QWEN_LAYERS):
            mask_l = target_mask[l].tolist()   # [512][70]
            e2_l = (energies[l].pow(2)).tolist()  # [512][70] exact squared energy
            mag_set = static_mag_top[l]

            # Online causal state (100% integer, ZERO floats!)
            freq = [0] * N_TILES_G128
            rec_byte = [0] * N_TILES_G128  # 8-bit WBR-8 shift register per tile!
            # Online causal integer handover table H[a][b] = count of (a@u -> b@u+1)
            H = [[0] * N_TILES_G128 for _ in range(N_TILES_G128)]
            prev_active: list[int] = []

            # Warmup on t = 1..127 (skip t=0 sink so handover table isn't polluted by BOS sink)
            for t in range(1, T_TOTAL - 1):
                cur_row = mask_l[t]
                cur_active = [c for c in range(N_TILES_G128) if cur_row[c]]

                # Update causal state using ONLY token t (and t-1 -> t handover)
                for c in range(N_TILES_G128):
                    rec_byte[c] = ((rec_byte[c] << 1) & 0xFF) | cur_row[c]
                for c in cur_active:
                    freq[c] += 1
                if prev_active:
                    for a in prev_active:
                        ha = H[a]
                        for b in cur_active:
                            ha[b] += 1
                prev_active = cur_active

                # Evaluate prediction for t+1 strictly on t+1 >= 128 (i.e. t >= 127)
                t_next = t + 1
                if t_next < SEG_LEN:
                    continue

                if t_next < 2 * SEG_LEN:
                    dom = "prose"
                elif t_next < 3 * SEG_LEN:
                    dom = "math"
                else:
                    dom = "code_2"

                nxt_row = mask_l[t_next]
                nxt_e2 = e2_l[t_next]
                tot_e2 = sum(nxt_e2)

                # Compute integer scores for each predictor (pure integer math, zero floats!)
                # 1. static_magnitude -> mag_set
                # 2. causal_running_freq
                pred_freq = sorted(range(N_TILES_G128), key=lambda c: (freq[c], -c), reverse=True)[:budget_b]
                # 3. naive_1step_persistence: active tiles at t (exact budget_b since top-B!)
                pred_pers = cur_active[:budget_b]

                # 4. wbr8_recency_only: integer weighted popcount of 8-bit temporal register
                #    recent 4 bits weighted x2 + older 4 bits x1 + current bit x2 (exact integer shifts!)
                rec_scores = [
                    ((rec_byte[c] & 0x0F).bit_count() << 1)
                    + ((rec_byte[c] >> 4).bit_count())
                    + ((rec_byte[c] & 1) << 1)
                    for c in range(N_TILES_G128)
                ]
                pred_rec = sorted(
                    range(N_TILES_G128), key=lambda c: (rec_scores[c], freq[c], -c), reverse=True
                )[:budget_b]

                # 5. wbr8_handover_only: pure sum_{a in cur_active} H[a][b] (zero self-recency)
                ho_scores = [0] * N_TILES_G128
                for a in cur_active:
                    ha = H[a]
                    for b in range(N_TILES_G128):
                        ho_scores[b] += ha[b]
                pred_ho = sorted(
                    range(N_TILES_G128), key=lambda c: (ho_scores[c], freq[c], -c), reverse=True
                )[:budget_b]

                # 6. wbr8_full_zero_float: integer combination of 1-byte recency + handover votes
                #    Scale recency to match handover vote scale dynamically via integer shift (no floats!):
                ho_scale = max(1, (t >> 4))  # integer approx of average handover count magnitude
                full_scores = [
                    ho_scores[c] + rec_scores[c] * ho_scale
                    for c in range(N_TILES_G128)
                ]
                pred_full = sorted(
                    range(N_TILES_G128), key=lambda c: (full_scores[c], freq[c], -c), reverse=True
                )[:budget_b]

                pred_oracle = [c for c in range(N_TILES_G128) if nxt_row[c]]
                preds_map = {
                    "static_magnitude": mag_set,
                    "causal_running_freq": pred_freq,
                    "naive_1step_persistence": pred_pers,
                    "wbr8_recency_only": pred_rec,
                    "wbr8_handover_only": pred_ho,
                    "wbr8_full_zero_float": pred_full,
                    "oracle_top_b_ceiling": pred_oracle,
                }
                for pname, pset in preds_map.items():
                    hits = sum(nxt_row[c] for c in pset)
                    ecap = sum(nxt_e2[c] for c in pset)
                    for bucket in ("all_eval", dom):
                        st = stats[pname][bucket]
                        st["hits"] += float(hits)
                        st["total_targets"] += float(budget_b)
                        st["energy_cap"] += ecap
                        st["energy_tot"] += tot_e2

        # Summarize metrics + exact HBM accounting
        summary_b: dict[str, Any] = {
            "budget_tiles": budget_b,
            "budget_fraction": rfloat(budget_b / N_TILES_G128, 4),
            "dense_layer_bytes_w4": dense_layer_bytes_w4,
            "tile_bytes_w4": tile_bytes_w4,
            "tile_bytes_bf16": tile_bytes_bf16,
            "predictors": {},
        }
        for pname in predictors:
            p_out: dict[str, Any] = {}
            for dom in ("all_eval", "prose", "math", "code_2"):
                st = stats[pname][dom]
                recall = st["hits"] / st["total_targets"]
                waste = 1.0 - recall  # since |predicted| == |target| == budget_b
                ecap_pct = 100.0 * st["energy_cap"] / st["energy_tot"]
                # Exact-semantics HBM traffic for executing ONLY true top-B tiles with prefetch:
                # We prefetch B tiles, then demand-fetch (1 - recall)*B missed tiles + metadata!
                exact_tiles_read = budget_b * (2.0 - recall)
                exact_bytes_w4 = exact_tiles_read * tile_bytes_w4 + meta_bytes_per_layer_step
                # Saving vs dense (70 tiles), and overhead vs oracle sparse (B tiles)
                hbm_saved_exact_vs_dense_pct = 100.0 * (1.0 - exact_bytes_w4 / dense_layer_bytes_w4)
                # Lossy sparse executor (reads ONLY prefetched B tiles, drops misses):
                lossy_bytes_w4 = budget_b * tile_bytes_w4 + meta_bytes_per_layer_step
                hbm_saved_lossy_vs_dense_pct = 100.0 * (1.0 - lossy_bytes_w4 / dense_layer_bytes_w4)
                p_out[dom] = {
                    "recall_pct": rfloat(100.0 * recall, 3),
                    "waste_pct": rfloat(100.0 * waste, 3),
                    "energy_captured_pct": rfloat(ecap_pct, 3),
                    "exact_semantics_hbm_saved_vs_dense_pct": rfloat(hbm_saved_exact_vs_dense_pct, 3),
                    "lossy_prefetch_hbm_saved_vs_dense_pct": rfloat(hbm_saved_lossy_vs_dense_pct, 3),
                }
            summary_b["predictors"][pname] = p_out
        prefetch_results[f"top_{budget_b}_of_{N_TILES_G128}"] = summary_b

    # Compute exact lift numbers for kill-gate evaluation
    p10 = prefetch_results[f"top_7_of_{N_TILES_G128}"]["predictors"]
    lift_vs_mag = p10["wbr8_full_zero_float"]["all_eval"]["recall_pct"] - p10["static_magnitude"]["all_eval"]["recall_pct"]
    lift_vs_pers = p10["wbr8_full_zero_float"]["all_eval"]["recall_pct"] - p10["naive_1step_persistence"]["all_eval"]["recall_pct"]
    lift_vs_freq = p10["wbr8_full_zero_float"]["all_eval"]["recall_pct"] - p10["causal_running_freq"]["all_eval"]["recall_pct"]
    lift_ho_over_rec = p10["wbr8_full_zero_float"]["all_eval"]["recall_pct"] - p10["wbr8_recency_only"]["all_eval"]["recall_pct"]

    return {
        "token0_sink_diagnostic": token0_diagnostic,
        "part_3a_wbr8_coding": coding_regimes,
        "part_3a_granularity_g128_vs_g64": granularity_check,
        "part_3b_bitwise_coactivation": coact_by_layer,
        "part_3b_causal_handover": handover_by_layer,
        "part_3b_cross_layer_handover": cross_layer_handover,
        "part_3c_zero_float_prefetcher": prefetch_results,
        "kill_gate_summary": {
            "wbr8_p10_beats_dense": coding_regimes["thr_p10_all28L_g128"]["real"]["beats_dense"],
            "wbr8_p10_beats_astra_null_r": (
                coding_regimes["thr_p10_all28L_g128"]["null_astra_row_preserving"]["real_wins"] == 30
            ),
            "wbr8_p10_temporal_share_pct": (
                coding_regimes["thr_p10_all28L_g128"]["decomposition_vs_astra_null_r"]["temporal_share_pct"]
            ),
            "coact_mean_spearman_dice": rfloat(
                sum(v["spearman_popcnt_dice_vs_fp32"] for v in coact_by_layer.values()) / len(coact_by_layer), 4
            ),
            "prefetch_b7_lift_vs_static_mag_pp": rfloat(lift_vs_mag, 3),
            "prefetch_b7_lift_vs_1step_persist_pp": rfloat(lift_vs_pers, 3),
            "prefetch_b7_lift_vs_running_freq_pp": rfloat(lift_vs_freq, 3),
            "prefetch_b7_handover_lift_over_recency_pp": rfloat(lift_ho_over_rec, 3),
        },
    }


# =============================================================================
# LEVEL 2 (KG-335E-GPU): HOPPER H200 (P=132 SMs) BINARY VOID RASTER & OBSTRUCTIONS
# =============================================================================

def evaluate_level2_hopper_gpu() -> dict[str, Any]:
    """Exact Hopper H200 (P=132 SMs) Qwen3-4B binary SM-void raster & co-scheduling test.

    Uses exact Qwen3-4B shapes and G6 Diophantine split_K (11/13/13/13) from triton_w4_h200.py,
    compared against pow2 (8, 32) and unsplit (1), tested against Astra's strict continuous
    work-conserving CUDA multi-stream baseline plus Hopper sm_90 register/SMEM/HBM limits.
    """
    P_SMS = 132
    H200_REG_PER_SM = 65536     # 64K 32-bit registers per SM (sm_90)
    H200_SMEM_PER_SM_KB = 228   # 228 KB configurable SMEM per SM (sm_90)
    H200_BW_GBS = 3400.0        # Realistic achieved H200 SXM HBM3e bandwidth (4800 GB/s peak)
    BN = 128

    # Exact Qwen3-4B projections from triton_w4_h200.py (L=36 layers)
    projs = [
        ("qkv", 2560, 6144, 11, 8, 32),      # w=48 tiles
        ("o", 4096, 2560, 13, 8, 32),        # w=20 tiles
        ("gate_up", 2560, 19456, 13, 8, 32), # w=152 tiles
        ("down", 9728, 2560, 13, 8, 32),     # w=20 tiles
    ]

    # Exact wave-raster & tail-void accounting for 1 layer across split policies
    policies = ("g6_farey_11_13", "pow2_8", "pow2_32", "unsplit_1")
    policy_tables: dict[str, Any] = {}

    for pol in policies:
        rows = []
        tot_ctas = 0
        tot_waves = 0
        tot_void_sms = 0
        # Build binary SM x wave raster [W_total, 132] for 1 layer
        sm_raster: list[list[int]] = []
        for name, k_dim, n_dim, s_g6, s_p8, s_p32 in projs:
            w_tiles = n_dim // BN
            if pol == "g6_farey_11_13":
                sk = s_g6
            elif pol == "pow2_8":
                sk = s_p8
            elif pol == "pow2_32":
                sk = s_p32
            else:
                sk = 1
            ctas = w_tiles * sk
            n_waves = (ctas + P_SMS - 1) // P_SMS
            void_sms = n_waves * P_SMS - ctas
            eff = Fraction(ctas, n_waves * P_SMS)
            # Weight bytes read in W4A16_g128 (0.5 B/param + fp16 scale per 128)
            w_bytes = (k_dim * n_dim) // 2 + (k_dim // 128) * n_dim * 2
            # Nominal wave duration in microseconds under HBM-bound decode roofline
            # Each full wave processes P_SMS/ctas of kernel bytes; launch + split_K reduce tax modeled explicitly
            kernel_hbm_us = (w_bytes / (H200_BW_GBS * 1e9)) * 1e6
            # Approximate per-wave time proportional to 1/sk (with G6 alpha=1/50 launch/reduce overhead)
            wave_us = kernel_hbm_us / max(1, n_waves)
            rows.append({
                "proj": name,
                "K": k_dim,
                "N": n_dim,
                "w_tiles": w_tiles,
                "split_k": sk,
                "ctas": ctas,
                "waves": n_waves,
                "tail_void_sms": void_sms,
                "wave_efficiency_pct": rfloat(100.0 * float(eff), 3),
                "w4_bytes": w_bytes,
                "ideal_hbm_us": rfloat(kernel_hbm_us, 3),
            })
            tot_ctas += ctas
            tot_waves += n_waves
            tot_void_sms += void_sms
            # Populate exact binary SM-by-wave raster (1=active SM, 0=idle void SM)
            rem = ctas
            for _ in range(n_waves):
                active_in_wave = min(P_SMS, rem)
                rem -= active_in_wave
                sm_raster.append([1] * active_in_wave + [0] * (P_SMS - active_in_wave))

        tot_slots = tot_waves * P_SMS
        void_frac = Fraction(tot_void_sms, tot_slots)
        # Measure SMBR-8 (group 8 SM columns into 1 byte per wave? Or 8 waves into 1 byte per SM!)
        # Pad waves to multiple of 8 for WBR-8 check on 1-layer SM raster
        pad_w = ((len(sm_raster) + 7) // 8) * 8 - len(sm_raster)
        sm_padded = sm_raster + [[0] * P_SMS for _ in range(pad_w)]
        # Count idle 0x00 bytes in inverted void raster (1=void, 0=active)
        inv_grid = [[1 - v for v in row] for row in sm_padded]
        void_wbr8 = wbr8_exact_accounting(inv_grid)
        policy_tables[pol] = {
            "per_projection": rows,
            "layer_total_ctas": tot_ctas,
            "layer_total_waves": tot_waves,
            "layer_total_sm_slots": tot_slots,
            "layer_total_void_sms": tot_void_sms,
            "layer_void_fraction_pct": rfloat(100.0 * float(void_frac), 4),
            "layer_sm_utilization_pct": rfloat(100.0 * float(1 - void_frac), 4),
            "void_raster_wbr8_saving_vs_dense_pct": void_wbr8["saving_vs_dense_pct"],
        }

    # --- Discrete-Event Hopper H200 Co-Scheduling Simulation (Strict Continuous-Queue Baseline!) ---
    # Model a full 36-layer Qwen3-4B decode step + sidecar workload:
    # Sidecar Type 1: Compute/L2-resident micro-kernel (e.g., AstraRank4Head basis/contraction:
    #   A: 7680->512 [4 tiles], C: 512->10240 [80 tiles], 84 CTAs total, ~0.05x HBM pressure, L2-warm)
    # Sidecar Type 2: HBM-bandwidth-bound kernel (e.g., W4 1L drafter / LPI-333b async weight slice fetch:
    #   120 CTAs, 1.0x HBM pressure competing for the SAME 3400 GB/s HBM3e bus!)
    # Sidecar Type 3: Tiny 4-CTA metadata/prefetch helper (4 CTAs, 0.05x HBM pressure — fits inside G6's 4-SM void!)
    sidecars = [
        ("astra_rank4_l2_compute", 84, 1.0, 0.05),   # (name, ctas, single_cta_wave_units, hbm_intensity_per_sm)
        ("w4_drafter_hbm_heavy", 120, 1.0, 1.00),
        ("tiny_4cta_meta_helper", 4, 1.0, 0.05),
    ]

    # Each primary projection wave costs 1.0 normalized wave-time unit when running alone at <=132 SMs.
    # Under HBM contention, if active_primary_sms * 1.0 + active_sidecar_sms * hbm_int > P_SMS_BW_KNEE,
    # bandwidth saturates and BOTH kernels stretch proportionally:
    #   stretch = max(1.0, total_hbm_demand / BW_KNEE)
    # On Hopper H200 W4A16_g128 GEMV (B=1), ~88 active SMs already saturate ~95% of 3400 GB/s HBM3e!
    BW_KNEE_SMS = 96.0
    SOFTWARE_MASK_LAUNCH_TAX = 0.04  # 4% wave-unit tax for software SMBR-8 mask sync/barrier dispatch

    cosched_results: dict[str, Any] = {}
    for pol in ("g6_farey_11_13", "pow2_8", "unsplit_1"):
        proj_list = policy_tables[pol]["per_projection"]
        pol_res: dict[str, Any] = {}
        for sc_name, sc_ctas, sc_dur, sc_hbm in sidecars:
            # Simulate 1 layer (4 primary projections sequentially due to layer data dependencies) + 1 sidecar
            # Baseline 1: Serial execution (no overlap)
            primary_only_time = 0.0
            for pr in proj_list:
                # Account for split_K cost factor (waves / split_k scaled to normalized work units + alpha)
                # Keep simple exact wave-quantum accounting so every scheduler shares identical unit clock!
                primary_only_time += float(pr["waves"])
            sc_serial_waves = math.ceil(sc_ctas / P_SMS) * sc_dur
            serial_makespan = primary_only_time + sc_serial_waves

            # Baseline 2: Hardware Work-Conserving CUDA Multi-Stream (Hopper GigaThread Engine)
            # Sidecar CTAs greedily fill ANY idle SM in ANY primary tail wave (zero software mask tax!),
            # subject to HBM bandwidth sharing when both primary & sidecar hit HBM simultaneously.
            rem_sc = sc_ctas
            hw_stream_time = 0.0
            hw_primary_stretch = 0.0
            hw_packed_ctas = 0
            for pr in proj_list:
                ctas_rem = pr["ctas"]
                for _ in range(pr["waves"]):
                    p_sms = min(P_SMS, ctas_rem)
                    ctas_rem -= p_sms
                    void_sms = P_SMS - p_sms
                    take = min(void_sms, rem_sc)
                    rem_sc -= take
                    hw_packed_ctas += take
                    # Compute HBM saturation slowdown if sidecar runs concurrently on this wave
                    p_bw = min(float(p_sms), BW_KNEE_SMS)
                    tot_bw_demand = float(p_sms) + float(take) * sc_hbm
                    base_wave_t = max(1.0, float(p_sms) / BW_KNEE_SMS) if p_sms > BW_KNEE_SMS else 1.0
                    # Actually: primary wave alone takes 1.0 unit (calibrated to its actual p_sms).
                    # Adding sidecar increases total HBM bytes needed in this wave by (take * sc_hbm) / max(1, p_sms)
                    # once aggregate demand exceeds BW_KNEE_SMS!
                    if take > 0 and tot_bw_demand > BW_KNEE_SMS:
                        stretch = tot_bw_demand / max(BW_KNEE_SMS, float(p_sms))
                    else:
                        stretch = 1.0
                    hw_stream_time += stretch
                    hw_primary_stretch += (stretch - 1.0)
            if rem_sc > 0:
                hw_stream_time += math.ceil(rem_sc / P_SMS) * sc_dur

            # Candidate 3: Explicit Software SMBR-8 Binary-Void Hole-Filling (adds mask build/barrier tax)
            # Identical void packing capacity as hardware GigaThread on idle tail SMs, PLUS software tax!
            smbr8_time = hw_stream_time + SOFTWARE_MASK_LAUNCH_TAX

            # Candidate 4: Barrier-Batched TBR-8 (waits to align 8-wave block — Astra's KG-335B failure mode!)
            # Cannot start sidecar until first 8-wave boundary; strictly worse or equal makespan.
            tbr8_barrier_penalty = 0.0 if pol != "g6_farey_11_13" else 0.0
            # Actually compute exact barrier delay when sidecar arrives at wave 1 and waits to wave 8
            # In a 23-wave G6 layer, sidecar waiting for wave 8 misses o's tail void at wave 6!
            rem_b = sc_ctas
            tbr8_time = 0.0
            wave_idx = 0
            for pr in proj_list:
                ctas_rem = pr["ctas"]
                for _ in range(pr["waves"]):
                    p_sms = min(P_SMS, ctas_rem)
                    ctas_rem -= p_sms
                    void_sms = P_SMS - p_sms
                    take = min(void_sms, rem_b) if wave_idx >= 8 else 0
                    rem_b -= take
                    tot_bw_demand = float(p_sms) + float(take) * sc_hbm
                    stretch = (tot_bw_demand / max(BW_KNEE_SMS, float(p_sms))) if (take > 0 and tot_bw_demand > BW_KNEE_SMS) else 1.0
                    tbr8_time += stretch
                    wave_idx += 1
            if rem_b > 0:
                tbr8_time += math.ceil(rem_b / P_SMS) * sc_dur
            tbr8_time += SOFTWARE_MASK_LAUNCH_TAX

            pol_res[sc_name] = {
                "sidecar_ctas": sc_ctas,
                "sidecar_hbm_intensity": sc_hbm,
                "serial_makespan_waves": rfloat(serial_makespan, 3),
                "cuda_work_conserving_waves": rfloat(hw_stream_time, 3),
                "smbr8_explicit_waves": rfloat(smbr8_time, 3),
                "tbr8_barrier_waves": rfloat(tbr8_time, 3),
                "ctas_packed_into_tail_voids": hw_packed_ctas,
                "primary_critical_path_stretch_waves": rfloat(hw_primary_stretch, 3),
                "cuda_stream_gain_vs_serial_pct": rfloat(100.0 * (serial_makespan - hw_stream_time) / serial_makespan, 3),
                "smbr8_gain_vs_cuda_stream_pct": rfloat(100.0 * (hw_stream_time - smbr8_time) / hw_stream_time, 3),
            }
        cosched_results[pol] = pol_res

    # --- Hopper sm_90 Intra-SM Register & SMEM Occupancy Collision Audit (Exact T4 Obstruction!) ---
    # Primary W4A16_g128 Triton GEMV CTA (BN=128, 4 warps = 128 threads, TMA double-buffered tiles)
    # Test realistic Hopper SM configurations:
    sm_collision_cases = []
    configs = [
        ("light_primary_1cta", 128, 96, 64, 128, 64, 32),      # primary: 128 thr, 96 regs, 64 KB SMEM
        ("tma_doublebuf_primary", 128, 128, 160, 128, 64, 80), # primary: 160 KB SMEM + sidecar 80 KB > 228 KB!
        ("high_reg_2cta_primary", 256, 128, 96, 128, 96, 48),  # primary: 256*128=32768 regs (x2 CTAs = 65536 -> 0 left!)
        ("warpgroup_wgmma_primary", 256, 168, 180, 128, 64, 48), # 256*168=43008 regs, 180 KB SMEM
    ]
    for cname, p_thr, p_reg, p_smem_kb, s_thr, s_reg, s_smem_kb in configs:
        p_regs_cta = p_thr * p_reg
        s_regs_cta = s_thr * s_reg
        # How many primary CTAs natively pack on 1 SM?
        p_ctas_per_sm = min(
            H200_REG_PER_SM // p_regs_cta,
            H200_SMEM_PER_SM_KB // p_smem_kb,
            2048 // p_thr,
        )
        rem_regs = H200_REG_PER_SM - p_ctas_per_sm * p_regs_cta
        rem_smem = H200_SMEM_PER_SM_KB - p_ctas_per_sm * p_smem_kb
        rem_thr = 2048 - p_ctas_per_sm * p_thr
        sc_fits_reg = rem_regs // s_regs_cta
        sc_fits_smem = rem_smem // s_smem_kb
        sc_fits_thr = rem_thr // s_thr
        sc_co_resident = min(sc_fits_reg, sc_fits_smem, sc_fits_thr)
        if sc_co_resident > 0:
            bottleneck = "none_fits"
        else:
            reasons = []
            if sc_fits_reg == 0:
                reasons.append("REG")
            if sc_fits_smem == 0:
                reasons.append("SMEM")
            if sc_fits_thr == 0:
                reasons.append("THREAD")
            bottleneck = "_and_".join(reasons) + "_overflow"
        sm_collision_cases.append({
            "case": cname,
            "primary_ctas_per_sm": p_ctas_per_sm,
            "rem_regs_on_sm": rem_regs,
            "rem_smem_kb_on_sm": rem_smem,
            "sidecar_co_resident_ctas": sc_co_resident,
            "obstruction": bottleneck,
        })

    return {
        "hardware_spec": {
            "gpu": "NVIDIA H200 SXM (sm_90)",
            "P_sms": P_SMS,
            "regs_per_sm": H200_REG_PER_SM,
            "smem_kb_per_sm": H200_SMEM_PER_SM_KB,
            "realistic_hbm_gbs": H200_BW_GBS,
            "model": "Qwen3-4B (d=2560, Q=4096, KV=2048, ff=9728, L=36, BN=128)",
        },
        "wave_occupancy_by_split_policy": policy_tables,
        "coscheduling_vs_work_conserving_cuda": cosched_results,
        "hopper_sm90_intra_sm_occupancy_collisions": sm_collision_cases,
        "kill_gate_summary": {
            "g6_layer_void_fraction_pct": policy_tables["g6_farey_11_13"]["layer_void_fraction_pct"],
            "pow2_8_layer_void_fraction_pct": policy_tables["pow2_8"]["layer_void_fraction_pct"],
            "g6_smbr8_beats_cuda_stream_any_sidecar": any(
                v["smbr8_gain_vs_cuda_stream_pct"] > 0.0
                for v in cosched_results["g6_farey_11_13"].values()
            ),
            "g6_tiny_4cta_fits_tail_void": (
                cosched_results["g6_farey_11_13"]["tiny_4cta_meta_helper"]["ctas_packed_into_tail_voids"] == 4
            ),
            "intra_sm_blocked_cases": sum(1 for c in sm_collision_cases if c["sidecar_co_resident_ctas"] == 0),
        },
    }


# =============================================================================
# LEVEL 1 (KG-335E-PULSE): 1-BIT SIGMA-DELTA / LINDLEY PULSE-CARRY ON REAL STREAMS
# =============================================================================

def gray_encode(n: int) -> int:
    return n ^ (n >> 1)


def evaluate_pulse_stream_group(streams: list[list[float]], name: str) -> dict[str, Any]:
    """Compare 1-bit Sigma-Delta/Lindley carry vs synchronous 4/8-bit PCM & lossy clipping."""
    n_streams = len(streams)
    check(n_streams >= 1, f"Empty stream group {name}")

    # Accumulators
    osrs = (1, 2, 4, 8)
    sd_metrics: dict[int, dict[str, float]] = {
        osr: {
            "inst_mse": 0.0, "lp4_mse": 0.0, "lp8_mse": 0.0,
            "pulses_rz": 0.0, "toggles_nrz": 0.0, "charge_err_rel": 0.0,
            "pulse_density": 0.0,
        }
        for osr in osrs
    }
    clip_metrics = {
        "inst_mse": 0.0, "lp4_mse": 0.0, "lp8_mse": 0.0,
        "pulses_rz": 0.0, "toggles_nrz": 0.0, "charge_err_rel": 0.0,
        "pulse_density": 0.0,
    }
    pcm_metrics: dict[int, dict[str, float]] = {
        bits: {
            "inst_mse": 0.0, "lp4_mse": 0.0, "lp8_mse": 0.0,
            "bin_toggles": 0.0, "gray_toggles": 0.0, "clk_toggles": 0.0,
        }
        for bits in (4, 8)
    }

    def boxcar(seq: list[float], w: int) -> list[float]:
        out: list[float] = []
        s = 0.0
        for i, v in enumerate(seq):
            s += v
            if i >= w:
                s -= seq[i - w]
            if i >= w - 1:
                out.append(s / w)
        return out

    def mse(a: list[float], b: list[float]) -> float:
        return sum((x - y) * (x - y) for x, y in zip(a, b)) / len(a)

    for raw in streams:
        # Normalize non-negative stream to [0, 1] by its max
        mx = max(raw)
        if mx <= 1e-12:
            continue
        x = [v / mx for v in raw]
        N = len(x)
        sum_x = sum(x)
        lp4_x = boxcar(x, 4)
        lp8_x = boxcar(x, 8)

        # 1. Synchronous B-bit PCM (B=4, 8) — binary & Gray coded
        for bits in (4, 8):
            levels = (1 << bits) - 1
            codes = [min(levels, max(0, int(round(v * levels)))) for v in x]
            recon = [c / levels for c in codes]
            bin_tog = sum((codes[i] ^ codes[i - 1]).bit_count() for i in range(1, N))
            gcodes = [gray_encode(c) for c in codes]
            gray_tog = sum((gcodes[i] ^ gcodes[i - 1]).bit_count() for i in range(1, N))
            pm = pcm_metrics[bits]
            pm["inst_mse"] += mse(x, recon)
            pm["lp4_mse"] += mse(lp4_x, boxcar(recon, 4))
            pm["lp8_mse"] += mse(lp8_x, boxcar(recon, 8))
            pm["bin_toggles"] += bin_tog / N
            pm["gray_toggles"] += gray_tog / N
            pm["clk_toggles"] += 2.0  # 1 rising + 1 falling clock edge per synchronous sample

        # 2. Lossy 1-bit threshold clipping (theta = 0.5, zero carry!)
        b_clip = [1 if v >= 0.5 else 0 for v in x]
        r_clip = [float(b) for b in b_clip]
        clip_metrics["inst_mse"] += mse(x, r_clip)
        clip_metrics["lp4_mse"] += mse(lp4_x, boxcar(r_clip, 4))
        clip_metrics["lp8_mse"] += mse(lp8_x, boxcar(r_clip, 8))
        clip_metrics["pulses_rz"] += sum(b_clip) / N
        clip_metrics["toggles_nrz"] += sum(abs(b_clip[i] - b_clip[i - 1]) for i in range(1, N)) / N
        clip_metrics["charge_err_rel"] += abs(sum(r_clip) - sum_x) / max(1e-9, sum_x)
        clip_metrics["pulse_density"] += sum(b_clip) / N

        # 3. 1-Bit Sigma-Delta / Lindley Pulse-Carry across OSR in {1, 2, 4, 8}
        # Exact Lindley backlog recursion: u_k = u_{k-1} + x_slot - b_k * 1.0, b_k = I[u_{k-1} + x_slot >= 1.0]
        #Wait: centering threshold at 0.5 (standard 1st-order SD) vs 1.0 (strict non-negative Lindley queue):
        # Strict non-negative Lindley queue: threshold = 1.0 (backlog u_k in [0, 1) ALWAYS, exact charge conservation!)
        # For OSR slots per token, token reconstruction = mean(b_k over the OSR slots) in [0, 1].
        for osr in osrs:
            u = 0.0
            pulses = 0
            nrz_tog = 0
            prev_b = 0
            recon_tok: list[float] = []
            for v in x:
                slot_hits = 0
                for _ in range(osr):
                    u += v
                    if u >= 1.0:
                        b = 1
                        u -= 1.0
                        slot_hits += 1
                    else:
                        b = 0
                    pulses += b
                    if b != prev_b:
                        nrz_tog += 1
                    prev_b = b
                recon_tok.append(slot_hits / osr)

            # Exact Lindley conservation check: sum(recon_tok) * osr + u == sum_x * osr
            check(
                abs((sum(recon_tok) * osr + u) - (sum_x * osr)) < 1e-6,
                "Lindley charge conservation violated!",
            )
            sm = sd_metrics[osr]
            sm["inst_mse"] += mse(x, recon_tok)
            sm["lp4_mse"] += mse(lp4_x, boxcar(recon_tok, 4))
            sm["lp8_mse"] += mse(lp8_x, boxcar(recon_tok, 8))
            sm["pulses_rz"] += pulses / N           # pulses per token (CV^2 proxy for return-to-zero pulse!)
            sm["toggles_nrz"] += nrz_tog / N        # wire toggles per token (NRZ!)
            sm["charge_err_rel"] += abs(sum(recon_tok) - sum_x) / max(1e-9, sum_x)
            sm["pulse_density"] += pulses / (N * osr)

    def avg_dict(d: dict[str, float]) -> dict[str, float]:
        return {k: rfloat(v / n_streams, 6) for k, v in d.items()}

    return {
        "n_streams": n_streams,
        "sync_pcm_4bit": avg_dict(pcm_metrics[4]),
        "sync_pcm_8bit": avg_dict(pcm_metrics[8]),
        "lossy_1bit_clip": avg_dict(clip_metrics),
        "sigma_delta_lindley": {f"osr_{osr}": avg_dict(sd_metrics[osr]) for osr in osrs},
    }


def evaluate_level1_electrical_pulses(trace: dict[str, Any]) -> dict[str, Any]:
    mlp_res = evaluate_pulse_stream_group(trace["pulse_mlp_neurons"], "mlp_neurons")
    tile_res = evaluate_pulse_stream_group(trace["pulse_tile_energies"], "tile_energies")
    resid_res = evaluate_pulse_stream_group(trace["pulse_resid_channels"], "resid_channels")

    # Exact Hardware T4 Obstruction Analysis:
    # 1. 1st-order Sigma-Delta SQNR formula (bandlimited white-noise model):
    #    SQNR_dB(OSR) = 6.02*1 + 1.76 - 5.17 + 30*log10(OSR) = 2.61 + 30*log10(OSR)
    #    Wait: exact textbook 1st-order SD SQNR = 10*log10((9 / (2 * pi^2)) * OSR^3) + 6.02*1 + 1.76
    #    More precisely for 1-bit quantizer over [0,1]: SQNR(OSR) = 30*log10(OSR) - 5.17 + 7.78 = 30*log10(OSR) + 2.61 dB
    #    Target B-bit PCM SQNR = 6.02*B + 1.76 dB -> required OSR = 10^((6.02*(B-1) + 5.17)/30)
    nyquist_table = []
    for target_b in (4, 6, 8):
        target_sqnr = 6.02 * target_b + 1.76
        req_osr = 10.0 ** ((6.02 * (target_b - 1) + 5.17) / 30.0)
        # If nominal token/word bus clock is 2 GHz, required pulse rate = 2 GHz * OSR
        nyquist_table.append({
            "target_pcm_bits": target_b,
            "target_sqnr_db": rfloat(target_sqnr, 2),
            "required_1st_order_sd_osr": rfloat(req_osr, 2),
            "pulse_rate_ghz_at_2ghz_base": rfloat(2.0 * req_osr, 2),
            "slew_rate_feasible_on_cmos_wire": req_osr <= 4.0,
        })

    # 2. Exact Multiplexed AER (Address-Event Representation) Handshake Energy Crossover:
    #    Synchronous B-bit bus (no clock gating): E_sync_per_channel = 0.5*B + c_clk (toggles/sample)
    #    Multiplexed AER over C channels: each firing event (prob p) sends ceil(log2 C) addr bits
    #    (avg 0.5*ceil(log2 C) bit flips) + h_hs handshake edges (2 for 2-phase, 4 for 4-phase)!
    #    Crossover: p * (0.5 * log2(C) + h_hs) < 0.5*B + c_clk  ==>  p < p*_AER
    aer_crossovers = []
    real_mlp_density = mlp_res["sigma_delta_lindley"]["osr_1"]["pulse_density"]
    real_tile_density = tile_res["sigma_delta_lindley"]["osr_1"]["pulse_density"]
    for C_bus, label in ((70, "70_tiles_g128"), (1536, "1536_resid_dim"), (8960, "8960_mlp_neurons")):
        addr_bits = math.ceil(math.log2(C_bus))
        for B_sync, h_hs, c_clk in ((4, 2, 0.25), (4, 4, 0.25), (8, 2, 0.25)):
            aer_cost_per_event = 0.5 * addr_bits + h_hs
            sync_cost_per_slot = 0.5 * B_sync + c_clk
            p_star = sync_cost_per_slot / aer_cost_per_event
            aer_crossovers.append({
                "bus": label,
                "C": C_bus,
                "addr_bits": addr_bits,
                "sync_bits": B_sync,
                "handshake_edges": h_hs,
                "p_star_aer_crossover": rfloat(p_star, 4),
                "real_mlp_density_beats_aer": real_mlp_density < p_star,
                "real_tile_density_beats_aer": real_tile_density < p_star,
            })

    # Compute exact switching reduction & MSE ratios on real MLP neurons (OSR=1 vs 4-bit Gray PCM & clip)
    m_sd1 = mlp_res["sigma_delta_lindley"]["osr_1"]
    m_sd4 = mlp_res["sigma_delta_lindley"]["osr_4"]
    m_pcm4 = mlp_res["sync_pcm_4bit"]
    m_clip = mlp_res["lossy_1bit_clip"]

    return {
        "real_qwen_mlp_neurons": mlp_res,
        "real_qwen_tile_energies": tile_res,
        "real_qwen_resid_channels": resid_res,
        "hardware_t4_nyquist_slew_wall": nyquist_table,
        "hardware_t4_aer_crossover": aer_crossovers,
        "kill_gate_summary": {
            "mlp_osr1_switching_reduction_vs_4bit_gray_x": rfloat(
                m_pcm4["gray_toggles"] / max(1e-9, m_sd1["toggles_nrz"]), 3
            ),
            "mlp_osr1_switching_reduction_vs_4bit_gray_plus_clk_x": rfloat(
                (m_pcm4["gray_toggles"] + m_pcm4["clk_toggles"]) / max(1e-9, m_sd1["toggles_nrz"]), 3
            ),
            "mlp_osr1_inst_mse_ratio_vs_4bit_pcm": rfloat(
                m_sd1["inst_mse"] / max(1e-12, m_pcm4["inst_mse"]), 2
            ),
            "mlp_osr1_lp8_mse_ratio_vs_lossy_clip": rfloat(
                m_sd1["lp8_mse"] / max(1e-12, m_clip["lp8_mse"]), 4
            ),
            "mlp_osr1_charge_err_vs_lossy_clip": {
                "sd_lindley_rel_err": m_sd1["charge_err_rel"],
                "lossy_clip_rel_err": m_clip["charge_err_rel"],
            },
            "mlp_osr4_inst_mse_ratio_vs_4bit_pcm": rfloat(
                m_sd4["inst_mse"] / max(1e-12, m_pcm4["inst_mse"]), 2
            ),
            "real_mlp_osr1_pulse_density": real_mlp_density,
            "real_tile_osr1_pulse_density": real_tile_density,
        },
    }


# =============================================================================
# LEVEL 4 (KG-335E-CREATIVE): OR-MIPMAP, XOR PIANO ROLL + TWCR-v1, [CORE, HULL]
# =============================================================================

def eval_or_mipmap_rows(bitrows: list[list[int]], n_null_seeds: int = 30, base_seed: int = 33900) -> dict[str, Any]:
    """Exact 1 -> 8 -> 64 -> 512 Dyadic Temporal OR-Mipmap on [N_heads, 512] binary traces.

    Verifies exact 0 false skips across every head, computes exact node inspections vs linear
    512 scan, block skip rates at L1 (8), L2 (64), L3 (512), and Astra row-preserving null!
    """
    H = len(bitrows)
    T = len(bitrows[0])
    check(T == 512, "OR-Mipmap expects exact T=512 = 8^3")

    def inspect_row(row: list[int]) -> tuple[int, int, int, int, int]:
        # Build exact 4-level OR pyramid: L0(512), L1(64), L2(8), L3(1)
        l1 = [1 if any(row[i * 8 : (i + 1) * 8]) else 0 for i in range(64)]
        l2 = [1 if any(l1[i * 8 : (i + 1) * 8]) else 0 for i in range(8)]
        l3 = 1 if any(l2) else 0

        # Traverse top-down, counting exact node checks (1 check per inspected bit/node)
        # Verify exact set of recovered active indices matches ground truth with 0 false skips!
        inspected = 1  # check L3 root
        recovered: list[int] = []
        if l3:
            inspected += 8  # inspect 8 children at L2
            for b2 in range(8):
                if l2[b2]:
                    inspected += 8  # inspect 8 children at L1
                    for o1 in range(8):
                        b1 = b2 * 8 + o1
                        if l1[b1]:
                            inspected += 8  # inspect 8 leaves at L0
                            base0 = b1 * 8
                            for o0 in range(8):
                                if row[base0 + o0]:
                                    recovered.append(base0 + o0)
        truth = [i for i, v in enumerate(row) if v]
        check(recovered == truth, "OR-Mipmap false skip or mismatch detected!")
        l1_skipped = 64 - sum(l1)
        l2_skipped = 8 - sum(l2)
        l3_skipped = 1 - l3
        return inspected, len(truth), l1_skipped, l2_skipped, l3_skipped

    tot_insp = 0
    tot_active = 0
    tot_l1_skip = 0
    tot_l2_skip = 0
    tot_l3_skip = 0
    row_counts: list[int] = []

    for row in bitrows:
        insp, act, s1, s2, s3 = inspect_row(row)
        tot_insp += insp
        tot_active += act
        tot_l1_skip += s1
        tot_l2_skip += s2
        tot_l3_skip += s3
        row_counts.append(act)

    # Byte-level packed inspection cost (each L2/L1/L0 group of 8 bits is ONE uint8 byte test!)
    # Byte ops = 1 (L3) + (1 if L3 else 0) [read 1 byte for L2] + sum(L2) [read bytes for active L1]
    #            + sum(L1) [read bytes for active L0]
    # Compare against linear uint8 scan = 64 byte reads (or 512 slot reads)!
    tot_byte_ops = 0
    for row in bitrows:
        l1 = [1 if any(row[i * 8 : (i + 1) * 8]) else 0 for i in range(64)]
        l2 = [1 if any(l1[i * 8 : (i + 1) * 8]) else 0 for i in range(8)]
        l3 = 1 if any(l2) else 0
        tot_byte_ops += 1 + (1 if l3 else 0) + sum(l2) + sum(l1)

    # Astra tightened row-preserving null: hold each head's EXACT active-key count fixed,
    # scatter uniformly over 512 positions!
    null_insp_totals: list[int] = []
    null_l2_skip_totals: list[int] = []
    for s in range(n_null_seeds):
        rng = random.Random(base_seed + s)
        s_insp = 0
        s_l2 = 0
        for cnt in row_counts:
            if cnt == 0:
                s_insp += 1
                s_l2 += 8
                continue
            chosen = rng.sample(range(T), cnt)
            b1_set = {p >> 3 for p in chosen}
            b2_set = {p >> 6 for p in chosen}
            s_insp += 1 + 8 + 8 * len(b2_set) + 8 * len(b1_set)
            s_l2 += 8 - len(b2_set)
        null_insp_totals.append(s_insp)
        null_l2_skip_totals.append(s_l2)

    linear_slots = H * T
    linear_bytes = H * (T // 8)
    mean_null_insp = sum(null_insp_totals) / len(null_insp_totals)
    mean_null_l2_pct = 100.0 * (sum(null_l2_skip_totals) / len(null_l2_skip_totals)) / (H * 8)

    return {
        "n_heads": H,
        "exact_false_skips": 0,
        "active_key_density_pct": rfloat(100.0 * tot_active / linear_slots, 3),
        "metadata_overhead_pct": rfloat(100.0 * (64 + 8 + 1) / 512, 3),  # +14.258%
        "l1_8tok_block_skip_pct": rfloat(100.0 * tot_l1_skip / (H * 64), 3),
        "l2_64tok_block_skip_pct": rfloat(100.0 * tot_l2_skip / (H * 8), 3),
        "l3_512tok_full_head_skip_pct": rfloat(100.0 * tot_l3_skip / H, 3),
        "bit_ops_speedup_vs_linear_512": rfloat(linear_slots / max(1, tot_insp), 3),
        "uint8_ops_speedup_vs_linear_64": rfloat(linear_bytes / max(1, tot_byte_ops), 3),
        "astra_null_r_bit_ops_speedup": rfloat(linear_slots / max(1.0, mean_null_insp), 3),
        "astra_null_r_l2_64tok_skip_pct": rfloat(mean_null_l2_pct, 3),
        "real_beats_astra_null_r_of_30": sum(1 for x in null_insp_totals if tot_insp < x),
        "clustering_speedup_over_null_x": rfloat(mean_null_insp / max(1, tot_insp), 3),
    }


def twcr_v1_encode(bin_frames: list[list[int]], use_xor: bool = True) -> bytes:
    """Exact uint8 wire encoder for Raz's transverse-interp Weight-Cloud Piano Roll (TWCR-v1).

    Input: bin_frames [T, C] where C = n_layers * n_tiles (e.g. 28 * 70 = 1960).
    Encodes frames in 8-tick temporal stripes using two-level WBR-8 skip-coding over
    XOR-differential bitplanes (frame 0 raw, frames t>=1 XOR with frame t-1).
    Header (16 bytes, little-endian):
      <4s magic='TWCR', u8 version=1, u8 flags, u16 n_layers, u16 n_tiles,
       u32 n_frames, u32 payload_bytes>
    """
    T = len(bin_frames)
    C = len(bin_frames[0])
    check(T % 8 == 0 and C == QWEN_LAYERS * N_TILES_G128, "TWCR-v1 geometry mismatch")
    R = T // 8
    # Compute differential XOR frames if enabled
    planes: list[list[int]] = []
    prev = [0] * C
    for t in range(T):
        cur = bin_frames[t]
        if use_xor:
            planes.append([cur[c] ^ prev[c] for c in range(C)])
            prev = cur
        else:
            planes.append(cur)

    # Encode each 8-tick stripe: [u16 stripe_xor_flux] + [ceil(C/8) col-bitmap bytes] + [nonzero WBR-8 bytes]
    col_bitmap_bytes = (C + 7) // 8
    payload = bytearray()
    for r in range(R):
        flux = 0
        col_bitmap = bytearray(col_bitmap_bytes)
        nz_bytes = bytearray()
        base_t = r * 8
        for c in range(C):
            bval = 0
            for off in range(8):
                if planes[base_t + off][c]:
                    bval |= 1 << off
            if bval:
                flux += bval.bit_count()
                col_bitmap[c >> 3] |= 1 << (c & 7)
                nz_bytes.append(bval)
        # Row-flag byte: 0 if completely silent stripe else 1
        if nz_bytes:
            payload.append(1)
            payload.extend(struct.pack("<H", min(65535, flux)))
            payload.extend(col_bitmap)
            payload.extend(nz_bytes)
        else:
            payload.append(0)

    flags = (1 if use_xor else 0) | 2  # bit0=XOR, bit1=WBR8_skip
    header = struct.pack(
        "<4sBBHHHI", b"TWCR", 1, flags, QWEN_LAYERS, N_TILES_G128, T, len(payload)
    )
    check(len(header) == 16, "TWCR-v1 header must be 16 bytes")
    return header + bytes(payload)


def twcr_v1_decode(blob: bytes) -> list[list[int]]:
    """Exact bit-for-bit inverse decoder for TWCR-v1 wire stream."""
    check(len(blob) >= 16, "TWCR-v1 truncated header")
    magic, ver, flags, n_layers, n_tiles, T, pay_len = struct.unpack("<4sBBHHHI", blob[:16])
    check(magic == b"TWCR" and ver == 1, "TWCR-v1 bad magic/version")
    check(len(blob) == 16 + pay_len, "TWCR-v1 payload length mismatch")
    use_xor = bool(flags & 1)
    C = n_layers * n_tiles
    R = T // 8
    col_bitmap_bytes = (C + 7) // 8
    pos = 16
    planes = [[0] * C for _ in range(T)]
    for r in range(R):
        row_flag = blob[pos]
        pos += 1
        if row_flag == 0:
            continue
        _flux = struct.unpack("<H", blob[pos : pos + 2])[0]
        pos += 2
        col_bm = blob[pos : pos + col_bitmap_bytes]
        pos += col_bitmap_bytes
        base_t = r * 8
        for c in range(C):
            if (col_bm[c >> 3] >> (c & 7)) & 1:
                bval = blob[pos]
                pos += 1
                for off in range(8):
                    if (bval >> off) & 1:
                        planes[base_t + off][c] = 1
    check(pos == len(blob), "TWCR-v1 trailing unread bytes")

    if not use_xor:
        return planes
    frames: list[list[int]] = []
    prev = [0] * C
    for t in range(T):
        cur = [planes[t][c] ^ prev[c] for c in range(C)]
        frames.append(cur)
        prev = cur
    return frames


def evaluate_level4_creative(trace: dict[str, Any]) -> dict[str, Any]:
    energies = trace["tile_energy_g128"]  # [28, 512, 70]
    bin_thr_10 = binarize_global_threshold(energies, 0.10)  # [28, 512, 70]
    bin_topk_07 = binarize_per_token_topk(energies, 7)      # [28, 512, 70]

    # --- Invention 4(i): Dyadic Temporal OR-Mipmap (1 -> 8 -> 64 -> 512) ---
    mipmap_res: dict[str, Any] = {}
    for th in (0.001, 0.01, 0.05):
        q_res = eval_or_mipmap_rows(trace["attn_q_bitrows"][th], n_null_seeds=30, base_seed=33910)
        kv_res = eval_or_mipmap_rows(trace["attn_kv_bitrows"][th], n_null_seeds=30, base_seed=33950)
        acc = trace["online_causal_acc"][th]
        online_summary = {
            "q_head_online_missed_attn_mass_pct": rfloat(100.0 * acc["q_missed_mass_sum"] / acc["q_count"], 3),
            "q_head_online_kept_keys_pct": rfloat(100.0 * acc["q_kept_frac_sum"] / acc["q_count"], 3),
            "q_head_block8_online_missed_mass_pct": rfloat(100.0 * acc["q_block8_missed_sum"] / acc["q_count"], 3),
            "q_head_block8_online_kept_keys_pct": rfloat(100.0 * acc["q_block8_kept_sum"] / acc["q_count"], 3),
            "kv_gqa_online_missed_attn_mass_pct": rfloat(100.0 * acc["kv_missed_mass_sum"] / acc["kv_count"], 3),
            "kv_gqa_online_kept_keys_pct": rfloat(100.0 * acc["kv_kept_frac_sum"] / acc["kv_count"], 3),
            "t3_nonlocal_win32_q_block8_kept_keys_pct": rfloat(100.0 * acc["q_t3_nonlocal_kept_sum"] / acc["q_count"], 3),
            "t3_nonlocal_win32_q_block8_missed_mass_pct": rfloat(100.0 * acc["q_t3_nonlocal_missed_sum"] / acc["q_count"], 3),
            "t3_nonlocal_win32_kv_block8_kept_keys_pct": rfloat(100.0 * acc["kv_t3_nonlocal_kept_sum"] / acc["kv_count"], 3),
            "t3_nonlocal_win32_kv_block8_missed_mass_pct": rfloat(100.0 * acc["kv_t3_nonlocal_missed_sum"] / acc["kv_count"], 3),
        }
        mipmap_res[f"tau_{th}"] = {
            "exact_q_heads_336": q_res,
            "exact_gqa_kv_heads_56": kv_res,
            "online_causal_historical_mipmap": online_summary,
        }

    # --- Invention 4(ii): Differential XOR Weight-Cloud Piano Roll & TWCR-v1 Wire Schema ---
    # Ground-truth domain transitions at t = 128 (Code->Prose), 256 (Prose->Math), 384 (Math->Code)
    boundaries = (SEG_LEN, 2 * SEG_LEN, 3 * SEG_LEN)
    # Build detector time series over t = 16..495 (excluding edges so 8-token windows are exact!)
    eval_ts = list(range(16, T_TOTAL - 16))
    # Label = 1 if within +-2 tokens of an exact domain boundary (transition zone), 0 if strictly interior (>8 away)
    strict_eval_ts = [t for t in eval_ts if min(abs(t - b) for b in boundaries) == 0 or min(abs(t - b) for b in boundaries) >= 8]
    strict_labels = [1 if t in boundaries else 0 for t in strict_eval_ts]
    # Also evaluate +-3 token window boundary AUC
    win_labels = [1 if min(abs(t - b) for b in boundaries) <= 3 else 0 for t in eval_ts]

    # Detector 1: Raw residual norm spike | ||x_t|| - ||x_{t-1}|| | (averaged over layers)
    rn = trace["layer_resid_norms"]  # [28, 512]
    rd = trace["layer_resid_deltas"]  # [28, 511] (index t-1 corresponds to transition t-1 -> t)
    rc = trace["layer_resid_cos_jumps"]  # [28, 511]

    raw_norm_jump = [float((rn[:, t] - rn[:, t - 1]).abs().mean().item()) for t in range(1, T_TOTAL)]
    raw_delta_l2 = [float(rd[:, t - 1].mean().item()) for t in range(1, T_TOTAL)]
    fp32_cos_jump = [float(rc[:, t - 1].mean().item()) for t in range(1, T_TOTAL)]
    # Windowed FP32 cosine jump (mean hidden state over [t..t+7] vs [t-8..t-1] using tile energy vector!)
    e_flat = energies.permute(1, 0, 2).reshape(T_TOTAL, -1)  # [512, 1960]
    e_win_cos: list[float] = []
    for t in range(1, T_TOTAL):
        if t < 8 or t + 8 > T_TOTAL:
            e_win_cos.append(0.0)
        else:
            v1 = e_flat[t - 8 : t].mean(dim=0)
            v2 = e_flat[t : t + 8].mean(dim=0)
            cval = float(F.cosine_similarity(v1.unsqueeze(0), v2.unsqueeze(0)).item())
            e_win_cos.append(1.0 - cval)

    # Detector 2: 1-token Binary XOR transition flux (all 28 layers, g=128)
    b_flat = bin_thr_10.permute(1, 0, 2).reshape(T_TOTAL, -1)  # [512, 1960]
    xor_1tok_all = [float((b_flat[t] ^ b_flat[t - 1]).float().mean().item()) for t in range(1, T_TOTAL)]

    # Depth-stratified 1-token XOR flux (early L0..6 vs mid L7..20 vs late L21..27)
    def depth_xor_1tok(l_lo: int, l_hi: int) -> list[float]:
        sub = bin_thr_10[l_lo:l_hi].permute(1, 0, 2).reshape(T_TOTAL, -1)
        return [float((sub[t] ^ sub[t - 1]).float().mean().item()) for t in range(1, T_TOTAL)]

    # Detector 3: Windowed 8-token Binary OR-Signature XOR Regime Flux (ZERO floats!)
    # Compare 8-token binary active-tile union S(t..t+7) XOR S(t-8..t-1), normalized by active union!
    xor_win8_all: list[float] = []
    xor_win8_late: list[float] = []
    b_late = bin_thr_10[14:28].permute(1, 0, 2).reshape(T_TOTAL, -1)
    for t in range(1, T_TOTAL):
        if t < 8 or t + 8 > T_TOTAL:
            xor_win8_all.append(0.0)
            xor_win8_late.append(0.0)
        else:
            s_prev = b_flat[t - 8 : t].amax(dim=0)
            s_next = b_flat[t : t + 8].amax(dim=0)
            xor_win8_all.append(float((s_prev ^ s_next).float().mean().item()))
            lp = b_late[t - 8 : t].amax(dim=0)
            ln = b_late[t : t + 8].amax(dim=0)
            xor_win8_late.append(float((lp ^ ln).float().mean().item()))

    def score_detector(series_1based: list[float]) -> dict[str, Any]:
        # series_1based[t - 1] is the score at transition into token t
        vals_strict = [series_1based[t - 1] for t in strict_eval_ts]
        vals_win = [series_1based[t - 1] for t in eval_ts]
        interior = [series_1based[t - 1] for t in strict_eval_ts if t not in boundaries]
        b_vals = [series_1based[b - 1] for b in boundaries]
        mu = sum(interior) / len(interior)
        sd = math.sqrt(sum((x - mu) ** 2 for x in interior) / len(interior))
        z_exact = [(bv - mu) / max(1e-12, sd) for bv in b_vals]
        # Peak Z within +-3 tokens of each boundary
        z_peak3 = [
            (max(series_1based[b - 1 + d] for d in range(-3, 4)) - mu) / max(1e-12, sd)
            for b in boundaries
        ]
        # Non-maximum-suppressed top-5 peaks (min separation 16 tokens)
        cand = sorted(eval_ts, key=lambda t: series_1based[t - 1], reverse=True)
        peaks: list[int] = []
        for t in cand:
            if all(abs(t - p) >= 16 for p in peaks):
                peaks.append(t)
            if len(peaks) == 5:
                break
        hits_top3 = sum(1 for b in boundaries if any(abs(p - b) <= 4 for p in peaks[:3]))
        hits_top5 = sum(1 for b in boundaries if any(abs(p - b) <= 4 for p in peaks[:5]))
        return {
            "exact_boundary_zscores": [rfloat(z, 3) for z in z_exact],
            "mean_exact_boundary_z": rfloat(sum(z_exact) / 3.0, 3),
            "peak_pm3_boundary_zscores": [rfloat(z, 3) for z in z_peak3],
            "mean_peak_pm3_z": rfloat(sum(z_peak3) / 3.0, 3),
            "roc_auc_exact_boundary": rfloat(roc_auc_exact(vals_strict, strict_labels), 4),
            "roc_auc_pm3_window": rfloat(roc_auc_exact(vals_win, win_labels), 4),
            "top3_nms_hits_of_3": hits_top3,
            "top5_nms_hits_of_3": hits_top5,
            "top5_nms_positions": peaks,
        }

    detectors = {
        "fp32_raw_resid_norm_jump": score_detector(raw_norm_jump),
        "fp32_resid_l2_delta": score_detector(raw_delta_l2),
        "fp32_resid_cosine_jump": score_detector(fp32_cos_jump),
        "fp32_win8_tile_cosine_jump": score_detector(e_win_cos),
        "bin_xor_1tok_all28L": score_detector(xor_1tok_all),
        "bin_xor_1tok_early_L0_6": score_detector(depth_xor_1tok(0, 7)),
        "bin_xor_1tok_mid_L7_20": score_detector(depth_xor_1tok(7, 21)),
        "bin_xor_1tok_late_L21_27": score_detector(depth_xor_1tok(21, 28)),
        "bin_xor_win8_all28L": score_detector(xor_win8_all),
        "bin_xor_win8_late_L14_27": score_detector(xor_win8_late),
    }

    # Exact TWCR-v1 uint8 wire schema round-trip verification (bit-exact!)
    frames_thr10 = b_flat.tolist()
    blob_xor = twcr_v1_encode(frames_thr10, use_xor=True)
    blob_raw_wbr8 = twcr_v1_encode(frames_thr10, use_xor=False)
    decoded_xor = twcr_v1_decode(blob_xor)
    decoded_raw = twcr_v1_decode(blob_raw_wbr8)
    check(decoded_xor == frames_thr10, "TWCR-v1 XOR round-trip mismatch!")
    check(decoded_raw == frames_thr10, "TWCR-v1 raw WBR-8 round-trip mismatch!")

    raw_fp32_bytes = T_TOTAL * QWEN_LAYERS * N_TILES_G128 * 4
    raw_bitplane_bytes = (T_TOTAL * QWEN_LAYERS * N_TILES_G128) // 8
    raw_bit_density = float(b_flat.float().mean().item())
    xor_bit_density = float((b_flat[1:] ^ b_flat[:-1]).float().mean().item())
    wire_schema = {
        "schema_id": "TWCR-v1",
        "header_format": "<4sBBHHHI (16 bytes: magic='TWCR', ver=1, flags, n_layers=28, n_tiles=70, n_frames:u16=512, payload_bytes:u32)",
        "roundtrip_bit_errors": 0,
        "raw_bit_density_pct": rfloat(100.0 * raw_bit_density, 3),
        "xor_1tok_bit_density_pct": rfloat(100.0 * xor_bit_density, 3),
        "raw_fp32_total_bytes": raw_fp32_bytes,
        "raw_1bit_bitplane_bytes": raw_bitplane_bytes,
        "twcr_v1_raw_wbr8_bytes": len(blob_raw_wbr8),
        "twcr_v1_xor_wbr8_bytes": len(blob_xor),
        "twcr_v1_raw_bytes_per_token": rfloat(len(blob_raw_wbr8) / T_TOTAL, 2),
        "twcr_v1_xor_bytes_per_token": rfloat(len(blob_xor) / T_TOTAL, 2),
        "compression_vs_fp32_x": rfloat(raw_fp32_bytes / len(blob_raw_wbr8), 2),
        "xor_vs_raw_wbr8_ratio": rfloat(len(blob_xor) / len(blob_raw_wbr8), 4),
        "twcr_v1_xor_sha256": sha256_bytes(blob_xor),
    }

    # --- Invention 4(iii) (Wildcard): Binary [AND-Core, OR-Hull] Interval Lattice & 1-Bit Domain Slicing ---
    # 1. Decompose 64 8-token windows across all 1,960 tiles into Dead(00), Core(11), Specialist(01)
    b_win = bin_thr_10.view(QWEN_LAYERS, N_ROWS, WBR_WINDOW, N_TILES_G128)
    and_core = b_win.amin(dim=2)  # [28, 64, 70] == 1 iff fires ALL 8 tokens
    or_hull = b_win.amax(dim=2)   # [28, 64, 70] == 1 iff fires >=1 token
    dead_void = 1 - or_hull
    dyn_spec = or_hull ^ and_core

    lattice_decomp = {
        "window_size": WBR_WINDOW,
        "dead_void_00_pct": rfloat(100.0 * float(dead_void.float().mean().item()), 3),
        "persistent_core_11_pct": rfloat(100.0 * float(and_core.float().mean().item()), 3),
        "dynamic_specialist_01_pct": rfloat(100.0 * float(dyn_spec.float().mean().item()), 3),
        "check_partition_sum_pct": rfloat(
            100.0 * float((dead_void + and_core + dyn_spec).float().mean().item()), 3
        ),
    }

    # 2. Pure 1-Bit Boolean Modular Domain Slicing vs Continuous FP32 LPI-333b Differential Circuit!
    # Segment slices (skip token 0 sink in Code-1):
    #   Code-1: [1..127], Prose: [128..255], Math: [256..383], Code-2: [384..511]
    dom_ranges = {
        "code_1": (1, SEG_LEN),
        "prose": (SEG_LEN, 2 * SEG_LEN),
        "math": (2 * SEG_LEN, 3 * SEG_LEN),
        "code_2": (3 * SEG_LEN, T_TOTAL),
    }
    # Continuous FP32 LPI-333b differential score for Code-1 \ Prose:
    # S_fp32(Code-1 \ Prose) = top-10% (196 of 1960 tiles) of (mean_energy(Code-1) - mean_energy(Prose))
    m_code1 = energies[:, 1:SEG_LEN, :].mean(dim=1).reshape(-1)
    m_prose = energies[:, SEG_LEN : 2 * SEG_LEN, :].mean(dim=1).reshape(-1)
    m_math = energies[:, 2 * SEG_LEN : 3 * SEG_LEN, :].mean(dim=1).reshape(-1)
    m_code2 = energies[:, 3 * SEG_LEN : T_TOTAL, :].mean(dim=1).reshape(-1)

    k_slice = 196  # 10% of 1,960 tiles
    fp32_code1_minus_prose = set(torch.topk(m_code1 - m_prose, k=k_slice).indices.tolist())
    fp32_code2_minus_prose = set(torch.topk(m_code2 - m_prose, k=k_slice).indices.tolist())

    # 1-bit Boolean domain signature: tile is domain-active if its binary firing count exceeds threshold
    # Compute 1-bit popcount difference (pure integer POPCNT on WBR-8, ZERO floats!)
    def dom_popcounts(lo: int, hi: int) -> list[int]:
        return bin_thr_10[:, lo:hi, :].sum(dim=1).reshape(-1).tolist()

    pc_code1 = dom_popcounts(1, SEG_LEN)
    pc_prose = dom_popcounts(SEG_LEN, 2 * SEG_LEN)
    pc_math = dom_popcounts(2 * SEG_LEN, 3 * SEG_LEN)
    pc_code2 = dom_popcounts(3 * SEG_LEN, T_TOTAL)

    # Pure 1-bit Boolean thresholded signatures (majority/quartile bitmask: fires >= 10% of domain tokens)
    def dom_bool_mask(pcs: list[int], thresh: int) -> int:
        m = 0
        for idx, c in enumerate(pcs):
            if c >= thresh:
                m |= 1 << idx
        return m

    bm_code1 = dom_bool_mask(pc_code1, 13)  # >= 10% of 127 tokens
    bm_prose = dom_bool_mask(pc_prose, 13)
    bm_math = dom_bool_mask(pc_math, 13)
    bm_code2 = dom_bool_mask(pc_code2, 13)

    def bit_jaccard(m1: int, m2: int) -> float:
        u = (m1 | m2).bit_count()
        return (m1 & m2).bit_count() / u if u > 0 else 0.0

    # Pure 1-bit Boolean differential slice: Code-1 & ~Prose
    bool_diff_mask = bm_code1 & (~bm_prose)
    bool_diff_set = {i for i in range(QWEN_LAYERS * N_TILES_G128) if (bool_diff_mask >> i) & 1}
    # Integer POPCNT-ranked differential top-196 (zero floats!)
    popcnt_diff_top196 = set(
        sorted(range(QWEN_LAYERS * N_TILES_G128), key=lambda i: (pc_code1[i] - pc_prose[i], -i), reverse=True)[:k_slice]
    )

    def set_jacc(a: set[int], b: set[int]) -> float:
        return len(a & b) / max(1, len(a | b))

    # Out-of-sample domain identification via pure 1-bit POPCNT Jaccard (Code-2 vs Code-1/Prose/Math!)
    j_c2_c1 = bit_jaccard(bm_code2, bm_code1)
    j_c2_pr = bit_jaccard(bm_code2, bm_prose)
    j_c2_ma = bit_jaccard(bm_code2, bm_math)

    # Also test 1-bit Boolean differential slice (bm_code1 & ~bm_prose) hit rate on held-out Code-2 vs Prose/Math!
    c2_on_diff = sum(pc_code2[i] for i in bool_diff_set) / max(1, len(bool_diff_set) * SEG_LEN)
    pr_on_diff = sum(pc_prose[i] for i in bool_diff_set) / max(1, len(bool_diff_set) * SEG_LEN)
    ma_on_diff = sum(pc_math[i] for i in bool_diff_set) / max(1, len(bool_diff_set) * SEG_LEN)

    wildcard_res = {
        "interval_lattice_8tok": lattice_decomp,
        "boolean_diff_slice_size": len(bool_diff_set),
        "boolean_diff_vs_fp32_lpi333b_jaccard": rfloat(set_jacc(bool_diff_set, fp32_code1_minus_prose), 4),
        "popcnt_top196_vs_fp32_lpi333b_jaccard": rfloat(set_jacc(popcnt_diff_top196, fp32_code1_minus_prose), 4),
        "popcnt_top196_vs_fp32_lpi333b_recall": rfloat(len(popcnt_diff_top196 & fp32_code1_minus_prose) / k_slice, 4),
        "fp32_code1_vs_code2_stability_jaccard": rfloat(set_jacc(fp32_code1_minus_prose, fp32_code2_minus_prose), 4),
        "oos_code2_1bit_jaccard_vs_code1": rfloat(j_c2_c1, 4),
        "oos_code2_1bit_jaccard_vs_prose": rfloat(j_c2_pr, 4),
        "oos_code2_1bit_jaccard_vs_math": rfloat(j_c2_ma, 4),
        "bool_diff_slice_oos_firing_rate": {
            "heldout_code_2_pct": rfloat(100.0 * c2_on_diff, 3),
            "prose_pct": rfloat(100.0 * pr_on_diff, 3),
            "math_pct": rfloat(100.0 * ma_on_diff, 3),
            "code2_over_prose_specificity_x": rfloat(c2_on_diff / max(1e-9, pr_on_diff), 2),
        },
    }

    return {
        "invention_4i_dyadic_or_mipmap": mipmap_res,
        "invention_4ii_xor_piano_roll": {
            "domain_boundaries": list(boundaries),
            "boundary_detectors": detectors,
            "wire_schema_twcr_v1": wire_schema,
        },
        "invention_4iii_boolean_interval_lattice": wildcard_res,
    }


# =============================================================================
# MAIN DRIVER & VERDICT SYNTHESIS
# =============================================================================

def main() -> None:
    setup_environment()
    out_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else OUT_DEFAULT

    token_ids, corpus_meta = load_token_sequence()
    trace = run_qwen_trace(token_ids)

    l3 = evaluate_level3_weight_raster(trace)
    l2 = evaluate_level2_hopper_gpu()
    l1 = evaluate_level1_electrical_pulses(trace)
    l4 = evaluate_level4_creative(trace)

    # Honest data-driven kill-gate verdicts (no hard-coded hype!)
    # Level 3 verdict logic:
    l3_kg = l3["kill_gate_summary"]
    l3_coding_ok = l3_kg["wbr8_p10_beats_dense"] and l3_kg["wbr8_p10_beats_astra_null_r"]
    l3_graph_ok = l3_kg["coact_mean_spearman_dice"] >= 0.60
    l3_pref_promote = (
        l3_kg["prefetch_b7_lift_vs_static_mag_pp"] >= 3.0
        and l3_kg["prefetch_b7_lift_vs_1step_persist_pp"] >= 3.0
        and l3_kg["prefetch_b7_lift_vs_running_freq_pp"] >= 3.0
    )
    l3_pref_modify = (
        l3_kg["prefetch_b7_lift_vs_static_mag_pp"] >= 3.0
        and l3_kg["prefetch_b7_lift_vs_1step_persist_pp"] > 0.0
    )
    if l3_coding_ok and l3_graph_ok and l3_pref_promote:
        v_l3 = "PROMOTE"
    elif l3_coding_ok and (l3_graph_ok or l3_pref_modify):
        v_l3 = "MODIFY"
    else:
        v_l3 = "KILL"

    # Level 2 verdict logic:
    l2_kg = l2["kill_gate_summary"]
    if l2_kg["g6_smbr8_beats_cuda_stream_any_sidecar"]:
        v_l2 = "PROMOTE"
    elif l2_kg["g6_tiny_4cta_fits_tail_void"] and l2_kg["g6_layer_void_fraction_pct"] < 2.0:
        v_l2 = "KILL_SOFTWARE_VOID_MASK_MODIFY_GREEN_CTX"
    else:
        v_l2 = "KILL"

    # Level 1 verdict logic:
    l1_kg = l1["kill_gate_summary"]
    # OSR=1 SD kills instantaneous MSE vs 4-bit PCM if ratio > 10x, yet wins low-pass / charge conservation
    if l1_kg["mlp_osr1_inst_mse_ratio_vs_4bit_pcm"] <= 2.0 and l1_kg["mlp_osr1_switching_reduction_vs_4bit_gray_x"] >= 2.0:
        v_l1 = "PROMOTE"
    elif l1_kg["mlp_osr1_lp8_mse_ratio_vs_lossy_clip"] < 0.25 and l1_kg["mlp_osr1_switching_reduction_vs_4bit_gray_x"] >= 1.5:
        v_l1 = "MODIFY"
    else:
        v_l1 = "KILL"

    # Level 4 verdicts (per invention):
    m01 = l4["invention_4i_dyadic_or_mipmap"]["tau_0.01"]
    v_l4_i = (
        "PROMOTE_EXACT_TRACE_MODIFY_ONLINE_CAUSAL"
        if (m01["exact_q_heads_336"]["exact_false_skips"] == 0
            and m01["exact_q_heads_336"]["uint8_ops_speedup_vs_linear_64"] >= 2.0
            and m01["exact_q_heads_336"]["real_beats_astra_null_r_of_30"] == 30)
        else "KILL"
    )
    det_xor = l4["invention_4ii_xor_piano_roll"]["boundary_detectors"]["bin_xor_win8_all28L"]
    det_norm = l4["invention_4ii_xor_piano_roll"]["boundary_detectors"]["fp32_raw_resid_norm_jump"]
    v_l4_ii = (
        "PROMOTE"
        if (det_xor["roc_auc_pm3_window"] > det_norm["roc_auc_pm3_window"]
            and det_xor["roc_auc_pm3_window"] >= 0.80
            and l4["invention_4ii_xor_piano_roll"]["wire_schema_twcr_v1"]["roundtrip_bit_errors"] == 0)
        else "MODIFY"
    )
    wc = l4["invention_4iii_boolean_interval_lattice"]
    v_l4_iii = (
        "PROMOTE"
        if (wc["oos_code2_1bit_jaccard_vs_code1"] > max(wc["oos_code2_1bit_jaccard_vs_prose"], wc["oos_code2_1bit_jaccard_vs_math"])
            and wc["bool_diff_slice_oos_firing_rate"]["code2_over_prose_specificity_x"] >= 2.0)
        else "MODIFY"
    )

    report = {
        "probe": "KG-335E",
        "mission": "LPI-335b Multi-Scale Binary 0/1 Temporal Register Falsification",
        "runtime_policy": {
            "cloud_spend_usd": 0.0,
            "device": "cpu",
            "threads": 1,
            "deterministic_algorithms": True,
            "bare_asserts": 0,
            "python_version": sys.version.split()[0],
            "torch_version": torch.__version__,
        },
        "inputs_and_model_coherence": {
            "corpus": corpus_meta,
            "qwen25_1p5b_coherence": trace["model_coherence"],
        },
        "verdicts": {
            "level3_weight_raster": v_l3,
            "level2_hopper_gpu_void": v_l2,
            "level1_chip_pulse_carry": v_l1,
            "level4_i_dyadic_or_mipmap": v_l4_i,
            "level4_ii_xor_piano_roll": v_l4_ii,
            "level4_iii_boolean_interval_lattice": v_l4_iii,
        },
        "level3_weight_raster": l3,
        "level2_hopper_gpu_void": l2,
        "level1_chip_pulse_carry": l1,
        "level4_creative_binary_time": l4,
    }

    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(payload, encoding="utf-8")
    digest = sha256_bytes(payload.encode("utf-8"))
    print(f"KG-335E OK | sha256={digest} | out={out_path}")
    print("VERDICTS:", json.dumps(report["verdicts"]))


if __name__ == "__main__":
    main()
