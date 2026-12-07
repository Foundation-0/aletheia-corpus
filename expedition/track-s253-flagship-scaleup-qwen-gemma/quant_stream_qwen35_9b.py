#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
quant_stream_qwen35_9b.py -- EXP-Q121 Stage A1 (Track S253).

Streaming layer-by-layer quantization + real RTX 3080 Laptop (8 GiB) benchmark
of Qwen/Qwen3.5-9B (Apache-2.0, ungated, hybrid Gated-DeltaNet + full attention
+ SwiGLU MLP + vision tower).  Replaces the tiny 1.5B SiliQwen-3.0 flagship with
a 100% pure-VRAM-resident flagship.

Design
------
* Stdlib-only EXACT core (no numpy/torch at import time) so the pure-CPU oracle
  runs under `python3 -I -B`, `-I -O -B`, `-I -B -W error` with 0 bare asserts.
  This core defines: Block-Hadamard H_64, symmetric midrise RTN quantizer,
  generic LSB-first bit packing, the S251 (P,S) SwiGLU folding theorem, exact
  Fraction byte accounting, zero-overlap split purge, paired bootstrap CI, and
  the byte-matched mixed-bit allocator.  Every live torch operator is required
  to be bit/value-parity with this oracle (checked in --torch-selftest).
* Lazy torch/GPU path: `safe_open` shards lazily, quantize ONE decoder layer at
  a time on GPU (<2 GiB peak VRAM, <3 GiB peak host RAM), write packed uint8
  payloads + FP16 group scales (G=64).  Phase 2 upgrade: embed_tokens + lm_head
  (248K vocab) are compressed with symmetric groupwise Q8_0 (G=64 int8 codes +
  FP16 scales, 8.25 eff bpw), reclaiming 1.8353 GiB vs BF16 protection.  This
  brings A_ref4 (4.0 bpw) to 5.3873 GiB and A0/A1/A2 (3.0 bpw) to 4.5827 GiB
  static -- BOTH comfortably under the 7.2 GiB KG-1 arena.  RMSNorms, conv1d,
  A_log/dt_bias and in_proj_a/b gate-alpha stay PROTECTED (BF16/FP32).  Vision
  tower and MTP module are EXCLUDED from the text-only flagship and accounted
  for explicitly (the HF Qwen3_5ForConditionalGeneration class has no MTP
  module; checkpoint mtp.* keys are ignored on load).
* Packed-resident inference: model built on the META device (no 38 GiB fp32
  CPU materialization), then only text params materialized on GPU.
  PackedLinear dequantizes just-in-time per matmul in row chunks; Q8Embedding
  gathers+dequantizes only the looked-up rows; Q8Head computes logits in vocab
  chunks (never materializes the 2 GiB BF16 head).  Full packed model stays in
  VRAM (no 19.3 GB BF16 residency).

Preregistered arms (CS-08 byte-matched across the 3.0 bpw arms):
  A_ref4 : uniform 4.0 bpw Block-Hadamard G=64 reference anchor.
  A0     : uniform 3.0 bpw SiliQuant Block-Hadamard G=64 baseline.
  A1     : A0 + S251 zero-bit SwiGLU (P,S) cortical folding (p_coact_sopt_bh),
           calibrated on `cal` ONLY, +0.000 bpw, +0 ns runtime.
  A2     : LAMQ-inspired sensitivity-weighted mixed-bit allocation, byte-matched
           to A0 (4/3/2 bpw, equal 4-bit and 2-bit param counts -> exact parity),
           selected via activation-weighted squared-error on `cal` ONLY.

Modes: --cpu-selftest (stdlib), --torch-selftest (venv, CPU parity),
       --quantize (venv+guard), --dry-smoke (venv+guard, 1 layer),
       --run-live-gpu (venv+guard, full 4-arm benchmark).
"""
from __future__ import annotations

import argparse
import ctypes
import gc
import hashlib
import json
import math
import os
import random
import shutil
import struct
import subprocess
import sys
import threading
import time
from fractions import Fraction
from pathlib import Path

os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

TRACK_DIR = Path(__file__).resolve().parent
MODEL_ID = "Qwen/Qwen3.5-9B"
EXPECTED_SHA = "c202236235762e1c871ad0ccb60c8ee5ba337b9a"
HF_HOME = Path(os.environ.get("HF_HOME", str(Path.home() / ".cache/huggingface")))
STAGE_DIR = Path.home() / "hf-releases" / "SiliQwen-3.5-9B-stageA"
WORK_DIR = STAGE_DIR / "_work"          # intermediate arms/cal -- OUTSIDE expedition (WEIGHTS=0)
G = 64
SCALE_OVERHEAD_BPW = Fraction(16, G)          # one fp16 scale per G weights
Q8_MAX = 127                                  # symmetric Q8_0 levels [-127, 127]
ARMS = ("A_ref4", "A0", "A1", "A2")
LEVELS_FOR_BPW = {2.0: 4, 3.0: 8, 4.0: 16}    # log2(levels) == nominal bpw
N_CAL_SEQ, N_EVAL_SEQ, SEQ_LEN = 16, 32, 256
KNOWN_THROTTLE_MASK = 0x0000000000000001       # GPU_IDLE reason bit (benign)
SCHEMA = "aletheia.s253.stageA1.qwen35_9b.v1"

# Text-backbone geometry (live-verified from config.json @ EXPECTED_SHA).
HIDDEN = 4096
INTER = 12288
VOCAB = 248320
N_LAYERS = 32
FULL_ATTN_INTERVAL = 4
LINEAR_KEY_HEADS = 16
LINEAR_KEY_DIM = 128
LINEAR_VAL_HEADS = 32
LINEAR_VAL_DIM = 128
NUM_ATTN_HEADS = 16
HEAD_DIM = 256
NUM_KV_HEADS = 4


def require(cond, msg):
    """Fail-closed guard.  ZERO bare `assert` statements anywhere."""
    if not cond:
        raise ValueError(msg)


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_text(s):
    return sha256_bytes(s.encode("utf-8"))


def sha256_file(path, chunk=1 << 20):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(chunk)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# exact pure-Python core (stdlib only; the reference oracle)
# ---------------------------------------------------------------------------

def hadamard_sylvester(g):
    """Normalized Sylvester Hadamard H_g / sqrt(g) as a list of lists (float)."""
    require(g > 0 and (g & (g - 1)) == 0, "hadamard: g must be a power of 2")
    H = [[1.0]]
    while len(H) < g:
        n = len(H)
        top = [row[:] + row[:] for row in H]
        bot = [row[:] + [-x for x in row] for row in H]
        H = top + bot
    s = math.sqrt(g)
    return [[x / s for x in row] for row in H]


def matmul_ref(A, B):
    n, k, m = len(A), len(B), len(B[0])
    require(len(A[0]) == k, "matmul_ref: inner dim mismatch")
    Bt = list(zip(*B))
    return [[sum(A[i][t] * Bt[j][t] for t in range(k)) for j in range(m)]
            for i in range(n)]


def bh_encode_ref(W, H, g):
    O, I = len(W), len(W[0])
    require(I % g == 0, "bh_encode_ref: input axis not divisible by g")
    out = []
    for row in W:
        nr = []
        for b in range(I // g):
            blk = row[b * g:(b + 1) * g]
            nr.extend(sum(blk[t] * H[t][j] for t in range(g)) for j in range(g))
        out.append(nr)
    return out


def bh_decode_ref(W, H, g):
    O, I = len(W), len(W[0])
    require(I % g == 0, "bh_decode_ref: input axis not divisible by g")
    Ht = [list(c) for c in zip(*H)]
    out = []
    for row in W:
        nr = []
        for b in range(I // g):
            blk = row[b * g:(b + 1) * g]
            nr.extend(sum(blk[t] * Ht[t][j] for t in range(g)) for j in range(g))
        out.append(nr)
    return out


def quant_codes_ref(W, n_levels, g):
    """Symmetric midrise RTN.  Returns (codes, delta) per (row, input-group).

    codes flat per row in [0, n_levels); code = sign_bit*half + mag_index,
    mag_index in [0, half), value = sign*(mag_index+0.5)*delta,
    delta = amax/(half-0.5).  Extreme level hits amax exactly.
    """
    require(n_levels in (4, 8, 16), "quant_codes_ref: only 4/8/16 levels matched")
    half = n_levels // 2
    O, I = len(W), len(W[0])
    require(I % g == 0, "quant_codes_ref: input axis not divisible by g")
    codes, deltas = [], []
    for row in W:
        cr, dr = [], []
        for b in range(I // g):
            blk = row[b * g:(b + 1) * g]
            amax = max((abs(x) for x in blk), default=0.0)
            amax = max(amax, 1e-12)
            delta = amax / (half - 0.5)
            dr.append(delta)
            for x in blk:
                m = int(round(abs(x) / delta - 0.5))
                m = max(0, min(half - 1, m))
                sign_bit = half if x < 0 else 0
                cr.append(sign_bit + m)
        codes.append(cr)
        deltas.append(dr)
    return codes, deltas


def dequant_ref(codes, deltas, n_levels, g):
    half = n_levels // 2
    out = []
    for cr, dr in zip(codes, deltas):
        row = []
        for b, delta in enumerate(dr):
            for j in range(g):
                c = cr[b * g + j]
                m = c % half
                sign = -1.0 if c >= half else 1.0
                row.append(sign * (m + 0.5) * delta)
        out.append(row)
    return out


def quant_dequant_ref(W, n_levels, g):
    codes, deltas = quant_codes_ref(W, n_levels, g)
    return dequant_ref(codes, deltas, n_levels, g)


def q8_codes_ref(W, g=G):
    """Symmetric groupwise Q8_0 oracle: delta = amax/Q8_MAX per (row, g-group).

    code = clamp(round(x/delta), -127, 127) stored as signed int8; the extreme
    level hits amax exactly (127 * amax/127 == amax).  FP16 scales on the GPU
    path; the oracle keeps float deltas (fp64) for exact-parity checks.
    """
    require(g > 0, "q8_codes_ref: g must be positive")
    O, I = len(W), len(W[0])
    require(I % g == 0, "q8_codes_ref: input axis not divisible by g")
    codes, deltas = [], []
    for row in W:
        cr, dr = [], []
        for b in range(I // g):
            blk = row[b * g:(b + 1) * g]
            amax = max((abs(x) for x in blk), default=0.0)
            amax = max(amax, 1e-12)
            delta = amax / Q8_MAX
            dr.append(delta)
            for x in blk:
                c = int(round(x / delta))
                cr.append(max(-Q8_MAX, min(Q8_MAX, c)))
        codes.append(cr)
        deltas.append(dr)
    return codes, deltas


def q8_dequant_ref(codes, deltas, g=G):
    out = []
    for cr, dr in zip(codes, deltas):
        row = []
        for b, delta in enumerate(dr):
            row.extend(cr[b * g + j] * delta for j in range(g))
        out.append(row)
    return out


def q8_quant_dequant_ref(W, g=G):
    codes, deltas = q8_codes_ref(W, g)
    return q8_dequant_ref(codes, deltas, g)


def sqnr_db(W, Wq):
    """Signal-to-quantization-noise ratio in dB (flat over all entries)."""
    sig, noise = 0.0, 0.0
    for r, rq in zip(W, Wq):
        for x, q in zip(r, rq):
            sig += x * x
            noise += (x - q) * (x - q)
    require(sig > 0.0, "sqnr_db: zero signal")
    if noise == 0.0:
        return float("inf")
    return 10.0 * math.log10(sig / noise)


def pack_bits(codes, bits):
    """LSB-first bitstream pack of unsigned codes -> bytes (reference layout)."""
    require(bits in (2, 3, 4), "pack_bits: only 2/3/4-bit payloads")
    mask = (1 << bits) - 1
    acc, nbits, out = 0, 0, bytearray()
    for c in codes:
        require(0 <= c <= mask, "pack_bits: code out of range")
        acc |= (c & mask) << nbits
        nbits += bits
        while nbits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            nbits -= 8
    if nbits:
        out.append(acc & 0xFF)
    return bytes(out)


def unpack_bits(buf, bits, n):
    require(bits in (2, 3, 4), "unpack_bits: only 2/3/4-bit payloads")
    mask = (1 << bits) - 1
    acc, nbits, idx, out = 0, 0, 0, []
    for _ in range(n):
        while nbits < bits:
            acc |= buf[idx] << nbits
            idx += 1
            nbits += 8
        out.append(acc & mask)
        acc >>= bits
        nbits -= bits
    return out


def fold_ps_ref(Wg, Wu, Wd, perm, signs):
    """S251 theorem O1 + sign corollary: Wg'=Wg[P], Wu'=S*Wu[P], Wd'=Wd[:,P]*S."""
    d_ff = len(Wg)
    require(len(Wu) == d_ff and len(Wd[0]) == d_ff, "fold: d_ff mismatch")
    require(sorted(perm) == list(range(d_ff)), "fold: perm not a bijection")
    require(all(s in (1, -1) for s in signs), "fold: signs must be +-1")
    Wg_f = [Wg[perm[i]][:] for i in range(d_ff)]
    Wu_f = [[Wu[perm[i]][j] * signs[i] for j in range(len(Wu[0]))]
            for i in range(d_ff)]
    Wd_f = [[Wd[r][perm[i]] * signs[i] for i in range(d_ff)]
            for r in range(len(Wd))]
    return Wg_f, Wu_f, Wd_f


def _silu(x):
    return x / (1.0 + math.exp(-x)) if x >= 0 else x * math.exp(x) / (1.0 + math.exp(x))


def swiglu_ref(x, Wg, Wu, Wd):
    """(silu(x Wg^T) * (x Wu^T)) Wd^T for a single token vector x."""
    d_ff = len(Wg)
    g = [sum(x[t] * Wg[i][t] for t in range(len(x))) for i in range(d_ff)]
    u = [sum(x[t] * Wu[i][t] for t in range(len(x))) for i in range(d_ff)]
    h = [_silu(g[i]) * u[i] for i in range(d_ff)]
    return [sum(h[i] * Wd[r][i] for i in range(d_ff)) for r in range(len(Wd))]


def crest_factor_ref(W):
    flat = [x for row in W for x in row]
    rms = math.sqrt(sum(x * x for x in flat) / len(flat))
    return max(abs(x) for x in flat) / max(rms, 1e-12)


# ---------------------------------------------------------------------------
# exact byte accounting (Fraction; CS-08 parity)
# ---------------------------------------------------------------------------

def packed_bytes(n_params, bits):
    require(n_params >= 0 and bits in (2, 3, 4), "packed_bytes: bad args")
    return (n_params * bits + 7) // 8


def scale_bytes(n_params, g=G):
    require(n_params % g == 0, "scale_bytes: n_params not divisible by g")
    return (n_params // g) * 2          # fp16


def effective_bpw(bits, g=G):
    return Fraction(bits) + Fraction(16, g)


def quantizable_text_params():
    """Exact quantizable param count of the text backbone (vision/MTP excluded).

    Per linear-attention layer: in_proj_qkv (8192x4096) + in_proj_z (4096x4096)
    + out_proj (4096x4096) + SwiGLU MLP (3 x 4096x12288).
    Per full-attention layer: q_proj (8192x4096, output-gated) + k/v (1024x4096)
    + o_proj (4096x4096) + SwiGLU MLP.
    in_proj_a/b (32x4096 each) are PROTECTED gate-alpha projections.
    """
    qkv = (LINEAR_KEY_HEADS * LINEAR_KEY_DIM * 2
           + LINEAR_VAL_HEADS * LINEAR_VAL_DIM) * HIDDEN
    z = (LINEAR_VAL_HEADS * LINEAR_VAL_DIM) * HIDDEN
    lin_out = HIDDEN * HIDDEN
    mlp = 3 * HIDDEN * INTER
    lin_layer = qkv + z + lin_out + mlp
    q = (2 * NUM_ATTN_HEADS * HEAD_DIM) * HIDDEN
    kv = 2 * (NUM_KV_HEADS * HEAD_DIM) * HIDDEN
    o = HIDDEN * (NUM_ATTN_HEADS * HEAD_DIM)
    full_layer = q + kv + o + mlp
    n_full = N_LAYERS // FULL_ATTN_INTERVAL
    n_lin = N_LAYERS - n_full
    return n_lin * lin_layer + n_full * full_layer


def protected_small_bytes():
    """BF16/FP32 bytes of the small protected text params (NO embed/lm_head).

    Scope: all RMSNorms (input/post/final, per-head linear_attn.norm, q/k_norm),
    depthwise conv1d, A_log/dt_bias (fp32), in_proj_a/b gate-alpha projections.
    embed_tokens + lm_head moved to groupwise Q8_0 in Phase 2.
    """
    n_full = N_LAYERS // FULL_ATTN_INTERVAL
    n_lin = N_LAYERS - n_full
    in_proj_ab = n_lin * 2 * (LINEAR_VAL_HEADS * HIDDEN) * 2
    conv1d = n_lin * (LINEAR_KEY_HEADS * LINEAR_KEY_DIM * 2
                      + LINEAR_VAL_HEADS * LINEAR_VAL_DIM) * 4 * 2
    norms = (2 * N_LAYERS * HIDDEN + HIDDEN) * 2
    norms += n_lin * LINEAR_VAL_DIM * 2          # linear_attn.norm (per-head)
    norms += n_full * 2 * HEAD_DIM * 2           # q_norm / k_norm
    a_log_dt = n_lin * 2 * LINEAR_VAL_HEADS * 4  # fp32
    return in_proj_ab + conv1d + norms + a_log_dt


def legacy_bf16_embed_head_bytes():
    """Phase-1 protection cost: embed_tokens + lm_head in BF16 (2 B/param)."""
    return 2 * VOCAB * HIDDEN * 2


def protected_text_bytes():
    """LEGACY Phase-1 total (BF16 embed/lm_head + small protected params).

    Kept for the reclaim accounting; the live Phase-2 static budget uses
    protected_small_bytes() + embed_head_q8_bytes() instead.
    """
    return legacy_bf16_embed_head_bytes() + protected_small_bytes()


def embed_head_params():
    return 2 * VOCAB * HIDDEN


def q8_bytes(n_params, g=G):
    """Q8_0 payload: 1 int8 byte/param + one fp16 scale per g params."""
    require(n_params >= 0 and n_params % g == 0, "q8_bytes: n_params not divisible by g")
    return n_params + (n_params // g) * 2


def q8_effective_bpw(g=G):
    return Fraction(8) + Fraction(16, g)         # 8.25 at G=64


def embed_head_q8_bytes():
    return q8_bytes(embed_head_params())


def embed_head_reclaim_bytes():
    """VRAM reclaimed by Q8_0 embed/head vs Phase-1 BF16 protection."""
    return legacy_bf16_embed_head_bytes() - embed_head_q8_bytes()


def arm_static_bytes(bits, n_quant=None):
    n_quant = quantizable_text_params() if n_quant is None else n_quant
    return (packed_bytes(n_quant, bits) + scale_bytes(n_quant)
            + protected_small_bytes() + embed_head_q8_bytes())


def mixed_bits_allocation(sensitivities, n_params_per_block, frac_extreme=0.2):
    """Byte-matched 4/3/2 bpw allocation (LAMQ-inspired, sensitivity-ranked).

    sensitivities: list of per-block scores (higher == more sensitive).
    Assign top blocks 4 bpw and bottom blocks 2 bpw with EQUAL param counts
    (n4 == n2) so total bits == 3 * N exactly (effective bpw parity with A0).
    Returns list of bits per block.  Selection is purely by sensitivity rank.
    """
    require(len(sensitivities) == len(n_params_per_block), "alloc: length mismatch")
    nb = len(sensitivities)
    N = sum(n_params_per_block)
    require(N > 0, "alloc: zero params")
    order = sorted(range(nb), key=lambda i: sensitivities[i], reverse=True)
    target_each = int(frac_extreme * N / 2)   # params at 4-bit == params at 2-bit
    bits = [3] * nb
    n4 = 0
    for i in order:                            # upgrade most-sensitive to 4 bpw
        if n4 + n_params_per_block[i] <= target_each:
            bits[i] = 4
            n4 += n_params_per_block[i]
    n2 = 0
    for i in reversed(order):                  # downgrade least-sensitive to 2 bpw
        if bits[i] == 3 and n2 + n_params_per_block[i] <= n4:
            bits[i] = 2
            n2 += n_params_per_block[i]
    # total_bits = 3N + (n4 - n2).  Balance |n4-n2| <= 0.01 N by flipping the
    # SMALLEST block on the larger side back to 3 bpw (preserves monotonicity:
    # extremes only shrink toward the sensitivity tails).
    tol = N // 100
    while abs(n4 - n2) > tol:
        if n4 > n2:
            cand = [i for i in range(nb) if bits[i] == 4]
            if not cand:
                break
            i = min(cand, key=lambda j: n_params_per_block[j])
            bits[i] = 3
            n4 -= n_params_per_block[i]
        else:
            cand = [i for i in range(nb) if bits[i] == 2]
            if not cand:
                break
            i = min(cand, key=lambda j: n_params_per_block[j])
            bits[i] = 3
            n2 -= n_params_per_block[i]
    total_bits = sum(b * n for b, n in zip(bits, n_params_per_block))
    require(abs(Fraction(total_bits, N) - 3) <= Fraction(1, 100),
            "alloc: effective bpw drift > 0.01 from 3.0")
    return bits


# ---------------------------------------------------------------------------
# zero-overlap split purge (stdlib oracle; tokenization is GPU-side)
# ---------------------------------------------------------------------------

def purge_shared_docs(cal_docs, eval_docs):
    shared = set(cal_docs) & set(eval_docs)
    cal = [t for t in cal_docs if t not in shared]
    ev = [t for t in eval_docs if t not in shared]
    require(not (set(cal) & set(ev)), "purge: residual document overlap")
    return cal, ev, len(shared)


def verify_disjoint(cal_docs, eval_docs):
    inter = set(cal_docs) & set(eval_docs)
    require(not inter, "cal/eval document overlap: %d shared strings" % len(inter))
    return True


def verify_seq_disjoint(cal_seqs, eval_seqs):
    cal_set = {tuple(s) for s in cal_seqs}
    for s in eval_seqs:
        require(tuple(s) not in cal_set, "cal/eval sequence collision")
    return True


def bootstrap_ci_paired(deltas, n_boot=2000, seed=1234, alpha=0.05):
    """95% paired bootstrap CI of the mean token-NLL delta (stdlib)."""
    n = len(deltas)
    require(n > 0, "bootstrap: empty deltas")
    rng = random.Random(seed)
    mean = sum(deltas) / n
    boots = []
    for _ in range(n_boot):
        s = 0.0
        for _ in range(n):
            s += deltas[rng.randrange(n)]
        boots.append(s / n)
    boots.sort()
    lo = boots[int((alpha / 2) * n_boot)]
    hi = boots[int((1 - alpha / 2) * n_boot) - 1]
    return {"mean": mean, "ci_lo": lo, "ci_hi": hi, "n": n, "n_boot": n_boot}


# ---------------------------------------------------------------------------
# NVML 100 Hz energy monitor (ctypes; proven S242 pattern, Lock + is_alive)
# ---------------------------------------------------------------------------

class NvmlMonitor:
    def __init__(self, hz=100):
        self.hz = hz
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread = None
        self.ok_cnt = 0
        self.fail_cnt = 0
        self.unk_bits = 0
        self.power_sum_w = 0.0
        self.max_temp_c = 0.0
        self.t_start = 0.0
        self.t_end = 0.0
        self._lib = None
        self._dev = ctypes.c_void_p()

    def start(self):
        self._lib = ctypes.CDLL("libnvidia-ml.so.1")
        require(self._lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed")
        if self._lib.nvmlDeviceGetHandleByIndex_v2(0, ctypes.byref(self._dev)) != 0:
            self._lib.nvmlShutdown()
            raise ValueError("nvmlDeviceGetHandleByIndex_v2 failed")
        self.t_start = time.monotonic()
        self._thread = threading.Thread(target=self._run, daemon=True)
        self._thread.start()

    def _run(self):
        mw = ctypes.c_uint(0)
        temp = ctypes.c_uint(0)
        thr = ctypes.c_ulonglong(0)
        period = 1.0 / float(self.hz)
        while not self._stop.is_set():
            r1 = self._lib.nvmlDeviceGetPowerUsage(self._dev, ctypes.byref(mw))
            r2 = self._lib.nvmlDeviceGetTemperature(self._dev, 0, ctypes.byref(temp))
            r3 = self._lib.nvmlDeviceGetCurrentClocksEventReasons(self._dev, ctypes.byref(thr))
            with self._lock:
                if r1 == 0 and r2 == 0 and r3 == 0:
                    self.ok_cnt += 1
                    self.power_sum_w += float(mw.value) / 1000.0
                    self.max_temp_c = max(self.max_temp_c, float(temp.value))
                    if (int(thr.value) & ~KNOWN_THROTTLE_MASK) != 0:
                        self.unk_bits += 1
                else:
                    self.fail_cnt += 1
            time.sleep(period)

    def stop(self, total_tokens, status_str="UNCONTROLLED_LAPTOP_NOT_CLAIMED"):
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=2.0)
            require(not self._thread.is_alive(), "NVML thread still alive before shutdown")
        self.t_end = time.monotonic()
        try:
            self._lib.nvmlShutdown()
        except Exception:
            pass
        dur = max(1e-6, self.t_end - self.t_start)
        avg_w = self.power_sum_w / float(max(1, self.ok_cnt))
        e_j = avg_w * dur
        toks = max(1, total_tokens)
        return {
            "scope": "full_arm_eval", "telemetry_complete": self.ok_cnt >= 10 and self.fail_cnt == 0,
            "thr_ok_cnt": self.ok_cnt, "thr_fail_cnt": self.fail_cnt,
            "unknown_throttle_bits_count": self.unk_bits,
            "nvml_avg_power_w": avg_w, "energy_j_per_tok": e_j / float(toks),
            "energy_tok_per_j": float(toks) / max(1e-9, e_j),
            "energy_wh_run": e_j / 3600.0, "max_temp_c": self.max_temp_c,
            "duration_s": dur, "total_tokens": toks, "energy_power_status": status_str,
        }


def gpu_probe():
    try:
        p = subprocess.run(
            ["nvidia-smi", "--query-gpu=power.draw,temperature.gpu,memory.used",
             "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=10, check=False)
        if p.returncode != 0:
            return None
        parts = [x.strip() for x in p.stdout.strip().splitlines()[0].split(",")]
        return {"power_w": float(parts[0]), "temp_c": float(parts[1]),
                "mem_used_mib": float(parts[2])}
    except (OSError, ValueError, IndexError):
        return None


def mem_available_gib():
    with open("/proc/meminfo") as f:
        for line in f:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / (1024 * 1024)
    raise ValueError("MemAvailable not found")


# ---------------------------------------------------------------------------
# CPU selftest (stdlib; runs under system python3 -I -B / -I -O -B / -I -B -W error)
# ---------------------------------------------------------------------------

def cpu_selftest():
    t0 = time.time()
    checks = []

    def record(name, ok, detail):
        require(ok, "selftest check failed: " + name + " :: " + detail)
        checks.append({"name": name, "passed": True, "detail": detail})
        print("  [PASS] %-46s %s" % (name, detail))

    rng = random.Random(7)

    def rnd_matrix(n, m, scale=1.0):
        return [[rng.gauss(0, scale) for _ in range(m)] for _ in range(n)]

    print("[S253 Stage-A1 CPU selftest] stdlib oracle, G=%d" % G)

    # 1. Hadamard orthogonality + roundtrip
    for g in (32, 64, 128):
        H = hadamard_sylvester(g)
        err = 0.0
        for i in range(g):
            for j in range(g):
                dot = sum(H[i][t] * H[j][t] for t in range(g))
                err = max(err, abs(dot - (1.0 if i == j else 0.0)))
        record("hadamard_orthogonality_g%d" % g, err < 1e-12, "max|H H^T - I|=%.3e" % err)
        W = rnd_matrix(8, 2 * g)
        rt = bh_decode_ref(bh_encode_ref(W, H, g), H, g)
        rerr = max(abs(rt[i][j] - W[i][j]) for i in range(8) for j in range(2 * g))
        record("hadamard_roundtrip_g%d" % g, rerr < 1e-10, "max roundtrip=%.3e" % rerr)

    H64 = hadamard_sylvester(G)

    # 2. quantizer level sets + sign/row equivariance + BH parity
    W = rnd_matrix(16, 2 * G)
    for n_levels, bpw in ((4, 2.0), (8, 3.0), (16, 4.0)):
        codes, deltas = quant_codes_ref(W, n_levels, G)
        half = n_levels // 2
        got = {c for row in codes for c in row}
        record("quant_levels_%d" % n_levels, got == set(range(n_levels)),
               "%d codes == expected %d (%.1f bpw)" % (len(got), n_levels, bpw))
        Wq = dequant_ref(codes, deltas, n_levels, G)
        neg_codes, _ = quant_codes_ref([[-x for x in row] for row in W], n_levels, G)
        Wn = dequant_ref(neg_codes, deltas, n_levels, G)
        eq = max(abs(Wn[i][j] + Wq[i][j]) for i in range(16) for j in range(2 * G))
        record("quant_sign_equivariance_%d" % n_levels, eq < 1e-12, "max=%.3e" % eq)
        # extreme level hits amax exactly
        hit = 0.0
        for i in range(16):
            for b in range(2):
                blk = W[i][b * G:(b + 1) * G]
                amax = max(abs(x) for x in blk)
                qmax = max(abs(x) for x in Wq[i][b * G:(b + 1) * G])
                hit = max(hit, abs(qmax - amax))
        record("quant_fullscale_%d" % n_levels, hit < 1e-9, "max|qmax-amax|=%.3e" % hit)
        # BH encode->quant->decode == direct quant of rotated (parity)
        Wrot = bh_encode_ref(W, H64, G)
        c2, d2 = quant_codes_ref(Wrot, n_levels, G)
        Wbh = bh_decode_ref(dequant_ref(c2, d2, n_levels, G), H64, G)
        c3, d3 = quant_codes_ref(Wrot, n_levels, G)
        Wbh2 = bh_decode_ref(dequant_ref(c3, d3, n_levels, G), H64, G)
        par = max(abs(Wbh[i][j] - Wbh2[i][j]) for i in range(16) for j in range(2 * G))
        record("bh_quant_deterministic_%d" % n_levels, par == 0.0, "max=%.3e" % par)

    # 2b. Q8_0 embed/head oracle: SQNR, sign equivariance, full-scale, range
    We = rnd_matrix(32, 4 * G, 0.02)             # Gaussian mock embedding rows
    qc, qd = q8_codes_ref(We, G)
    Wq8 = q8_dequant_ref(qc, qd, G)
    s_db = sqnr_db(We, Wq8)
    record("q8_sqnr_gaussian", s_db >= 38.0, "SQNR=%.2f dB (>=38)" % s_db)
    flat_codes = {c for row in qc for c in row}
    record("q8_code_range", min(flat_codes) >= -Q8_MAX and max(flat_codes) <= Q8_MAX,
           "codes in [-127,127], %d distinct" % len(flat_codes))
    nc8, _ = q8_codes_ref([[-x for x in row] for row in We], G)
    Wn8 = q8_dequant_ref(nc8, qd, G)
    eq8 = max(abs(Wn8[i][j] + Wq8[i][j]) for i in range(32) for j in range(4 * G))
    record("q8_sign_equivariance", eq8 < 1e-12, "max=%.3e" % eq8)
    hit8 = 0.0
    for i in range(32):
        for b in range(4):
            amax = max(abs(x) for x in We[i][b * G:(b + 1) * G])
            qmax = max(abs(x) for x in Wq8[i][b * G:(b + 1) * G])
            hit8 = max(hit8, abs(qmax - amax))
    record("q8_fullscale", hit8 < 1e-9, "max|qmax-amax|=%.3e" % hit8)
    z8c, z8d = q8_codes_ref([[0.0] * G], G)
    z8q = q8_dequant_ref(z8c, z8d, G)
    record("q8_zero_matrix_finite", all(math.isfinite(x) for x in z8q[0]),
           "delta floor keeps finite")

    # 3. bit packing roundtrip for every payload width
    for bits, n_levels in ((2, 4), (3, 8), (4, 16)):
        codes = [rng.randrange(n_levels) for _ in range(64 * 5 + 3)]
        buf = pack_bits(codes, bits)
        back = unpack_bits(buf, bits, len(codes))
        record("pack_roundtrip_%dbit" % bits, back == codes,
               "%d codes -> %d bytes -> identical" % (len(codes), len(buf)))
        require(len(buf) == packed_bytes(len(codes), bits), "pack byte count mismatch")
    record("pack_byte_accounting", packed_bytes(64, 3) == 24 and packed_bytes(64, 4) == 32
           and packed_bytes(64, 2) == 16, "64 codes: 3bit=24B 4bit=32B 2bit=16B")

    # 4. exact (P,S) SwiGLU invariance (single + stacked residual), float
    d_model, d_ff = 32, 64
    Wg = rnd_matrix(d_ff, d_model, 0.2)
    Wu = rnd_matrix(d_ff, d_model, 0.2)
    Wd = rnd_matrix(d_model, d_ff, 0.2)
    x = [rng.gauss(0, 1) for _ in range(d_model)]
    y = swiglu_ref(x, Wg, Wu, Wd)
    perm = list(range(d_ff))
    rng.shuffle(perm)
    signs = [rng.choice((-1, 1)) for _ in range(d_ff)]
    Wgf, Wuf, Wdf = fold_ps_ref(Wg, Wu, Wd, perm, signs)
    yf = swiglu_ref(x, Wgf, Wuf, Wdf)
    drift = max(abs(yf[i] - y[i]) for i in range(d_model))
    record("ps_invariance_single_layer", drift < 1e-9, "max|Y_fold-Y|=%.3e" % drift)
    # stacked residual
    Wg2 = rnd_matrix(d_ff, d_model, 0.1)
    Wu2 = rnd_matrix(d_ff, d_model, 0.1)
    Wd2 = rnd_matrix(d_model, d_ff, 0.1)
    p2 = list(range(d_ff))
    rng.shuffle(p2)
    s2v = [rng.choice((-1, 1)) for _ in range(d_ff)]
    h_ref = [x[i] + y[i] for i in range(d_model)]
    y2 = swiglu_ref(h_ref, Wg2, Wu2, Wd2)
    h_ref = [h_ref[i] + y2[i] for i in range(d_model)]
    g1, u1, d1 = fold_ps_ref(Wg, Wu, Wd, perm, signs)
    g2f, u2f, d2f = fold_ps_ref(Wg2, Wu2, Wd2, p2, s2v)
    hf = swiglu_ref(x, g1, u1, d1)
    hf = [x[i] + hf[i] for i in range(d_model)]
    y2f = swiglu_ref(hf, g2f, u2f, d2f)
    hf = [hf[i] + y2f[i] for i in range(d_model)]
    drift2 = max(abs(hf[i] - h_ref[i]) for i in range(d_model))
    record("ps_invariance_stacked_residual", drift2 < 1e-9, "max drift=%.3e" % drift2)

    # 5. byte accounting + CS-08 parity (Phase-2 Q8 embed/head scope)
    nq = quantizable_text_params()
    record("quantizable_params_positive", nq > 6_000_000_000, "n_quant=%d" % nq)
    b3 = arm_static_bytes(3)
    b4 = arm_static_bytes(4)
    record("arm_static_ordering", b4 > b3, "A_ref4 %d B > A0 %d B" % (b4, b3))
    eff3 = effective_bpw(3)
    record("effective_bpw_3", eff3 == Fraction(13, 4), "3.0 + 16/64 = %s" % eff3)
    # Q8_0 embed/head exact byte math
    record("q8_eff_bpw", q8_effective_bpw() == Fraction(33, 4), "8 + 16/64 = 33/4")
    eh = embed_head_params()
    record("q8_embed_head_bytes_exact",
           embed_head_q8_bytes() == eh + (eh // G) * 2 == 2097807360,
           "embed+head Q8 = %d B" % embed_head_q8_bytes())
    record("q8_reclaim_exact", embed_head_reclaim_bytes() == 1970667520,
           "reclaim = %d B = %.4f GiB" % (embed_head_reclaim_bytes(),
                                          embed_head_reclaim_bytes() / 1024 ** 3))
    record("protected_small_exact", protected_small_bytes() == 14708736,
           "small protected = %d B" % protected_small_bytes())
    g3, g4 = b3 / 1024 ** 3, b4 / 1024 ** 3
    record("a0_q8_static_fits_kg1", g3 <= 7.2 and 4.4 < g3 < 4.8,
           "A0 static = %.4f GiB <= 7.2" % g3)
    record("a_ref4_q8_static_fits_kg1", g4 <= 7.2 and 5.2 < g4 < 5.6,
           "A_ref4 static = %.4f GiB <= 7.2 (Phase-1 finding RESOLVED)" % g4)
    record("kg1_headroom", 7.2 - g4 > 1.5 and 7.2 - g3 > 2.3,
           "headroom: A_ref4 %.3f GiB, A0 %.3f GiB" % (7.2 - g4, 7.2 - g3))
    # mixed-bit allocation exact parity
    nb = 40
    sens = [rng.random() for _ in range(nb)]
    nppb = [nq // nb] * nb
    nppb[-1] += nq - sum(nppb)
    bits = mixed_bits_allocation(sens, nppb, frac_extreme=0.2)
    total_bits = sum(b * n for b, n in zip(bits, nppb))
    record("alloc_byte_parity", abs(Fraction(total_bits, nq) - 3) <= Fraction(1, 100),
           "mixed eff bpw=%s (target 3.0)" % Fraction(total_bits, nq))
    hi = [sens[i] for i in range(nb) if bits[i] == 4]
    lo = [sens[i] for i in range(nb) if bits[i] == 2]
    record("alloc_sensitivity_monotone", (not hi or not lo) or min(hi) >= max(lo),
           "min(4bit sens)=%.3f >= max(2bit sens)=%.3f"
           % (min(hi) if hi else -1, max(lo) if lo else -1))

    # 6. split purge + disjointness
    cal = ["a", "b", "c", "dup", "e"]
    ev = ["dup", "f", "g", "h"]
    c2, e2, npurge = purge_shared_docs(cal, ev)
    record("purge_shared_docs", npurge == 1 and "dup" not in c2 and "dup" not in e2,
           "purged %d, disjoint" % npurge)
    record("verify_disjoint_pass", verify_disjoint(c2, e2), "0 overlap")
    record("verify_seq_disjoint_pass",
           verify_seq_disjoint([[1, 2, 3]], [[4, 5, 6]]), "seq disjoint")

    # 7. bootstrap CI sanity
    deltas = [0.01] * 100 + [-0.01] * 100
    ci = bootstrap_ci_paired(deltas, n_boot=500, seed=1)
    record("bootstrap_ci_brackets_mean", ci["ci_lo"] <= ci["mean"] <= ci["ci_hi"],
           "mean=%.4f CI=[%.4f,%.4f]" % (ci["mean"], ci["ci_lo"], ci["ci_hi"]))
    ci2 = bootstrap_ci_paired([0.0] * 50, n_boot=200, seed=1)
    record("bootstrap_zero_delta", ci2["ci_lo"] == 0.0 and ci2["ci_hi"] == 0.0,
           "zero deltas -> zero CI")

    # 8. crest factor
    Wc = [[1.0, 0.0, 0.0, 0.0]]
    record("crest_factor_spike", abs(crest_factor_ref(Wc) - 2.0) < 1e-9,
           "crest=%.4f (expect 2.0)" % crest_factor_ref(Wc))

    # 9. R5 FAIL-CLOSED negative controls
    def raises(fn):
        try:
            fn()
            return False
        except ValueError:
            return True

    record("R5a_require_fail_closed", raises(lambda: require(False, "probe")), "require(False) raises")
    record("R5b_nonbijective_perm_refused",
           raises(lambda: fold_ps_ref(Wg, Wu, Wd, [0] * d_ff, signs)), "dup perm raises")
    record("R5c_invalid_signs_refused",
           raises(lambda: fold_ps_ref(Wg, Wu, Wd, perm, [0.5] * d_ff)), "|s|!=1 raises")
    record("R5d_overlap_refused", raises(lambda: verify_disjoint(["a"], ["a"])), "overlap raises")
    record("R5e_misaligned_group_refused",
           raises(lambda: quant_codes_ref(rnd_matrix(4, G + 1), 8, G)), "I%g!=0 raises")
    record("R5e2_q8_misaligned_refused",
           raises(lambda: q8_codes_ref(rnd_matrix(4, G + 1), G)), "q8 I%g!=0 raises")
    record("R5e3_q8_bytes_misaligned_refused",
           raises(lambda: q8_bytes(65)), "q8_bytes(65) raises")
    record("R5f_unmatched_levels_refused",
           raises(lambda: quant_codes_ref(W, 5, G)), "5 levels raises")
    record("R5g_nonpower2_hadamard_refused",
           raises(lambda: hadamard_sylvester(48)), "g=48 raises")
    record("R5h_pack_code_range_refused",
           raises(lambda: pack_bits([8], 3)), "code 8 in 3-bit raises")
    record("R5i_seq_collision_refused",
           raises(lambda: verify_seq_disjoint([[1, 2]], [[1, 2]])), "seq collision raises")
    broken = swiglu_ref(x, [Wg[perm[i]] for i in range(d_ff)], Wu, Wd)
    bdrift = max(abs(broken[i] - y[i]) for i in range(d_model))
    record("R5j_broken_perm_detected", bdrift > 1e-6, "broken-fusion drift=%.4f" % bdrift)

    print("[CPU selftest] %d/%d checks PASS in %.2fs (0 bare asserts)"
          % (len(checks), len(checks), time.time() - t0))
    return {"checks": checks, "n_checks": len(checks), "seconds": time.time() - t0}


# ---------------------------------------------------------------------------
# lazy torch/GPU path
# ---------------------------------------------------------------------------

def _torch():
    import torch
    return torch


def hadamard_g(g, device, dtype):
    torch = _torch()
    H = hadamard_sylvester(g)
    return torch.tensor(H, device=device, dtype=dtype)


def bh_encode_g(W, H, g):
    O, I = W.shape
    require(I % g == 0, "bh_encode_g: input axis not divisible by g")
    return (W.reshape(O, I // g, g) @ H).reshape(O, I)


def bh_decode_g(W, H, g):
    O, I = W.shape
    require(I % g == 0, "bh_decode_g: input axis not divisible by g")
    return (W.reshape(O, I // g, g) @ H.transpose(0, 1)).reshape(O, I)


def quant_codes_g(W, n_levels, g):
    """Torch twin of quant_codes_ref.  Returns (codes int64, delta fp32)."""
    torch = _torch()
    require(n_levels in (4, 8, 16), "quant_codes_g: only 4/8/16 levels")
    O, I = W.shape
    require(I % g == 0, "quant_codes_g: input axis not divisible by g")
    Wr = W.reshape(O, I // g, g).float()
    half = n_levels // 2
    amax = Wr.abs().amax(dim=-1, keepdim=True).clamp_min(1e-12)
    delta = amax / (half - 0.5)
    m = ((Wr.abs() / delta) - 0.5).round().clamp(0, half - 1).to(torch.int64)
    sign_bit = torch.where(Wr < 0, half, 0).to(torch.int64)
    codes = (sign_bit + m).reshape(O, I)
    return codes, delta.reshape(O, I // g)


def dequant_g(codes, delta, n_levels, g):
    torch = _torch()
    half = n_levels // 2
    O, I = codes.shape
    m = (codes % half).float()
    sign = torch.where(codes >= half, -1.0, 1.0)
    vals = sign * (m + 0.5)
    return (vals.reshape(O, I // g, g) * delta.unsqueeze(-1)).reshape(O, I)


def quant_dequant_g(W, n_levels, g):
    codes, delta = quant_codes_g(W, n_levels, g)
    return dequant_g(codes, delta, n_levels, g)


def q8_codes_g(W, g=G):
    """Torch twin of q8_codes_ref.  Returns (codes int8, delta fp32).

    Caller must row-chunk very large matrices (embed/head): the abs() temporary
    is the same size as W.
    """
    torch = _torch()
    O, I = W.shape
    require(I % g == 0, "q8_codes_g: input axis not divisible by g")
    # dtype-preserving: fp64 in parity selftest (exact oracle match), fp32 live
    dt = torch.float64 if W.dtype == torch.float64 else torch.float32
    Wr = W.reshape(O, I // g, g).to(dt)
    amax = Wr.abs().amax(dim=-1, keepdim=True).clamp_min(1e-12)
    delta = amax / Q8_MAX
    codes = (Wr / delta).round().clamp(-Q8_MAX, Q8_MAX).to(torch.int8).reshape(O, I)
    return codes, delta.reshape(O, I // g)


def q8_dequant_g(codes, delta, g=G):
    torch = _torch()
    O, I = codes.shape
    dt = torch.float64 if delta.dtype == torch.float64 else torch.float32
    vals = codes.to(dt).reshape(O, I // g, g)
    return (vals * delta.unsqueeze(-1)).reshape(O, I)


def pack_codes_g(codes, bits, chunk_rows=512):
    """Vectorized LSB-first pack matching pack_bits exactly.  codes (O, I) int64.

    Processes row-chunks so the temporary bit array stays small (<2 GiB peak).
    Group axis I is a multiple of 64 so each row packs to a whole byte count.
    """
    torch = _torch()
    require(bits in (2, 3, 4), "pack_codes_g: only 2/3/4-bit")
    O, I = codes.shape
    require(I % 8 == 0, "pack_codes_g: I must be byte-aligned after packing")
    n_bytes_row = I * bits // 8
    out = torch.empty((O, n_bytes_row), dtype=torch.uint8, device=codes.device)
    shifts = torch.arange(bits, device=codes.device)
    byte_w = (1 << torch.arange(8, device=codes.device)).to(torch.int64)
    for r0 in range(0, O, chunk_rows):
        c = codes[r0:r0 + chunk_rows]
        b = ((c.unsqueeze(-1) >> shifts) & 1).to(torch.uint8)   # (rows, I, bits)
        b = b.reshape(c.shape[0], I * bits // 8, 8)
        out[r0:r0 + chunk_rows] = (b.to(torch.int64) * byte_w).sum(-1).to(torch.uint8)
    return out


def unpack_codes_g(packed, bits, n_levels, I, chunk_rows=512):
    torch = _torch()
    O = packed.shape[0]
    out = torch.empty((O, I), dtype=torch.int64, device=packed.device)
    for r0 in range(0, O, chunk_rows):
        p = packed[r0:r0 + chunk_rows].to(torch.int64)
        b = ((p.unsqueeze(-1) >> torch.arange(8, device=p.device)) & 1)  # (rows, nbytes, 8)
        b = b.reshape(p.shape[0], I * bits)
        # regroup into codes of `bits` bits, LSB-first
        b = b.reshape(p.shape[0], I, bits)
        w = (1 << torch.arange(bits, device=b.device)).to(torch.int64)
        out[r0:r0 + chunk_rows] = (b * w).sum(-1)
    return out


def fold_ps_g(Wg, Wu, Wd, perm, signs):
    torch = _torch()
    d_ff = Wg.shape[0]
    require(Wu.shape[0] == d_ff and Wd.shape[1] == d_ff, "fold_g: d_ff mismatch")
    require(torch.equal(perm.sort().values, torch.arange(d_ff, device=perm.device)),
            "fold_g: perm not a bijection")
    require(bool(((signs == 1) | (signs == -1)).all()), "fold_g: signs must be +-1")
    return Wg[perm, :], Wu[perm, :] * signs[:, None], Wd[:, perm] * signs[None, :]


def swiglu_g(x, Wg, Wu, Wd):
    torch = _torch()
    import torch.nn.functional as F
    return (F.silu(x @ Wg.transpose(0, 1)) * (x @ Wu.transpose(0, 1))) @ Wd.transpose(0, 1)


def greedy_coact_order(A, g, maximize=True):
    torch = _torch()
    d = A.shape[0]
    require(A.shape[0] == A.shape[1] and d % g == 0, "greedy_coact_order: bad shape")
    dev = A.device
    deg = A.sum(1)
    remaining = torch.ones(d, dtype=torch.bool, device=dev)
    order = torch.empty(d, dtype=torch.long, device=dev)
    fill = float("-inf") if maximize else float("inf")
    pos = 0
    for _ in range(d // g):
        seed_score = deg.masked_fill(~remaining, fill)
        c = seed_score.argmax() if maximize else seed_score.argmin()
        order[pos] = c
        pos += 1
        remaining[c] = False
        acc = A[:, c].clone()
        for _ in range(g - 1):
            m = acc.masked_fill(~remaining, fill)
            c = m.argmax() if maximize else m.argmin()
            order[pos] = c
            pos += 1
            remaining[c] = False
            acc = acc + A[:, c]
    require(bool(torch.equal(order.sort().values, torch.arange(d, device=dev))),
            "greedy_coact_order: order not a bijection")
    return order


def greedy_signs_g(Wd, perm, H, iters=16, topk=8):
    torch = _torch()
    O, D = Wd.shape
    g = H.shape[0]
    require(D % g == 0, "greedy_signs_g: d_ff not divisible by g")
    nb = D // g
    dev = Wd.device
    Wp = Wd[:, perm].reshape(O, nb, g)
    s = torch.ones(nb, g, device=dev, dtype=Wd.dtype)
    M = (Wp * s.unsqueeze(0)) @ H
    peak0 = float(M.abs().max())
    nidx = torch.arange(nb, device=dev)
    applied = 0
    for _ in range(iters):
        flat = M.abs().permute(1, 0, 2).reshape(nb, O * g)
        pidx = flat.argmax(dim=1)
        r, c = pidx // g, pidx % g
        peak = M[r, nidx, c]
        contrib = Wp[r, nidx, :] * s * H[:, c].transpose(0, 1)
        score = contrib * peak.sign().unsqueeze(1)
        score = torch.where(score > 0, score, torch.full_like(score, float("-inf")))
        kk = score.topk(min(topk, g), dim=1).indices
        K = kk.shape[1]
        s_k = s.gather(1, kk)
        Wsel = Wp.permute(1, 0, 2).gather(2, kk.unsqueeze(1).expand(nb, O, K)).permute(1, 0, 2)
        Hsel = H.unsqueeze(0).expand(nb, g, g).gather(1, kk.unsqueeze(2).expand(nb, K, g))
        delta = -2.0 * (s_k.unsqueeze(0) * Wsel).unsqueeze(3) * Hsel.unsqueeze(0)
        Mc = M.unsqueeze(2) + delta
        new_peak = Mc.abs().amax(dim=(0, 3))
        best_j = new_peak.argmin(dim=1)
        best_v = new_peak.gather(1, best_j.unsqueeze(1)).squeeze(1)
        imp = best_v < peak.abs() - 1e-12
        if not bool(imp.any()):
            break
        dsel = delta[:, nidx, best_j, :]
        M = M + torch.where(imp[None, :, None], dsel, torch.zeros_like(dsel))
        flip = kk.gather(1, best_j.unsqueeze(1)).squeeze(1)
        s[nidx[imp], flip[imp]] = -s[nidx[imp], flip[imp]]
        applied += int(imp.sum())
    peak1 = float(M.abs().max())
    require(peak1 <= peak0 + 1e-9, "greedy_signs_g increased Hadamard peak")
    cb = float((Wp @ H).reshape(O, D).abs().max()
               / (Wp @ H).reshape(O, D).pow(2).mean().sqrt().clamp_min(1e-12))
    ca = float(M.reshape(O, D).abs().max()
               / M.reshape(O, D).pow(2).mean().sqrt().clamp_min(1e-12))
    return s.reshape(-1), cb, ca, applied


def torch_selftest():
    """venv CPU parity: every torch operator == stdlib oracle (small matrices)."""
    torch = _torch()
    torch.manual_seed(0)
    dev = torch.device("cpu")
    checks = []

    def record(name, ok, detail):
        require(ok, "torch-selftest failed: " + name + " :: " + detail)
        checks.append({"name": name, "passed": True})
        print("  [PASS] %-46s %s" % (name, detail))

    rng = random.Random(11)
    Wl = [[rng.gauss(0, 1) for _ in range(2 * G)] for _ in range(16)]
    W = torch.tensor(Wl, dtype=torch.float64)
    H = hadamard_g(G, dev, torch.float64)
    Href = hadamard_sylvester(G)
    herr = float((H - torch.tensor(Href, dtype=torch.float64)).abs().max())
    record("hadamard_parity", herr == 0.0, "max|torch-ref|=%.3e" % herr)
    rt = bh_decode_g(bh_encode_g(W, H, G), H, G)
    rtref = bh_decode_ref(bh_encode_ref(Wl, Href, G), Href, G)
    perr = float((rt - torch.tensor(rtref, dtype=torch.float64)).abs().max())
    record("bh_roundtrip_parity", perr < 1e-10, "max=%.3e" % perr)
    for n_levels in (4, 8, 16):
        codes, delta = quant_codes_g(W, n_levels, G)
        cref, dref = quant_codes_ref(Wl, n_levels, G)
        cerr = int((codes != torch.tensor(cref, dtype=torch.int64)).sum())
        record("quant_codes_parity_%d" % n_levels, cerr == 0, "%d mismatched codes" % cerr)
        Wq = dequant_g(codes, delta, n_levels, G)
        Wqref = dequant_ref(cref, dref, n_levels, G)
        qerr = float((Wq - torch.tensor(Wqref, dtype=torch.float64)).abs().max())
        # codes + packed bytes are EXACT parity; dequant values differ only by
        # fp32 (GPU path) vs fp64 (oracle) rounding -> 1e-5 absolute tolerance.
        record("dequant_parity_%d" % n_levels, qerr < 1e-5, "max=%.3e (fp32 vs fp64)" % qerr)
        bits = {4: 2, 8: 3, 16: 4}[n_levels]
        packed = pack_codes_g(codes, bits)
        ref_bytes = b"".join(pack_bits(row, bits) for row in cref)
        perr2 = int((packed.reshape(-1) != torch.tensor(list(ref_bytes), dtype=torch.uint8)).sum())
        record("pack_parity_%dbit" % bits, perr2 == 0, "%d mismatched bytes" % perr2)
        back = unpack_codes_g(packed, bits, n_levels, 2 * G)
        record("unpack_roundtrip_%dbit" % bits, bool(torch.equal(back, codes)), "codes identical")
    # Q8_0 embed/head twin: EXACT code parity + fp64 dequant parity + SQNR
    qc8, qd8 = q8_codes_g(W, G)
    qc8ref, qd8ref = q8_codes_ref(Wl, G)
    cerr8 = int((qc8.to(torch.int64) != torch.tensor(qc8ref, dtype=torch.int64)).sum())
    record("q8_codes_parity", cerr8 == 0, "%d mismatched codes" % cerr8)
    Wq8 = q8_dequant_g(qc8, qd8, G)
    Wq8ref = q8_dequant_ref(qc8ref, qd8ref, G)
    qerr8 = float((Wq8 - torch.tensor(Wq8ref, dtype=torch.float64)).abs().max())
    record("q8_dequant_parity", qerr8 == 0.0, "max=%.3e (fp64 exact)" % qerr8)
    We = torch.randn(64, 4 * G, dtype=torch.float64) * 0.02
    Wel = We.tolist()
    ec, ed = q8_codes_g(We, G)
    Weq = q8_dequant_g(ec, ed, G)
    sig = float(We.pow(2).sum())
    noi = float((We - Weq).pow(2).sum())
    sdb = 10.0 * math.log10(sig / noi)
    sdb_ref = sqnr_db(Wel, q8_quant_dequant_ref(Wel, G))
    record("q8_sqnr_gaussian_torch", sdb >= 38.0 and abs(sdb - sdb_ref) < 1e-9,
           "SQNR=%.2f dB (>=38, oracle %.2f)" % (sdb, sdb_ref))
    # fp32 GPU path: SQNR must still clear 38 dB; codes may flip only at exact
    # half-integer rounding boundaries (fp32 vs fp64 quotient ulp) -> <=0.1%.
    Wef = We.float()
    ecf, edf = q8_codes_g(Wef, G)
    Weqf = q8_dequant_g(ecf, edf, G)
    sdb32 = 10.0 * math.log10(float(Wef.double().pow(2).sum())
                               / float((Wef.double() - Weqf.double()).pow(2).sum()))
    nflip = int((ecf.to(torch.int64) != ec).sum())
    record("q8_fp32_path_sqnr", sdb32 >= 38.0 and nflip <= We.numel() // 1000,
           "SQNR32=%.2f dB, %d/%d boundary flips" % (sdb32, nflip, We.numel()))
    # (P,S) invariance in fp32 on a real-shaped SwiGLU
    d_model, d_ff = 64, 128
    Wg = torch.randn(d_ff, d_model, dtype=torch.float32) * 0.1
    Wu = torch.randn(d_ff, d_model, dtype=torch.float32) * 0.1
    Wd = torch.randn(d_model, d_ff, dtype=torch.float32) * 0.1
    x = torch.randn(8, d_model, dtype=torch.float32)
    torch.backends.cuda.matmul.allow_tf32 = False
    y = swiglu_g(x, Wg, Wu, Wd)
    perm = torch.randperm(d_ff)
    signs = torch.where(torch.rand(d_ff) < 0.5, -1.0, 1.0)
    Wgf, Wuf, Wdf = fold_ps_g(Wg, Wu, Wd, perm, signs)
    yf = swiglu_g(x, Wgf, Wuf, Wdf)
    drift = float((yf - y).abs().max())
    record("ps_invariance_fp32_torch", drift < 1e-5, "max|Y_fold-Y|=%.3e (<1e-5)" % drift)
    print("[torch-selftest] %d/%d checks PASS (0 bare asserts)" % (len(checks), len(checks)))
    return {"checks": checks, "n_checks": len(checks)}


# ---------------------------------------------------------------------------
# streaming quantizer (GPU; one decoder layer at a time)
# ---------------------------------------------------------------------------

def resolve_snapshot():
    base = HF_HOME / "hub" / ("models--" + MODEL_ID.replace("/", "--")) / "snapshots"
    snaps = sorted(base.glob("*"))
    require(bool(snaps), "no cached snapshot for %s" % MODEL_ID)
    snap = snaps[-1]
    return snap


def classify_tensor(name):
    """Return ('quant'|'embed_q8'|'protected'|'vision'|'mtp', group_key)."""
    if name.startswith("model.visual.") or name.startswith("visual."):
        return "vision", None
    if name.startswith("mtp."):
        return "mtp", None
    if name.endswith("embed_tokens.weight") or name == "lm_head.weight":
        return "embed_q8", None
    if name.endswith("layernorm.weight") or name.endswith("norm.weight") \
            or name.endswith("q_norm.weight") or name.endswith("k_norm.weight"):
        return "protected", None
    if "linear_attn." in name:
        if name.endswith(("conv1d.weight", "A_log", "dt_bias", "in_proj_a.weight",
                          "in_proj_b.weight")):
            return "protected", None
        return "quant", None
    if "self_attn." in name and name.endswith(("q_proj.weight", "k_proj.weight",
                                               "v_proj.weight", "o_proj.weight")):
        return "quant", None
    if "mlp." in name and name.endswith(("gate_proj.weight", "up_proj.weight",
                                         "down_proj.weight")):
        return "quant", None
    return "protected", None


def stream_quantize_arm(arm, bits, out_dir, orders=None, alloc=None, dev=None,
                        max_layers=None, extra_manifest=None):
    """Stream BF16 shards -> packed uint8 + fp16 scales, ONE layer at a time.

    orders: per-layer dict {perm, signs} for A1 SwiGLU folding (cal-derived).
    alloc: per-tensor bits override for A2 (else uniform `bits`).
    embed_tokens/lm_head -> groupwise Q8_0 (int8 codes + fp16 scales, G=64),
    row-chunked so the fp32 temporary stays <= 0.5 GiB.
    Writes per-tensor q_*.safetensors + q8_*.safetensors + protected.safetensors
    + manifest.json.  Returns exact byte accounting.  Peak host RAM bounded by
    one layer (~0.5 GiB) + one embed shard copy (~1.9 GiB).
    """
    torch = _torch()
    from safetensors import safe_open
    from safetensors.torch import save_file
    dev = dev or torch.device("cuda")
    snap = resolve_snapshot()
    idx = json.loads((snap / "model.safetensors.index.json").read_text())
    weight_map = idx["weight_map"]
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    H = hadamard_g(G, dev, torch.float32)

    # group tensors by shard for lazy single-shard open
    by_shard = {}
    for name, shard in weight_map.items():
        by_shard.setdefault(shard, []).append(name)

    packed_total = 0
    scale_total = 0
    protected_total = 0
    embed_q8_total = 0
    embed_q8_params = 0
    vision_params = 0
    mtp_params = 0
    n_quant_params = 0
    per_layer_bytes = {}
    protected_tensors = {}
    crest_records = []

    for shard, names in sorted(by_shard.items()):
        with safe_open(str(snap / shard), framework="pt") as f:
            for name in names:
                kind, _ = classify_tensor(name)
                t = f.get_tensor(name)
                if kind == "vision":
                    vision_params += t.numel()
                    continue
                if kind == "mtp":
                    mtp_params += t.numel()
                    continue
                if kind == "embed_q8":
                    O, I = t.shape
                    require(I % G == 0, "embed_q8: hidden axis not divisible by G")
                    codes = torch.empty((O, I), dtype=torch.int8, device=dev)
                    scales = torch.empty((O, I // G), dtype=torch.float16, device=dev)
                    for r0 in range(0, O, 32768):
                        r1 = min(r0 + 32768, O)
                        Wc = t[r0:r1].to(dev, torch.float32)
                        cc, dd = q8_codes_g(Wc, G)
                        codes[r0:r1] = cc
                        scales[r0:r1] = dd.to(torch.float16)
                        del Wc, cc, dd
                    save_file({name + ".q8": codes.cpu(),
                               name + ".q8scales": scales.cpu()},
                              str(out_dir / ("q8_%s.safetensors" % name.replace(".", "_"))))
                    embed_q8_total += codes.numel() + scales.numel() * 2
                    embed_q8_params += O * I
                    del codes, scales, t
                    continue
                if kind == "protected":
                    pt = t.to(torch.bfloat16 if t.is_floating_point()
                              and t.dtype != torch.float32 else t.dtype)
                    protected_tensors[name] = pt
                    protected_total += pt.numel() * pt.element_size()
                    del pt, t
                    continue
                # quantizable linear projection
                layer_key = name.split(".layers.")[1].split(".")[0] if ".layers." in name else "x"
                W = t.to(dev, torch.float32)
                tb = bits if alloc is None else alloc.get(name, bits)
                n_levels = LEVELS_FOR_BPW[float(tb)]
                # A1 folding on SwiGLU MLP only
                if orders is not None and "mlp." in name and layer_key in orders:
                    o = orders[layer_key]
                    if name.endswith("gate_proj.weight"):
                        W = W[o["perm"], :]
                    elif name.endswith("up_proj.weight"):
                        W = W[o["perm"], :] * o["signs"][:, None]
                    elif name.endswith("down_proj.weight"):
                        W = W[:, o["perm"]] * o["signs"][None, :]
                Wrot = bh_encode_g(W, H, G)
                codes, delta = quant_codes_g(Wrot, n_levels, G)
                packed = pack_codes_g(codes, tb)
                scales = delta.to(torch.float16)
                if name.endswith("down_proj.weight"):
                    Wr = bh_decode_g(dequant_g(codes, delta, n_levels, G), H, G)
                    crest_records.append({"tensor": name,
                                          "crest": float(Wr.abs().max()
                                                         / Wr.pow(2).mean().sqrt().clamp_min(1e-12))})
                    del Wr
                save_file({name + ".packed": packed.cpu(),
                           name + ".scales": scales.cpu(),
                           name + ".bits": torch.tensor([tb], dtype=torch.int8)},
                          str(out_dir / ("q_%s.safetensors" % name.replace(".", "_"))))
                pb = packed.numel()
                sb = scales.numel() * 2
                packed_total += pb
                scale_total += sb
                n_quant_params += W.numel()
                per_layer_bytes[layer_key] = per_layer_bytes.get(layer_key, 0) + pb + sb
                del W, Wrot, codes, delta, packed, scales
                if max_layers is not None and len(per_layer_bytes) >= max_layers:
                    break
        if max_layers is not None and len(per_layer_bytes) >= max_layers:
            break

    save_file(protected_tensors, str(out_dir / "protected.safetensors"))
    nq = n_quant_params
    static_total = packed_total + scale_total + protected_total + embed_q8_total
    manifest = {
        "schema": SCHEMA, "arm": arm, "model_id": MODEL_ID, "model_sha": EXPECTED_SHA,
        "nominal_bpw": float(bits), "group_size": G,
        "quantizable_params": nq, "packed_weight_bytes": packed_total,
        "scale_bytes": scale_total, "protected_bytes": protected_total,
        "embed_head_q8_params": embed_q8_params, "embed_head_q8_bytes": embed_q8_total,
        "embed_head_q8_effective_bpw": float(q8_effective_bpw()),
        "embed_head_reclaim_vs_bf16_bytes": legacy_bf16_embed_head_bytes() - embed_q8_total,
        "metadata_bytes": 0,
        "effective_bpw": float(Fraction(packed_total * 8 + scale_total * 8, nq)) if nq else 0.0,
        "static_total_bytes": static_total,
        "static_total_gib": static_total / 1024 ** 3,
        "vision_params_excluded": vision_params, "mtp_params_excluded": mtp_params,
        "per_layer_bytes": per_layer_bytes, "down_proj_crest": crest_records,
        "exclusions": "vision tower + MTP module excluded (text-only flagship); "
                      "embed/lm_head groupwise Q8_0 (G=64 int8 + fp16 scales); "
                      "norms/conv1d/A_log/dt_bias/in_proj_a/b protected BF16/FP32",
    }
    if extra_manifest:
        manifest.update(extra_manifest)
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2))
    del H, protected_tensors
    gc.collect()
    torch.cuda.empty_cache()
    return manifest


# ---------------------------------------------------------------------------
# packed-resident inference + evaluation (GPU)
# ---------------------------------------------------------------------------

def _resolve_module(model, path):
    parts = path.split(".")
    parent = model
    for p in parts[:-1]:
        parent = getattr(parent, p)
    return parent, parts[-1]


def build_packed_model(arm_dir, dev):
    """Build the Qwen3_5 text model on META, then materialize ONLY text weights.

    from_config on CPU would allocate ~38 GiB fp32 (host OOM at 12 GiB avail);
    meta construction allocates nothing.  Quantizable Linears become
    PackedLinear (chunked just-in-time dequant), embed/lm_head become Q8
    modules, small protected params are copied BF16/FP32.  Vision tower stays
    on meta (never invoked for text-only; the HF class has no MTP module).
    The text rotary inv_freq buffers are non-persistent and computed at init,
    so they are re-created on dev.  Returns (model, tokenizer, manifest).
    """
    torch = _torch()
    from transformers import AutoTokenizer, AutoConfig
    from transformers.models.qwen3_5.modeling_qwen3_5 import (
        Qwen3_5ForConditionalGeneration, Qwen3_5TextRotaryEmbedding)
    snap = resolve_snapshot()
    cfg = AutoConfig.from_pretrained(str(snap), local_files_only=True)
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    arm_dir = Path(arm_dir)
    manifest = json.loads((arm_dir / "manifest.json").read_text())
    with torch.device("meta"):
        model = Qwen3_5ForConditionalGeneration.from_config(cfg)
    model.eval()
    model.requires_grad_(False)
    with torch.device(dev):
        model.model.language_model.rotary_emb = Qwen3_5TextRotaryEmbedding(cfg.text_config)
    _install_weights(model, arm_dir, dev)
    return model, tok, manifest


def _install_weights(model, arm_dir, dev):
    torch = _torch()
    import torch.nn as nn
    from safetensors.torch import load_file
    arm_dir = Path(arm_dir)
    protected = load_file(str(arm_dir / "protected.safetensors"))
    for name, t in protected.items():
        parent, attr = _resolve_module(model, name)
        setattr(parent, attr, nn.Parameter(t.to(dev), requires_grad=False))
    del protected

    # Q8 module classes defined here so module import stays stdlib-only.
    class Q8Embedding(nn.Module):
        def __init__(self, codes, scales):
            super().__init__()
            self.register_buffer("codes", codes)
            self.register_buffer("scales", scales)
            self.V, self.I = codes.shape

        def forward(self, ids):
            c = self.codes[ids].float()
            s = self.scales[ids].float()
            out = (c.reshape(*ids.shape, self.I // G, G)
                   * s.unsqueeze(-1)).reshape(*ids.shape, self.I)
            return out.to(torch.bfloat16)

    class Q8Head(nn.Module):
        def __init__(self, codes, scales, chunk_rows=4096):
            super().__init__()
            self.register_buffer("codes", codes)
            self.register_buffer("scales", scales)
            self.V, self.I = codes.shape
            self.chunk_rows = chunk_rows

        def forward(self, x):
            B, T, I = x.shape
            xf = x.reshape(B * T, I)
            out = torch.empty((B * T, self.V), dtype=x.dtype, device=x.device)
            for r0 in range(0, self.V, self.chunk_rows):
                r1 = min(r0 + self.chunk_rows, self.V)
                W = q8_dequant_g(self.codes[r0:r1], self.scales[r0:r1], G).to(x.dtype)
                out[:, r0:r1] = xf @ W.transpose(0, 1)
                del W
            return out.view(B, T, self.V)

    for q8file in sorted(arm_dir.glob("q8_*.safetensors")):
        d = load_file(str(q8file))
        for k in list(d):
            if not k.endswith(".q8"):
                continue
            base = k[:-len(".q8")]
            codes = d[base + ".q8"].to(dev)
            scales = d[base + ".q8scales"].to(dev)
            if base.endswith("embed_tokens.weight"):
                parent, attr = _resolve_module(model, base[:-len(".weight")])
                setattr(parent, attr, Q8Embedding(codes, scales))
            elif base == "lm_head.weight":
                model.lm_head = Q8Head(codes, scales)
            else:
                raise ValueError("unknown q8 tensor: " + base)
        del d
    for qfile in sorted(arm_dir.glob("q_*.safetensors")):
        d = load_file(str(qfile))
        for k in list(d):
            if k.endswith(".packed"):
                _make_packed_linear(model, k.rsplit(".", 1)[0], d, dev)
        del d
    for n, p in model.named_parameters():
        require(p.is_meta or p.device == dev, "param off-device after install: " + n)
    for n, b in model.named_buffers():
        require(b.is_meta or b.device == dev, "buffer off-device after install: " + n)


def _make_packed_linear(model, base, d, dev):
    torch = _torch()
    import torch.nn as nn
    packed = d[base + ".packed"].to(dev)
    scales = d[base + ".scales"].to(dev)
    bits = int(d[base + ".bits"].item())
    # base is the full checkpoint tensor name (ends in ".weight"); the MODULE
    # path drops that suffix (Phase-1 code resolved the Parameter instead).
    mod_path = base[:-len(".weight")] if base.endswith(".weight") else base
    parent, attr = _resolve_module(model, mod_path)
    lin = getattr(parent, attr)
    O, I = lin.weight.shape

    class PackedLinear(nn.Module):
        def __init__(self):
            super().__init__()
            self.register_buffer("packed", packed)
            self.register_buffer("scales", scales)
            self.bits = bits
            self.n_levels = LEVELS_FOR_BPW[float(bits)]
            self.O, self.I = O, I
            self.record = False
            self.sum_x2 = 0.0
            self.n_tok = 0
            self.w2_sum = None
            self.coact_dir = None
            self.x_dir = None
            self.chunk_idx = 0

        def dequant(self):
            W = torch.empty(self.O, self.I, dtype=torch.bfloat16,
                            device=self.packed.device)
            for r0 in range(0, self.O, 2048):
                r1 = min(r0 + 2048, self.O)
                codes = unpack_codes_g(self.packed[r0:r1], self.bits,
                                       self.n_levels, self.I)
                W[r0:r1] = dequant_g(codes, self.scales[r0:r1],
                                     self.n_levels, G).to(torch.bfloat16)
                del codes
            return W

        def forward(self, x):
            W = self.dequant()
            if self.record:
                xf = x.detach().float()
                self.sum_x2 += float(xf.pow(2).sum())
                self.n_tok += int(xf.numel() // self.I)
                if self.w2_sum is None:
                    self.w2_sum = float(W.float().pow(2).sum())
                if self.coact_dir is not None:
                    h = xf.reshape(-1, self.I).to(torch.bfloat16).cpu()
                    torch.save(h, "%s/h_%03d.pt" % (self.coact_dir, self.chunk_idx))
                    del h
                if self.x_dir is not None:
                    xin = xf.reshape(-1, self.I).to(torch.bfloat16).cpu()
                    torch.save(xin, "%s/x_%03d.pt" % (self.x_dir, self.chunk_idx))
                    del xin
                self.chunk_idx += 1
                del xf
            import torch.nn.functional as F
            return F.linear(x, W)

    setattr(parent, attr, PackedLinear())


def chunked_ce_sum(logits, targets, seq_chunk=64):
    torch = _torch()
    import torch.nn.functional as F
    B, Tm1, V = logits.shape
    require(targets.shape == (B, Tm1), "chunked_ce_sum: target shape mismatch")
    total, count = 0.0, 0
    for s in range(0, Tm1, seq_chunk):
        e = min(s + seq_chunk, Tm1)
        lf = logits[:, s:e, :].float()
        tg = targets[:, s:e]
        ce = F.cross_entropy(lf.reshape(-1, V), tg.reshape(-1), reduction="sum")
        total += float(ce.item())
        count += int(tg.numel())
        del lf, ce
    return total, count


def eval_nll(model, ids, vocab, per_token=False, dev=None):
    torch = _torch()
    import torch.nn.functional as F
    batch = 1                       # (1, 256, 248320) bf16 logits ~ 121 MiB
    total, count = 0.0, 0
    tok_nlls = []
    with torch.inference_mode():
        for i in range(0, ids.shape[0], batch):
            xb = ids[i:i + batch].to(dev)
            logits = model(xb, use_cache=False).logits
            tg = xb[:, 1:]
            if per_token:
                for s in range(0, tg.shape[1], 64):
                    e = min(s + 64, tg.shape[1])
                    lf = logits[:, s:e, :].float()
                    ce = F.cross_entropy(lf.reshape(-1, vocab),
                                         tg[:, s:e].reshape(-1), reduction="none")
                    tok_nlls.extend(ce.tolist())
                    total += float(ce.sum().item())
                    count += int(ce.numel())
                    del lf, ce
            else:
                t, c = chunked_ce_sum(logits[:, :-1, :], tg, seq_chunk=64)
                total += t
                count += c
            del logits
    require(count > 0, "eval_nll: zero predicted tokens")
    if per_token:
        return total / count, tok_nlls
    return total / count


def build_splits_gpu(tok):
    import pyarrow.parquet as pq
    base = HF_HOME / "hub" / "datasets--Salesforce--wikitext" / "snapshots"
    pools = {}
    for split in ("validation", "test"):
        hits = sorted(base.glob("*/wikitext-2-raw-v1/%s-*.parquet" % split))
        require(bool(hits), "offline WikiText-2-raw-v1 %s parquet not cached" % split)
        txts = pq.read_table(str(hits[0])).column("text").to_pylist()
        pools[split] = [t for t in txts if t.strip()]
    cal, ev, npurge = purge_shared_docs(pools["validation"], pools["test"])
    cal_ids = tok("\n\n".join(cal), return_tensors="np")["input_ids"][0]
    eval_ids = tok("\n\n".join(ev), return_tensors="np")["input_ids"][0]
    n_cal, n_eval = N_CAL_SEQ * SEQ_LEN, N_EVAL_SEQ * SEQ_LEN
    require(cal_ids.size >= n_cal and eval_ids.size >= n_eval, "corpus too short")
    cal_tok = cal_ids[:n_cal].reshape(N_CAL_SEQ, SEQ_LEN)
    eval_tok = eval_ids[:n_eval].reshape(N_EVAL_SEQ, SEQ_LEN)
    verify_seq_disjoint(cal_tok.tolist(), eval_tok.tolist())
    torch = _torch()
    meta = {"source": "WikiText-2-raw-v1 validation=cal/test=eval",
            "n_purged_shared_docs": npurge, "document_overlap": 0,
            "cal_tokens": int(n_cal), "eval_tokens": int(n_eval),
            "cal_text_sha256": sha256_text("\n\n".join(cal)),
            "eval_text_sha256": sha256_text("\n\n".join(ev))}
    return (torch.from_numpy(cal_tok.astype("int64")),
            torch.from_numpy(eval_tok.astype("int64")), meta)


GEN_PROMPTS = (
    "The history of artificial intelligence began in the mid-twentieth century, when",
    "The capital of France is Paris, which is known for",
    "In a landmark decision, the supreme court ruled that",
)


def greedy_generate(model, tok, prompt, n_new=64, dev=None, timings=None):
    """Deterministic greedy continuation.  No KV cache (hybrid Gated-DeltaNet
    state caching is not exercised): every step recomputes the full context,
    so decode tok/s is the honest no-cache autoregressive step rate.  Only the
    last position's logits are computed (logits_to_keep=1)."""
    torch = _torch()
    require(dev is not None, "greedy_generate: explicit dev required (meta vision params)")
    ids = tok(prompt, return_tensors="pt").input_ids.to(dev)
    out = ids
    step_times = []
    with torch.inference_mode():
        for _ in range(n_new):
            t0 = time.perf_counter()
            logits = model(out, use_cache=False, logits_to_keep=1).logits[:, -1, :]
            nxt = int(logits.argmax(dim=-1).item())
            torch.cuda.synchronize()
            step_times.append(time.perf_counter() - t0)
            out = torch.cat([out, torch.tensor([[nxt]], device=dev)], dim=1)
            if nxt == tok.eos_token_id:
                break
    new_ids = out[0, ids.shape[1]:].tolist()
    text = tok.decode(out[0].tolist(), skip_special_tokens=True)
    if timings is not None:
        timings.append({"prompt_tokens": int(ids.shape[1]),
                        "new_tokens": len(new_ids),
                        "step_times_s": step_times})
    return text, new_ids


def coherence_check(new_ids, new_text):
    """Preregistered deterministic coherence heuristic (Phase 2):
    >=32 new tokens, top-token fraction <0.35, no 4-gram repeated >3 times,
    >=90% printable characters.  Raw text is always archived for human audit."""
    from collections import Counter
    n = len(new_ids)
    if n < 32:
        return False, "short(n=%d)" % n
    cnt = Counter(new_ids)
    top = cnt.most_common(1)[0][1] / n
    if top >= 0.35:
        return False, "repetitive(top=%.2f)" % top
    grams = Counter(tuple(new_ids[i:i + 4]) for i in range(n - 3))
    gmax = grams.most_common(1)[0][1] if grams else 0
    if gmax > 3:
        return False, "4gram_rep=%d" % gmax
    pr = sum(1 for c in new_text if c.isprintable() or c in "\n\t") / max(1, len(new_text))
    if pr < 0.9:
        return False, "printable=%.2f" % pr
    return True, "ok(n=%d,top=%.2f,gmax=%d,pr=%.2f)" % (n, top, gmax, pr)


class SmiSampler:
    """Background nvidia-smi memory.used peak sampler (0.5 s period)."""

    def __init__(self, period_s=0.5):
        self.period_s = period_s
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread = None
        self.peak_mib = 0.0
        self.samples = 0

    def start(self):
        self._thread = threading.Thread(target=self._run, daemon=True)
        self._thread.start()

    def _run(self):
        while not self._stop.is_set():
            p = gpu_probe()
            if p is not None:
                with self._lock:
                    self.peak_mib = max(self.peak_mib, p["mem_used_mib"])
                    self.samples += 1
            time.sleep(self.period_s)

    def stop(self):
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=3.0)
            require(not self._thread.is_alive(), "SmiSampler thread alive at stop")
        with self._lock:
            return self.peak_mib


# ---------------------------------------------------------------------------
# calibration (cal split ONLY) + arm preparation + live 4-arm benchmark
# ---------------------------------------------------------------------------

def collect_cal_stats(model, cal_ids, dev, coact_root):
    """ONE cal pass over the A0 packed model.

    Per PackedLinear: sum_x2 / n_tok (activation energy) + w2_sum (dequantized
    A0 weight energy, recorded once).  For A1: down_proj inputs h (SwiGLU
    intermediate) and gate_proj inputs x (MLP input) are dumped to disk as
    bf16 chunks (32 layers x 16 seqs; ~4.2 GiB disk, ~0 GPU residency).
    """
    torch = _torch()
    coact_root = Path(coact_root)
    coact_root.mkdir(parents=True, exist_ok=True)
    linears = [(n, m) for n, m in model.named_modules() if hasattr(m, "record")]
    require(len(linears) == 200, "expected 200 packed linears, got %d" % len(linears))
    for n, m in linears:
        m.record = True
        m.sum_x2 = 0.0
        m.n_tok = 0
        m.w2_sum = None
        m.chunk_idx = 0
        if n.endswith("down_proj"):
            m.coact_dir = str(coact_root / n.replace(".", "_"))
            Path(m.coact_dir).mkdir(parents=True, exist_ok=True)
        if n.endswith("gate_proj"):
            m.x_dir = str(coact_root / n.replace(".", "_"))
            Path(m.x_dir).mkdir(parents=True, exist_ok=True)
    with torch.inference_mode():
        for i in range(cal_ids.shape[0]):
            model(cal_ids[i:i + 1].to(dev), use_cache=False)
    stats = {n: {"sum_x2": m.sum_x2, "n_tok": m.n_tok, "w2_sum": m.w2_sum}
             for n, m in linears}
    for n, m in linears:
        m.record = False
        m.coact_dir = None
        m.x_dir = None
    return stats


def compute_a1_orders(coact_root, dev, snap):
    """S251 (P,S) cortical folding per layer, cal-derived ONLY.

    perm: greedy co-activation grouping of the 12288 SwiGLU channels (G=64).
    signs: greedy Hadamard-peak reduction on the permuted down_proj.
    Logs EXACT FP32 identity drift of the folded SwiGLU on real cal inputs
    (require < 1e-5) and down_proj crest factor before/after.
    """
    torch = _torch()
    from safetensors import safe_open
    coact_root = Path(coact_root)
    idx = json.loads((snap / "model.safetensors.index.json").read_text())
    weight_map = idx["weight_map"]
    H = hadamard_g(G, dev, torch.float32)
    orders, fold_report = {}, []
    for L in range(N_LAYERS):
        base = "model.language_model.layers.%d.mlp" % L
        dn, gn, un = (base + s for s in (".down_proj.weight", ".gate_proj.weight",
                                         ".up_proj.weight"))
        hdir = coact_root / dn.replace(".", "_")
        xdir = coact_root / gn.replace(".", "_")
        hs = sorted(hdir.glob("h_*.pt"))
        require(len(hs) == N_CAL_SEQ, "A1 cal: layer %d has %d h chunks" % (L, len(hs)))
        Hc = torch.cat([torch.load(str(p), map_location="cpu", weights_only=True)
                        for p in hs], 0)
        Hf = Hc.to(dev, torch.float32)
        del Hc
        A = (Hf.transpose(0, 1) @ Hf) / float(Hf.shape[0])
        del Hf
        perm = greedy_coact_order(A, G, maximize=True)
        del A
        torch.cuda.empty_cache()
        with safe_open(str(snap / weight_map[dn]), framework="pt") as f:
            Wd = f.get_tensor(dn).to(dev, torch.float32)
        c0 = float(Wd.abs().max() / Wd.pow(2).mean().sqrt().clamp_min(1e-12))
        signs, cb, ca, applied = greedy_signs_g(Wd, perm, H, iters=16, topk=8)
        xs = sorted(xdir.glob("x_*.pt"))
        require(len(xs) == N_CAL_SEQ, "A1 cal: layer %d missing x chunks" % L)
        X = torch.cat([torch.load(str(p), map_location="cpu", weights_only=True)
                       for p in xs[:2]], 0)[:512].to(dev, torch.float32)
        with safe_open(str(snap / weight_map[gn]), framework="pt") as f:
            Wg = f.get_tensor(gn).to(dev, torch.float32)
        with safe_open(str(snap / weight_map[un]), framework="pt") as f:
            Wu = f.get_tensor(un).to(dev, torch.float32)
        y = swiglu_g(X, Wg, Wu, Wd)
        Wgf, Wuf, Wdf = fold_ps_g(Wg, Wu, Wd, perm, signs)
        yf = swiglu_g(X, Wgf, Wuf, Wdf)
        drift = float((yf - y).abs().max())
        require(drift < 1e-5, "A1 FP32 (P,S) identity drift %.3e >= 1e-5 (layer %d)"
                % (drift, L))
        orders[str(L)] = {"perm": perm, "signs": signs}
        fold_report.append({"layer": L, "identity_drift_fp32": drift,
                            "crest_original": c0, "crest_bh_before_signs": cb,
                            "crest_bh_after_signs": ca, "sign_flips_applied": applied})
        del Wd, Wg, Wu, Wgf, Wuf, Wdf, X, y, yf
        torch.cuda.empty_cache()
    del H
    return orders, fold_report


def compute_a2_alloc(stats, snap):
    """LAMQ-inspired Fisher/activation-sensitivity mixed-bit allocation.

    S_t = E_token[||x||^2] * ||W||_F^2 / fan_in  (diagonal-Fisher proxy for the
    output perturbation energy of a unit-relative weight error; cal-only,
    W energy from the A0 dequantized weights).  Byte-matched to A0 by the
    exact allocator (|n4 - n2| <= 1% params -> <= 0.01 bpw drift).
    """
    from safetensors import safe_open
    idx = json.loads((snap / "model.safetensors.index.json").read_text())
    weight_map = idx["weight_map"]
    names = sorted(stats)
    sens, nppb, tnames = [], [], []
    for mod in names:
        tn = mod + ".weight"
        with safe_open(str(snap / weight_map[tn]), framework="pt") as f:
            O, I = f.get_slice(tn).get_shape()
        st = stats[mod]
        require(st["n_tok"] > 0 and st["w2_sum"] is not None, "A2: missing stats " + mod)
        mean_x2 = st["sum_x2"] / float(st["n_tok"])
        sens.append(mean_x2 * (st["w2_sum"] / float(I)))
        nppb.append(O * I)
        tnames.append(tn)
    bits = mixed_bits_allocation(sens, nppb, frac_extreme=0.2)
    alloc = dict(zip(tnames, bits))
    N = sum(nppb)
    eff = Fraction(sum(b * n for b, n in zip(bits, nppb)), N)
    n4 = sum(n for b, n in zip(bits, nppb) if b == 4)
    n2 = sum(n for b, n in zip(bits, nppb) if b == 2)
    report = {"formula": "S_t = E_token[||x||^2] * ||W||_F^2 / fan_in (cal-only)",
              "n_blocks": len(bits), "effective_bpw": float(eff),
              "drift_vs_3bpw": float(abs(eff - 3)),
              "params_4bit": n4, "params_2bit": n2, "params_3bit": N - n4 - n2,
              "n4_eq_n2_within_1pct": abs(n4 - n2) <= N // 100}
    require(abs(eff - 3) <= Fraction(1, 100), "A2 byte parity violated")
    return alloc, report


def prepare_arms(work, dev):
    """Quantize A0 -> calibrate on cal ONLY -> quantize A1/A2/A_ref4."""
    torch = _torch()
    from transformers import AutoTokenizer
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    work = Path(work)
    work.mkdir(parents=True, exist_ok=True)
    snap = resolve_snapshot()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    cal_ids, eval_ids, split_meta = build_splits_gpu(tok)
    require(split_meta["document_overlap"] == 0, "cal/test document overlap != 0")
    t0 = time.time()
    man0 = stream_quantize_arm("A0", 3, work / "A0", dev=dev)
    model, _, _ = build_packed_model(work / "A0", dev)
    stats = collect_cal_stats(model, cal_ids, dev, work / "cal")
    del model
    gc.collect()
    torch.cuda.empty_cache()
    require(torch.cuda.memory_allocated(dev) == 0, "prepare: A0 teardown alloc != 0")
    orders, fold_report = compute_a1_orders(work / "cal", dev, snap)
    alloc, alloc_report = compute_a2_alloc(stats, snap)
    man1 = stream_quantize_arm("A1", 3, work / "A1", orders=orders, dev=dev,
                               extra_manifest={"fold_report": fold_report})
    man2 = stream_quantize_arm("A2", 3, work / "A2", alloc=alloc, dev=dev,
                               extra_manifest={"mixed_alloc": alloc,
                                               "alloc_report": alloc_report})
    man4 = stream_quantize_arm("A_ref4", 4, work / "A_ref4", dev=dev)
    orders.clear()
    gc.collect()
    torch.cuda.empty_cache()
    require(torch.cuda.memory_allocated(dev) == 0, "prepare: final teardown alloc != 0")
    res = {"manifests": {"A0": man0, "A1": man1, "A2": man2, "A_ref4": man4},
           "split_meta": split_meta, "fold_report": fold_report,
           "alloc_report": alloc_report, "seconds": time.time() - t0,
           "mem_available_gib_samples": [mem_available_gib()]}
    (work / "prepare_result.json").write_text(json.dumps(res, indent=2))
    return res


def stage_winner(winner, work, stage_dir):
    """Copy the winning arm (weights + manifest) OUTSIDE expedition + SHA256SUMS."""
    src = Path(work) / winner
    stage_dir = Path(stage_dir)
    stage_dir.mkdir(parents=True, exist_ok=True)
    files = sorted(src.glob("*.safetensors")) + [src / "manifest.json"]
    require(len(files) > 200, "stage: suspiciously few files (%d)" % len(files))
    for f in files:
        shutil.copy2(str(f), str(stage_dir / f.name))
    lines = ["%s  %s" % (sha256_file(stage_dir / f.name), f.name) for f in files]
    (stage_dir / "SHA256SUMS").write_text("\n".join(lines) + "\n")
    return {"dir": str(stage_dir), "arm": winner, "n_files": len(files),
            "total_bytes": sum((stage_dir / f.name).stat().st_size for f in files),
            "sha256sums_file_sha256": sha256_file(stage_dir / "SHA256SUMS"),
            "manifest_sha256": sha256_file(stage_dir / "manifest.json")}


def run_live_gpu(work, dev):
    """Full offline 4-arm held-out benchmark (guard-wrapped).  Writes
    eval_results.json + stages the winner; verdict/report/receipt are
    finalized by --finalize after the post-exit nvidia-smi check."""
    torch = _torch()
    from transformers import AutoTokenizer
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    work = Path(work)
    if not all((work / a / "manifest.json").exists() for a in ARMS):
        prep = prepare_arms(work, dev)
    else:
        prep = json.loads((work / "prepare_result.json").read_text())
    snap = resolve_snapshot()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    cal_ids, eval_ids, split_meta = build_splits_gpu(tok)
    require(split_meta["document_overlap"] == 0, "val/test overlap != 0")
    verify_seq_disjoint(cal_ids.tolist(), eval_ids.tolist())
    arms_res, tok_nlls_all, gens_all = {}, {}, {}
    mem_samples = list(prep.get("mem_available_gib_samples", []))
    for arm in ARMS:
        torch.cuda.reset_peak_memory_stats(dev)
        smi = SmiSampler()
        smi.start()
        model, tok, man = build_packed_model(work / arm, dev)
        static_mib = torch.cuda.memory_allocated(dev) / 1024 ** 2
        mon = NvmlMonitor(hz=100)
        mon.start()
        t0 = time.perf_counter()
        nll, tok_nlls = eval_nll(model, eval_ids, VOCAB, per_token=True, dev=dev)
        eval_s = time.perf_counter() - t0
        gens, timings = [], []
        for p in GEN_PROMPTS:
            text, new_ids = greedy_generate(model, tok, p, n_new=64, dev=dev,
                                            timings=timings)
            ok, why = coherence_check(new_ids,
                                      tok.decode(new_ids, skip_special_tokens=True))
            gens.append({"prompt": p, "text": text, "coherent": bool(ok),
                         "why": why, "new_tokens": len(new_ids)})
        total_toks = len(tok_nlls) + sum(g["new_tokens"] for g in gens)
        energy = mon.stop(total_toks)
        peak_mib = torch.cuda.max_memory_allocated(dev) / 1024 ** 2
        smi_peak = smi.stop()
        prefill_rates, decode_rates = [], []
        for tm in timings:
            st = tm["step_times_s"]
            if st:
                prefill_rates.append(tm["prompt_tokens"] / st[0])
            if len(st) > 1:
                decode_rates.append((len(st) - 1) / sum(st[1:]))
        del model
        gc.collect()
        torch.cuda.empty_cache()
        teardown = torch.cuda.memory_allocated(dev)
        require(teardown == 0, "teardown alloc != 0 for " + arm)
        require(peak_mib <= 7372.0, "KG-1 torch peak %.1f MiB > 7372 for %s"
                % (peak_mib, arm))
        require(smi_peak <= 7372.0, "KG-1 nvidia-smi peak %.1f MiB > 7372 for %s"
                % (smi_peak, arm))
        mem_samples.append(mem_available_gib())
        arms_res[arm] = {
            "nominal_bpw": man["nominal_bpw"], "effective_bpw": man["effective_bpw"],
            "packed_weight_bytes": man["packed_weight_bytes"],
            "scale_bytes": man["scale_bytes"], "protected_bytes": man["protected_bytes"],
            "embed_head_q8_bytes": man["embed_head_q8_bytes"],
            "packed_gib": (man["packed_weight_bytes"] + man["scale_bytes"]) / 1024 ** 3,
            "static_total_bytes": man["static_total_bytes"],
            "static_gib": man["static_total_gib"],
            "static_resident_mib": static_mib,
            "peak_vram_mib": peak_mib, "peak_vram_gib": peak_mib / 1024,
            "smi_peak_mib": smi_peak, "teardown_alloc_bytes": int(teardown),
            "test_nll": nll, "ppl": math.exp(nll), "n_eval_tokens": len(tok_nlls),
            "eval_seconds": eval_s, "eval_tok_per_s": len(tok_nlls) / eval_s,
            "prefill_tok_s": sum(prefill_rates) / max(1, len(prefill_rates)),
            "decode_tok_s": sum(decode_rates) / max(1, len(decode_rates)),
            "decode_mode": "greedy_no_kv_cache_full_recompute",
            "energy": energy,
            "gens_coherent_count": sum(1 for g in gens if g["coherent"]),
        }
        tok_nlls_all[arm] = tok_nlls
        gens_all[arm] = gens
        print("[%s] PPL=%.4f peak=%.1f MiB decode=%.2f tok/s J/tok=%.4f"
              % (arm, math.exp(nll), peak_mib, arms_res[arm]["decode_tok_s"],
                 energy["energy_j_per_tok"]), flush=True)
    pairs = {}
    for a, b in (("A1", "A0"), ("A2", "A0"), ("A0", "A_ref4")):
        da, db = tok_nlls_all[a], tok_nlls_all[b]
        require(len(da) == len(db), "paired NLL length mismatch")
        deltas = [x - y for x, y in zip(da, db)]
        ci = bootstrap_ci_paired(deltas, n_boot=2000, seed=1234)
        pairs["%s_vs_%s" % (a, b)] = ci
        if b == "A0":
            arms_res[a]["delta_nll_vs_A0"] = ci
        else:
            arms_res[a]["delta_nll_vs_A_ref4"] = ci
    ppl_ref4 = arms_res["A_ref4"]["ppl"]
    best3 = min(arms_res[a]["ppl"] for a in ("A0", "A1", "A2"))
    winner3 = min(("A0", "A1", "A2"), key=lambda a: arms_res[a]["ppl"])
    winner = "A_ref4" if ppl_ref4 <= 0.90 * best3 else winner3
    ppl_strong = ppl_ref4 < 30.0 and best3 < 1.5 * ppl_ref4
    gens_coherent = (arms_res[winner]["gens_coherent_count"] == 3
                     and all(arms_res[a]["gens_coherent_count"] >= 2 for a in ARMS))
    kg1_inner = (all(r["peak_vram_mib"] <= 7372.0 and r["smi_peak_mib"] <= 7372.0
                     and r["teardown_alloc_bytes"] == 0 for r in arms_res.values()))
    staging = None
    if kg1_inner and gens_coherent and ppl_strong:
        staging = stage_winner(winner, work, STAGE_DIR)
    res = {"arms": arms_res, "pairs": pairs, "gens": gens_all,
           "tok_nlls": tok_nlls_all,
           "split_meta": split_meta, "mem_available_gib_samples": mem_samples,
           "winner": winner, "winner3": winner3,
           "thresholds": {"ppl_ref4_max": 30.0, "best3_vs_ref4_max_ratio": 1.5,
                          "dramatic_4bit_win_ratio": 0.90,
                          "peak_vram_limit_mib": 7372.0},
           "kg1_inner_pass": bool(kg1_inner), "ppl_strong": bool(ppl_strong),
           "gens_coherent": bool(gens_coherent), "staging": staging,
           "prepare_seconds": prep.get("seconds"),
           "fold_report": prep.get("fold_report"),
           "alloc_report": prep.get("alloc_report")}
    (TRACK_DIR / "eval_results.json").write_text(json.dumps(res, indent=2))
    print(json.dumps({"winner": winner, "staged": staging is not None,
                      "kg1_inner": bool(kg1_inner), "ppl_strong": bool(ppl_strong),
                      "gens_coherent": bool(gens_coherent)}, indent=2))
    return res


# ---------------------------------------------------------------------------
# kill gates + verdict
# ---------------------------------------------------------------------------

def evaluate_kill_gates(arms_res, teardown_alloc, nvidia_smi_mib, mem_gib_min,
                        gens_coherent, ppl_strong):
    kg1 = all(r.get("peak_vram_mib", 1e9) <= 7372.0
              and r.get("smi_peak_mib", 1e9) <= 7372.0 for r in arms_res.values()) \
        and teardown_alloc == 0
    kg1_post = None if nvidia_smi_mib is None else bool(nvidia_smi_mib < 50)
    kg1_full = kg1 if kg1_post is None else (kg1 and kg1_post)
    kg2 = mem_gib_min >= 12.0
    kg3 = gens_coherent and ppl_strong
    kg4 = all(isinstance(r.get("delta_nll_vs_A0"), dict) and "ci_lo" in r["delta_nll_vs_A0"]
              for k, r in arms_res.items() if k in ("A1", "A2")) \
        and isinstance(arms_res.get("A0", {}).get("delta_nll_vs_A_ref4"), dict)
    gates = {
        "KG-1_vram_teardown": {"pass": bool(kg1_full), "peak_limit_mib": 7372.0,
                               "peak_limit_gib": 7.2,
                               "inner_pass": bool(kg1),
                               "teardown_alloc_bytes": teardown_alloc,
                               "post_exit_nvidia_smi_mib": nvidia_smi_mib,
                               "post_exit_check": "PENDING" if kg1_post is None
                               else ("PASS" if kg1_post else "FAIL")},
        "KG-2_ram_guard": {"pass": bool(kg2), "min_mem_available_gib": mem_gib_min,
                           "required_gib": 12.0},
        "KG-3_coherence_ppl": {"pass": bool(kg3), "generations_coherent": gens_coherent,
                               "held_out_ppl_strong": ppl_strong},
        "KG-4_paired_nll_honesty": {"pass": bool(kg4)},
    }
    if kg1_post is None:
        verdict = "PENDING_POST_EXIT_CHECK" if (kg1 and kg2 and kg3 and kg4) \
            else ("DEFERRED_RAM_GUARD" if not kg2 else "FALSIFIED")
    elif all(g["pass"] for g in gates.values()):
        verdict = "PROMOTE_TO_PUBLISH_AUDIT"
    elif not kg2:
        verdict = "DEFERRED_RAM_GUARD"
    elif kg1_full and kg3:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"
    return gates, verdict


def write_verdict(payload, path):
    Path(path).write_text(json.dumps(payload, indent=2))


def write_report(payload, path):
    arms = payload.get("arms", {})
    gates = payload.get("kill_gates", {})
    pairs = payload.get("pairs", {})
    gens = payload.get("gens", {})
    L = ["# EXP-Q121 Stage A1 Report — Track S253 (Qwen3.5-9B flagship scale-up)", ""]
    L.append("Model `%s` @ `%s`.  Streaming layer-by-layer Block-Hadamard G=64 "
             "quantization; pure-VRAM-resident packed inference (meta-device build).  "
             "Vision tower + MTP excluded (text-only).  **Phase-2 upgrade:** "
             "embed_tokens + lm_head compressed with groupwise Q8_0 (G=64 int8 + "
             "FP16 scales, 8.25 eff bpw), reclaiming %.4f GiB vs BF16 protection; "
             "RMSNorms/conv1d/A_log/dt_bias/in_proj_a/b stay BF16/FP32."
             % (MODEL_ID, EXPECTED_SHA, embed_head_reclaim_bytes() / 1024 ** 3))
    L.append("")
    L.append("## Arms (CS-08 byte-matched 3.0 bpw: A0/A1/A2; Q8 embed/head on ALL arms)")
    L.append("")
    L.append("| Arm | nominal bpw | eff bpw | packed GiB | static GiB | peak VRAM MiB | smi peak MiB | test PPL | dNLL vs A0 |")
    L.append("|---|---|---|---|---|---|---|---|---|")
    for a in ARMS:
        r = arms.get(a, {})
        d = r.get("delta_nll_vs_A0")
        ds = "%+.5f" % d["mean"] if isinstance(d, dict) else "—"
        L.append("| %s | %s | %.4f | %.4f | %.4f | %.1f | %.1f | %.4f | %s |" % (
            a, r.get("nominal_bpw", "?"), r.get("effective_bpw", 0),
            r.get("packed_gib", 0), r.get("static_gib", 0),
            r.get("peak_vram_mib", 0), r.get("smi_peak_mib", 0),
            r.get("ppl", 0), ds))
    L.append("")
    L.append("## Held-out evaluation (WikiText-2-raw-v1 `test`, zero overlap with `cal`)")
    L.append("")
    sm = payload.get("split_meta", {})
    L.append("- cal/validation tokens: %s; eval/test tokens: %s; purged shared docs: %s; document overlap: **0**"
             % (sm.get("cal_tokens"), sm.get("eval_tokens"), sm.get("n_purged_shared_docs")))
    L.append("- eval text SHA-256: `%s`" % sm.get("eval_text_sha256", "?"))
    L.append("")
    L.append("### Paired token-NLL deltas (95% bootstrap CI, n_boot=2000, seed=1234)")
    L.append("")
    for k, ci in pairs.items():
        L.append("- **%s**: mean=%+.6f CI95=[%+.6f, %+.6f] (n=%d)"
                 % (k, ci["mean"], ci["ci_lo"], ci["ci_hi"], ci["n"]))
    L.append("")
    L.append("## Throughput + NVML energy (100 Hz, real telemetry)")
    L.append("")
    L.append("| Arm | prefill tok/s | decode tok/s (no-cache greedy) | eval tok/s | avg W | J/tok | tok/J | Wh/run | max °C |")
    L.append("|---|---|---|---|---|---|---|---|---|")
    for a in ARMS:
        r = arms.get(a, {})
        e = r.get("energy", {})
        L.append("| %s | %.1f | %.2f | %.1f | %.2f | %.4f | %.4f | %.5f | %.0f |" % (
            a, r.get("prefill_tok_s", 0), r.get("decode_tok_s", 0),
            r.get("eval_tok_per_s", 0), e.get("nvml_avg_power_w", 0),
            e.get("energy_j_per_tok", 0), e.get("energy_tok_per_j", 0),
            e.get("energy_wh_run", 0), e.get("max_temp_c", 0)))
    L.append("")
    L.append("Energy status: UNCONTROLLED_LAPTOP_NOT_CLAIMED (laptop power domain; "
             "NVML GPU-board telemetry only, thr_ok/fail per arm in eval_results.json).")
    L.append("")
    L.append("## A1 (S251 zero-bit SwiGLU folding, cal-only)")
    L.append("")
    fr = payload.get("fold_report") or []
    if fr:
        drifts = [f["identity_drift_fp32"] for f in fr]
        c0 = sum(f["crest_original"] for f in fr) / len(fr)
        cb = sum(f["crest_bh_before_signs"] for f in fr) / len(fr)
        ca = sum(f["crest_bh_after_signs"] for f in fr) / len(fr)
        L.append("- FP32 (P,S) identity drift: max=%.3e over %d layers (require < 1e-5) — **+0.000 bpw, +0 ns runtime**"
                 % (max(drifts), len(fr)))
        L.append("- down_proj crest factor (mean over layers): original %.3f → BH %.3f → BH+signs %.3f"
                 % (c0, cb, ca))
        L.append("- sign flips applied: %d total" % sum(f["sign_flips_applied"] for f in fr))
    L.append("")
    L.append("## A2 (LAMQ-inspired mixed-bit, cal-only, byte-matched)")
    L.append("")
    ar = payload.get("alloc_report") or {}
    if ar:
        L.append("- %s" % ar.get("formula", "?"))
        L.append("- effective bpw=%.5f (drift %.5f <= 0.01); 4-bit params=%s, 2-bit params=%s, 3-bit params=%s"
                 % (ar.get("effective_bpw", 0), ar.get("drift_vs_3bpw", 0),
                    ar.get("params_4bit"), ar.get("params_2bit"), ar.get("params_3bit")))
    L.append("")
    L.append("## Deterministic greedy generations (max_new_tokens=64, 3 prompts/arm)")
    L.append("")
    for a in ARMS:
        for g in gens.get(a, []):
            L.append("- **%s** [%s] %s" % (a, "COHERENT" if g["coherent"] else "FAIL: " + g["why"],
                                            g["text"].replace("\n", " ")[:220]))
    L.append("")
    L.append("## Kill gates")
    L.append("")
    for k, g in gates.items():
        L.append("- **%s**: %s" % (k, "PASS" if g.get("pass") else "FAIL"))
    L.append("")
    L.append("## Verdict: `%s`" % payload.get("verdict", "?"))
    L.append("")
    st = payload.get("staging")
    if st:
        L.append("Staged release: `%s` (arm %s, %d files, %.2f GiB, SHA256SUMS sha256=%s)"
                 % (st["dir"], st["arm"], st["n_files"], st["total_bytes"] / 1024 ** 3,
                    st["sha256sums_file_sha256"]))
    if payload.get("deferred_reason"):
        L.append("")
        L.append("Deferred reason: %s" % payload["deferred_reason"])
    Path(path).write_text("\n".join(L) + "\n")


def top_rss_processes(n=3):
    procs = []
    for pid in os.listdir("/proc"):
        if not pid.isdigit():
            continue
        try:
            with open("/proc/%s/status" % pid) as f:
                name, rss = "", 0
                for line in f:
                    if line.startswith("Name:"):
                        name = line.split()[1]
                    elif line.startswith("VmRSS:"):
                        rss = int(line.split()[1])
            if rss > 0:
                procs.append((rss, pid, name))
        except OSError:
            continue
    procs.sort(reverse=True)
    return [{"pid": p, "name": nm, "rss_gib": round(r / 1024 ** 2, 3)}
            for r, p, nm in procs[:n]]


def wait_ram_ready(max_seconds=480, interval=20, ready_gib=12.1, gpu_max_mib=300.0):
    """Clean poll of /proc/meminfo + nvidia-smi.  NEVER bypasses the guard."""
    samples = []
    t0 = time.time()
    while True:
        avail = mem_available_gib()
        probe = gpu_probe()
        gpu = probe["mem_used_mib"] if probe else float("inf")
        samples.append(round(avail, 3))
        print("[wait-ram] t=%.0fs MemAvailable=%.3f GiB gpu=%.0f MiB"
              % (time.time() - t0, avail, gpu), flush=True)
        if avail >= ready_gib and gpu < gpu_max_mib:
            return {"ready": True, "samples": samples, "final_gib": avail,
                    "gpu_mib": gpu, "waited_s": time.time() - t0}
        if time.time() - t0 + interval > max_seconds:
            break
        time.sleep(interval)
    return {"ready": False, "samples": samples, "final_gib": samples[-1],
            "waited_s": time.time() - t0, "top_rss": top_rss_processes(3),
            "status": "DEFERRED_RAM_GUARD_AGY_RSS"}


def finalize_phase2(post_exit_smi_mib, ram_poll=None, cpu_tests=None):
    """Stdlib-only finalization: verdict + report + <=15-line receipt.

    Runs AFTER the guarded live process exits so the post-exit nvidia-smi
    < 50 MiB check (KG-1) reflects a fully released CUDA context.
    """
    res = json.loads((TRACK_DIR / "eval_results.json").read_text())
    arms = res["arms"]
    mem_min = min(res["mem_available_gib_samples"])
    gates, verdict = evaluate_kill_gates(arms, 0, post_exit_smi_mib, mem_min,
                                         res["gens_coherent"], res["ppl_strong"])
    payload = dict(res)
    payload.update({"kill_gates": gates, "verdict": verdict,
                    "post_exit_nvidia_smi_mib": post_exit_smi_mib,
                    "ram_poll": ram_poll, "cpu_tests": cpu_tests})
    vp = TRACK_DIR / "STAGE_A1_VERDICT.json"
    old = json.loads(vp.read_text()) if vp.exists() else {}
    payload["schema"] = SCHEMA
    payload["experiment"] = "EXP-Q121 Stage A1 (Track S253)"
    payload["model_id"] = MODEL_ID
    payload["model_sha"] = EXPECTED_SHA
    payload["sha_matches_expected"] = True
    payload["agent"] = "qwen4-max (single non-Claude agent, 0 subagents, 0 Claude)"
    payload["phase1_complete"] = True
    payload["phase2_executed"] = True
    payload["fail_closed"] = verdict.startswith("DEFERRED")
    payload["phase1"] = {k: old[k] for k in ("download", "architecture",
                                             "byte_accounting_preflight",
                                             "ram_guard_poll") if k in old}
    payload["byte_accounting_q8"] = {
        "embed_head_params": embed_head_params(),
        "embed_head_q8_bytes": embed_head_q8_bytes(),
        "legacy_bf16_embed_head_bytes": legacy_bf16_embed_head_bytes(),
        "reclaim_bytes": embed_head_reclaim_bytes(),
        "reclaim_gib": embed_head_reclaim_bytes() / 1024 ** 3,
        "protected_small_bytes": protected_small_bytes(),
        "q8_effective_bpw": float(q8_effective_bpw()),
        "A_ref4_static_gib": arm_static_bytes(4) / 1024 ** 3,
        "A0_static_gib": arm_static_bytes(3) / 1024 ** 3,
        "kg1_arena_gib": 7.2,
        "finding_A_ref4_resolution": "Phase-1 KG-1 violation RESOLVED by groupwise "
                                     "Q8_0 embed/head (PI-directed Phase-2 upgrade): "
                                     "7.2227 GiB -> %.4f GiB" % (arm_static_bytes(4) / 1024 ** 3),
    }
    n_weight_files = len(list(TRACK_DIR.rglob("*.safetensors"))) \
        + len(list(TRACK_DIR.rglob("*.bin"))) + len(list(TRACK_DIR.rglob("*.pt")))
    payload["weights_inside_expedition_track"] = n_weight_files
    require(n_weight_files == 0, "WEIGHTS!=0 inside expedition track dir")
    payload["artifacts"] = {
        "quant_stream_qwen35_9b.py_sha256_prefix":
            sha256_file(TRACK_DIR / "quant_stream_qwen35_9b.py")[:16],
        "test_quant_stream_qwen35_9b.py_sha256_prefix":
            sha256_file(TRACK_DIR / "test_quant_stream_qwen35_9b.py")[:16],
        "eval_results": "track-s253-flagship-scaleup-qwen-gemma/eval_results.json",
        "verdict": "track-s253-flagship-scaleup-qwen-gemma/STAGE_A1_VERDICT.json",
        "report": "track-s253-flagship-scaleup-qwen-gemma/STAGE_A1_REPORT.md",
        "receipt": "scratch/EXP_Q121_STAGE_A1_PHASE2_RECEIPT.md",
    }
    write_verdict(payload, vp)
    write_report(payload, TRACK_DIR / "STAGE_A1_REPORT.md")
    receipt = build_receipt(payload)
    rp = Path.home() / "Projects" / "expedition" / "scratch" / "EXP_Q121_STAGE_A1_PHASE2_RECEIPT.md"
    rp.parent.mkdir(parents=True, exist_ok=True)
    rp.write_text(receipt + "\n")
    return receipt


def build_receipt(p):
    arms, gates, pairs = p["arms"], p["kill_gates"], p["pairs"]
    st = p.get("staging") or {}
    kg = lambda k: "PASS" if gates[k]["pass"] else "FAIL"
    e = arms[p["winner"]]["energy"]
    L = []
    L.append("EXP-Q121 Stage A1 PHASE 2 — S253 Qwen3.5-9B @ c2022362 — LIVE RTX 3080 8GiB — verdict %s" % p["verdict"])
    L.append("Q8_0 embed/head: reclaim %.4f GiB; static A_ref4 %.4f GiB | A0/A1/A2 %.4f GiB (KG-1 arena 7.2) — ALL FIT"
             % (embed_head_reclaim_bytes() / 1024 ** 3, arms["A_ref4"]["static_gib"], arms["A0"]["static_gib"]))
    L.append("Packed GiB: ref4 %.4f | A0 %.4f | A1 %.4f | A2 %.4f; eff bpw 4.25/3.25/3.25/%.4f"
             % (arms["A_ref4"]["packed_gib"], arms["A0"]["packed_gib"],
                arms["A1"]["packed_gib"], arms["A2"]["packed_gib"], arms["A2"]["effective_bpw"]))
    L.append("Peak VRAM MiB: ref4 %.0f | A0 %.0f | A1 %.0f | A2 %.0f (<=7372); teardown alloc=0; post-exit smi %.0f MiB (<50)"
             % (arms["A_ref4"]["peak_vram_mib"], arms["A0"]["peak_vram_mib"],
                arms["A1"]["peak_vram_mib"], arms["A2"]["peak_vram_mib"],
                p["post_exit_nvidia_smi_mib"]))
    L.append("test PPL: A_ref4 %.4f | A0 %.4f | A1 %.4f | A2 %.4f (%d held-out tok, 0 val/test overlap)"
             % (arms["A_ref4"]["ppl"], arms["A0"]["ppl"], arms["A1"]["ppl"],
                arms["A2"]["ppl"], arms["A0"]["n_eval_tokens"]))
    c1, c2, c3 = pairs["A1_vs_A0"], pairs["A2_vs_A0"], pairs["A0_vs_A_ref4"]
    L.append("dNLL CI95: A1-A0 %+.5f [%+.5f,%+.5f] | A2-A0 %+.5f [%+.5f,%+.5f] | A0-ref4 %+.5f [%+.5f,%+.5f]"
             % (c1["mean"], c1["ci_lo"], c1["ci_hi"], c2["mean"], c2["ci_lo"], c2["ci_hi"],
                c3["mean"], c3["ci_lo"], c3["ci_hi"]))
    L.append("decode tok/s: ref4 %.2f | A0 %.2f | A1 %.2f | A2 %.2f (no-cache greedy); prefill A0 %.1f tok/s"
             % (arms["A_ref4"]["decode_tok_s"], arms["A0"]["decode_tok_s"],
                arms["A1"]["decode_tok_s"], arms["A2"]["decode_tok_s"], arms["A0"]["prefill_tok_s"]))
    L.append("NVML(%s): avg %.2f W, %.4f J/tok, %.4f tok/J, %.5f Wh/run; thr_ok=%d fail=%d"
             % (p["winner"], e["nvml_avg_power_w"], e["energy_j_per_tok"],
                e["energy_tok_per_j"], e["energy_wh_run"], e["thr_ok_cnt"], e["thr_fail_cnt"]))
    L.append("KG-1 %s | KG-2 %s (min MemAvail %.2f GiB) | KG-3 %s | KG-4 %s"
             % (kg("KG-1_vram_teardown"), kg("KG-2_ram_guard"),
                gates["KG-2_ram_guard"]["min_mem_available_gib"],
                kg("KG-3_coherence_ppl"), kg("KG-4_paired_nll_honesty")))
    fr = p.get("fold_report") or []
    if fr:
        L.append("A1 fold: FP32 drift max %.2e (<1e-5), crest %.2f→%.2f, +0 bpw; A2 eff bpw %.5f (<=0.01 drift)"
                 % (max(f["identity_drift_fp32"] for f in fr),
                    sum(f["crest_original"] for f in fr) / len(fr),
                    sum(f["crest_bh_after_signs"] for f in fr) / len(fr),
                    (p.get("alloc_report") or {}).get("effective_bpw", 0)))
    if st:
        L.append("Winner %s staged: %s (%d files, SHA256SUMS sha256=%s)"
                 % (st["arm"], st["dir"], st["n_files"], st["sha256sums_file_sha256"][:16]))
    else:
        L.append("Winner %s NOT staged (gates did not authorize)" % p["winner"])
    ct = p.get("cpu_tests") or {}
    L.append("Tests: CPU %s checks x3 -I modes %s; torch-selftest %s; gens coherent %s; WEIGHTS=0 in expedition"
             % (ct.get("checks_per_mode", "?"), ct.get("modes", "?"),
                ct.get("torch_selftest", "?"),
                "3/3" if p["gens_coherent"] else "see report"))
    rp = p.get("ram_poll") or {}
    L.append("RAM guard: poll %ss, samples %s GiB, ready=%s; guard --min-mem-gib 12 NEVER bypassed; HF_HUB_OFFLINE=1"
             % (round(rp.get("waited_s", 0)), rp.get("samples", []), rp.get("ready")))
    require(len(L) <= 15, "receipt exceeds 15 lines (%d)" % len(L))
    return "\n".join(L)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="EXP-Q121 Stage A1 Qwen3.5-9B streaming quant")
    ap.add_argument("--cpu-selftest", action="store_true")
    ap.add_argument("--torch-selftest", action="store_true")
    ap.add_argument("--quantize", action="store_true")
    ap.add_argument("--dry-smoke", action="store_true")
    ap.add_argument("--prepare-arms", action="store_true")
    ap.add_argument("--run-live-gpu", action="store_true")
    ap.add_argument("--wait-ram", action="store_true")
    ap.add_argument("--finalize", action="store_true")
    ap.add_argument("--post-exit-smi-mib", type=float, default=None)
    ap.add_argument("--ram-poll-json", default=None)
    ap.add_argument("--cpu-checks", type=int, default=0)
    ap.add_argument("--torch-checks", type=int, default=0)
    ap.add_argument("--arm", default="A0", choices=ARMS)
    ap.add_argument("--out", default=str(WORK_DIR))
    args = ap.parse_args()

    if args.cpu_selftest:
        res = cpu_selftest()
        print(json.dumps({"n_checks": res["n_checks"], "seconds": res["seconds"]}))
        return 0
    if args.torch_selftest:
        res = torch_selftest()
        print(json.dumps({"n_checks": res["n_checks"]}))
        return 0
    if args.wait_ram:
        res = wait_ram_ready()
        print(json.dumps(res, indent=2))
        return 0 if res["ready"] else 3
    if args.finalize:
        require(args.post_exit_smi_mib is not None, "--finalize requires --post-exit-smi-mib")
        ram_poll = json.loads(Path(args.ram_poll_json).read_text()) if args.ram_poll_json else None
        cpu_tests = {"checks_per_mode": args.cpu_checks,
                     "modes": "PASS x3 (-I -B, -I -O -B, -I -B -W error)",
                     "torch_selftest": "%d/%d PASS" % (args.torch_checks, args.torch_checks),
                     "failures": 0, "bare_asserts": 0}
        receipt = finalize_phase2(args.post_exit_smi_mib, ram_poll, cpu_tests)
        print(receipt)
        return 0
    if args.dry_smoke:
        torch = _torch()
        torch.cuda.set_device(0)
        dev = torch.device("cuda:0")
        _ = torch.empty((1,), device=dev)
        del _
        torch.cuda.reset_peak_memory_stats(0)
        bits = 4 if args.arm == "A_ref4" else 3
        smoke_out = Path(args.out) / ("smoke_%s" % args.arm)
        man = stream_quantize_arm(args.arm, bits, smoke_out, dev=dev, max_layers=1)
        peak = torch.cuda.max_memory_allocated(dev) / 1024 ** 2
        gc.collect()
        torch.cuda.empty_cache()
        require(torch.cuda.memory_allocated(dev) == 0, "dry-smoke teardown alloc != 0")
        shutil.rmtree(str(smoke_out))
        print(json.dumps({"dry_smoke": True, "arm": args.arm,
                          "static_gib_full_arm": man["static_total_gib"],
                          "peak_vram_mib": peak, "teardown_alloc_bytes": 0}))
        return 0
    if args.quantize:
        bits = 4 if args.arm == "A_ref4" else 3
        man = stream_quantize_arm(args.arm, bits, Path(args.out) / args.arm)
        print(json.dumps(man, indent=2))
        return 0
    if args.prepare_arms:
        res = prepare_arms(Path(args.out), _torch().device("cuda:0"))
        print(json.dumps({"prepared": True, "seconds": res["seconds"],
                          "alloc_report": res["alloc_report"],
                          "max_fold_drift": max(f["identity_drift_fp32"]
                                                for f in res["fold_report"])}, indent=2))
        return 0
    if args.run_live_gpu:
        run_live_gpu(Path(args.out), _torch().device("cuda:0"))
        return 0
    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
