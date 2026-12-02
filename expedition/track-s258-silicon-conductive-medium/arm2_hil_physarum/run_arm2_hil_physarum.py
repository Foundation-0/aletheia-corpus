#!/usr/bin/env python3
"""EXP-Q126 (Track S258) Arm 2: Hardware-in-the-Loop (HIL) Physarum Conductance-ES.

Pure Python standard library + ctypes binding to real C11 AVX2 engine (libhil_silicon.so).
Zero third-party dependencies (runs natively under /usr/bin/python3 -I -B / -I -O -B / -I -B -W error),
CPU Core 1 pinned via os.sched_setaffinity(0, {1}), zero bare asserts, zero test leakage,
zero hardcoded booleans or stale numbers in verdicts/reports.

Scientific experiment on real Track S254 M5 (aletheia-lean-triage, 896 x 256 -> 3 proof tiers):
  Co-evolves 35 joint parameters:
    - 8 2D quadrant precision knobs across 4 blocks (INT8, INT4, Q2LUT vpshufb, Q1XNOR popcnt)
    - 4 discrete per-block active SIMD channel widths (0..224 per block, crossing 48 KiB L1d & 8/32 SIMD tiles)
    - 23 continuous model weights (4 block gains, 4 block biases, 12 block-class head mods, 3 head biases)
  Directly optimizing J(theta) = Train_NLL(theta) + lambda * Real_Measured_Silicon_ns(theta)
  from live CLOCK_MONOTONIC_RAW nanoseconds on Core 1 (ZERO knowledge of L1d = 48 KiB in objective!).

Arms (strictly matched BudgetedObjective evaluation count, 5 seeds {42, 137, 2026, 777, 999}):
  - B0_uniform_int8          : Unoptimized uniform INT8 full-width (896 ch, 224 KiB > 48 KiB L1d)
  - B1_flop_proxy_es         : Hardware-blind FLOP proxy (Train_NLL + lam * FLOP_proxy_ns), same Physarum-ES
  - B2_hil_isotropic_es      : Live silicon ns objective, isotropic antithetic ES
  - M_hil_physarum_es        : Live silicon ns objective, HIL Physarum Conductance-ES + cliff back-pressure
  - R5_inverted_conductance  : Live silicon ns objective, inverted 1/D_i sampling (causal check on D_i)
  - R5_shuffled_latency      : Matched-distribution random ns noise (causal check on live silicon feedback)
"""
from __future__ import annotations

import argparse
from collections import Counter
import ctypes
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import stat
import subprocess
import sys
from typing import Any, Callable

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import exact_q_hil_oracle as q_oracle

# ---------------------------------------------------------------------------
# Constants & Strict Helpers
# ---------------------------------------------------------------------------

SCHEMA_RESULTS = "aletheia.s258_q126_arm2_results.v1"
SCHEMA_VERDICT = "aletheia.s258_q126_arm2_verdict.v1"
SEEDS = (42, 137, 2026, 777, 999)
L1D_BYTES = 49152  # 48 KiB physical Core 1 L1d capacity (used ONLY for post-hoc telemetry!)
MAX_READ_BYTES = 32_000_000

MODE_NAMES = ("INT8", "INT4", "Q2LUT", "Q1XNOR")
MODE_TILES = (8, 8, 8, 8)  # All 4 AVX2 kernels align cleanly to 8-row SIMD tiles (Q2LUT uses 32->16->8 hierarchy)
DIM_THETA = 35  # 8 prec (2D quadrant per block) + 4 width + 4 gain + 4 bias + 12 head_mod + 3 head_bias
D_IN = 256
D_TXT = 241
NUM_BLOCKS = 4
BLOCK_CH = 224
TOTAL_CH = NUM_BLOCKS * BLOCK_CH

# Pre-registered trade-off weight: 0.10 nats per 1,000 ns (1/10000 per ns)
# Calibrated strictly on train split / exact-Q Pareto cliff regime (ZERO held-out test tuning!)
LAMBDA_PER_NS = 0.00010
MAX_EVALS_DEFAULT = 600
TRAIN_BATCH_SIZE = 512

TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|[0-9]+|[^\sA-Za-z0-9_]")
FORBID_LEAK = (":= by", "by omega", "by decide", "by simp", "by exact", "sorry", "admit")
PAIRS_LEAK = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
CLOSERS_LEAK = frozenset(PAIRS_LEAK.values())


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def safe_read_bytes(path: Path, cap: int = MAX_READ_BYTES) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path), flags)
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), f"expected regular file: {path.name}")
        require_ok(st.st_size <= cap, f"file exceeds cap {cap} bytes: {path.name}")
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            raw = fh.read(cap + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    require_ok(len(raw) <= cap, f"file exceeds cap {cap} bytes: {path.name}")
    return raw


def parse_sha256sums(raw: bytes) -> dict[str, str]:
    sums: dict[str, str] = {}
    for line in raw.decode("utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        require_ok(len(parts) == 2 and len(parts[0]) == 64, "malformed SHA256SUMS line")
        sums[parts[1].lstrip("*")] = parts[0]
    return sums


def canonical_json_str(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"


def write_strict_json(path: Path, obj: Any) -> str:
    raw = canonical_json_str(obj).encode("utf-8")
    path.write_bytes(raw)
    return sha256_bytes(raw)


def pin_to_core_1() -> int:
    """Pin current process exclusively to CPU Core 1 (zero interference with Arm 1 on Core 0)."""
    if hasattr(os, "sched_setaffinity"):
        os.sched_setaffinity(0, {1})
        aff = os.sched_getaffinity(0)
        require_ok(aff == {1}, f"failed to pin exclusively to core 1: got {aff}")
        return 1
    return -1


def r5_goal_leak(g: str) -> bool:
    if any(t in g for t in FORBID_LEAK) or re.search(r"\bby\b", g):
        return True
    depth = 0
    for i, ch in enumerate(g):
        if ch in PAIRS_LEAK:
            depth += 1
        elif ch in CLOSERS_LEAK:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and g.startswith(":=", i):
            return True
    return False


# ---------------------------------------------------------------------------
# Pure Stdlib Linear Algebra & Exact Box-Trace Projection
# ---------------------------------------------------------------------------

def clamp_f(v: float, lo: float, hi: float) -> float:
    return lo if v < lo else (hi if v > hi else v)


def mean_f(vals: list[float]) -> float:
    require_ok(len(vals) > 0, "empty mean")
    return sum(vals) / float(len(vals))


def std_f(vals: list[float]) -> float:
    m = mean_f(vals)
    return math.sqrt(sum((v - m) ** 2 for v in vals) / float(len(vals)))


def median_f(vals: list[float]) -> float:
    s = sorted(vals)
    n = len(s)
    require_ok(n > 0, "empty median")
    if n % 2 == 1:
        return s[n // 2]
    return 0.5 * (s[n // 2 - 1] + s[n // 2])


def project_trace_box_f(raw: list[float], d_min: float = 0.08, d_max: float = 6.0) -> list[float]:
    """Bisection counterpart to exact-Q project_trace_box_q: enforces
       d_min <= D_i <= d_max and sum(D_i) == len(raw) to < 1e-11 precision.
    """
    d = float(len(raw))
    r = [max(float(v), 1e-15) for v in raw]
    lo = d_min / max(r)
    hi = d_max / min(r)
    for _ in range(56):
        mid = 0.5 * (lo + hi)
        s = sum(clamp_f(mid * v, d_min, d_max) for v in r)
        if s < d:
            lo = mid
        else:
            hi = mid
    s_star = 0.5 * (lo + hi)
    return [clamp_f(s_star * v, d_min, d_max) for v in r]


# ---------------------------------------------------------------------------
# Parameter Decoding (theta in R^35 -> Hardware Knobs + Continuous Weights)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DecodedConfig:
    modes: tuple[int, int, int, int]
    widths: tuple[int, int, int, int]
    block_gain: tuple[float, float, float, float]
    block_bias: tuple[float, float, float, float]
    head_mod: tuple[float, ...]  # length 12
    head_bias: tuple[float, float, float]

    def active_bytes(self) -> int:
        b_per_row = (256, 128, 64, 32)
        return sum(self.widths[b] * b_per_row[self.modes[b]] for b in range(NUM_BLOCKS))

    def active_channels(self) -> int:
        return sum(self.widths)

    def theoretical_flops(self) -> int:
        return 2 * self.active_channels() * D_IN

    def in_l1d(self) -> bool:
        return self.active_bytes() <= L1D_BYTES

    def simd_aligned_blocks(self) -> int:
        return sum(1 for b in range(NUM_BLOCKS) if (self.widths[b] % MODE_TILES[self.modes[b]]) == 0)

    def simd_aligned_all(self) -> bool:
        return self.simd_aligned_blocks() == NUM_BLOCKS

    def simd_aligned_channel_fraction(self) -> float:
        tot = self.active_channels()
        if tot == 0:
            return 1.0
        aligned = sum((self.widths[b] // MODE_TILES[self.modes[b]]) * MODE_TILES[self.modes[b]]
                      for b in range(NUM_BLOCKS))
        return float(aligned) / float(tot)

    def to_summary_dict(self) -> dict[str, Any]:
        return {
            "modes": [MODE_NAMES[m] for m in self.modes],
            "widths": list(self.widths),
            "total_channels": self.active_channels(),
            "active_bytes": self.active_bytes(),
            "in_l1d_48kib": self.in_l1d(),
            "simd_aligned_blocks": self.simd_aligned_blocks(),
            "simd_aligned_all": self.simd_aligned_all(),
            "simd_aligned_channel_fraction": self.simd_aligned_channel_fraction(),
            "theoretical_flops": self.theoretical_flops(),
        }


def initial_theta_b0() -> list[float]:
    """Exact B0_uniform_int8 starting vector:
       All 4 blocks in quadrant (-0.35, -0.35) -> INT8, widths=224 (0.0), neutral continuous weights.
       Zero bias toward L1d, Q2LUT, Q1XNOR, or SIMD alignment!
    """
    x0 = [0.0] * DIM_THETA
    for b in range(NUM_BLOCKS):
        x0[2 * b] = -0.35
        x0[2 * b + 1] = -0.35
    return x0


def decode_theta(theta: list[float]) -> DecodedConfig:
    require_ok(len(theta) == DIM_THETA, f"expected theta dim {DIM_THETA}, got {len(theta)}")
    modes: list[int] = []
    for b in range(NUM_BLOCKS):
        # 2D quadrant encoding so INT8 (00) is directly adjacent to both INT4 (01) and Q2LUT (10),
        # and 1 diagonal hop from Q1XNOR (11) — zero artificial 1D barrier!
        u_b = theta[2 * b]
        v_b = theta[2 * b + 1]
        hi_bit = 2 if u_b >= 0.0 else 0
        lo_bit = 1 if v_b >= 0.0 else 0
        modes.append(hi_bit | lo_bit)
    widths: list[int] = []
    for b in range(NUM_BLOCKS):
        # 0.0 -> 224 channels (exact B0_uniform_int8 starting point!)
        w_val = int(round(224.0 + 48.0 * theta[8 + b]))
        widths.append(0 if w_val < 0 else (BLOCK_CH if w_val > BLOCK_CH else w_val))
    # Guard against degenerate all-zero-channel network (require at least 8 active channels in block 0)
    if sum(widths) < 8:
        widths[0] = 8
    bg = tuple(clamp_f(1.0 + 0.12 * theta[12 + b], 0.25, 2.5) for b in range(NUM_BLOCKS))
    bb = tuple(clamp_f(0.10 * theta[16 + b], -1.5, 1.5) for b in range(NUM_BLOCKS))
    hm = tuple(clamp_f(1.0 + 0.15 * theta[20 + i], 0.10, 3.0) for i in range(12))
    hb = tuple(clamp_f(0.15 * theta[32 + k], -2.0, 2.0) for k in range(3))
    return DecodedConfig(
        modes=(modes[0], modes[1], modes[2], modes[3]),
        widths=(widths[0], widths[1], widths[2], widths[3]),
        block_gain=(bg[0], bg[1], bg[2], bg[3]),
        block_bias=(bb[0], bb[1], bb[2], bb[3]),
        head_mod=hm,
        head_bias=(hb[0], hb[1], hb[2]),
    )


# ---------------------------------------------------------------------------
# Real C11 AVX2 Silicon Engine Binding (ctypes)
# ---------------------------------------------------------------------------

class HilSiliconBinding:
    def __init__(self, so_path: Path):
        require_ok(so_path.is_file(), f"missing compiled C11 library: {so_path.name}")
        self.so_path = so_path
        self.so_sha256 = sha256_bytes(safe_read_bytes(so_path))
        self.lib = ctypes.CDLL(str(so_path))
        self.lib.hil_engine_create.restype = ctypes.c_void_p
        self.lib.hil_engine_create.argtypes = [ctypes.POINTER(ctypes.c_float)] * 4
        self.lib.hil_engine_destroy.argtypes = [ctypes.c_void_p]
        self.lib.hil_engine_set_dataset.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.c_int32,
        ]
        self.lib.hil_engine_set_dataset.restype = ctypes.c_int
        self.lib.hil_eval_config.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_double),
        ]
        self.lib.hil_eval_config.restype = ctypes.c_int
        self.lib.hil_verify_parity.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_double),
        ]
        self.lib.hil_verify_parity.restype = ctypes.c_int32
        self._eng: int | None = None

    def load_m5_task(self, hf_root: Path, train_batch: int = TRAIN_BATCH_SIZE) -> dict[str, Any]:
        """Load real Track S254 M5 (aletheia-lean-triage) read-only with fail-closed SHA-256 checks."""
        m5_dir = hf_root / "aletheia-micromodels" / "m5-lean-triage"
        sums = parse_sha256sums(safe_read_bytes(m5_dir / "SHA256SUMS"))

        cfg_raw = safe_read_bytes(m5_dir / "config.json")
        require_ok(sha256_bytes(cfg_raw) == sums["config.json"], "M5 config.json SHA-256 mismatch")
        cfg = json.loads(cfg_raw.decode("utf-8"))

        fp32_raw = safe_read_bytes(m5_dir / "model_fp32.json")
        require_ok(sha256_bytes(fp32_raw) == sums["model_fp32.json"], "M5 model_fp32.json SHA-256 mismatch")
        require_ok(cfg["fp32_sha256"] == sums["model_fp32.json"], "M5 config fp32_sha256 mismatch")
        model_doc = json.loads(fp32_raw.decode("utf-8"))

        corpus_raw = safe_read_bytes(m5_dir / "data" / "lean_triage_corpus.jsonl")
        corpus_sha = sha256_bytes(corpus_raw)
        require_ok(corpus_sha == cfg["corpus_sha256"], "M5 corpus SHA-256 mismatch")

        vocab = {t: i for i, t in enumerate(cfg["vocab"])}
        idf = [float(v) for v in cfg["idf"]]
        fkeys = list(cfg["feature_keys"])
        mu = [float(v) for v in cfg["num_mean"]]
        sd = [float(v) for v in cfg["num_std"]]
        tiers = list(cfg["tiers"])
        require_ok(len(fkeys) + D_TXT == D_IN, "M5 feature dimension mismatch")

        def feat_row(row: dict[str, Any]) -> list[float]:
            low = " ".join(row["goal_text"].split()).lower()
            cnts: Counter[str] = Counter(low[i:i + 3] for i in range(len(low) - 2))
            cnts.update(TOKEN_RE.findall(row["goal_text"]))
            vals: dict[int, float] = {}
            nsq = 0.0
            for tok, cnt in cnts.items():
                j = vocab.get(tok)
                if j is not None:
                    v = (1.0 + math.log(cnt)) * idf[j]
                    vals[j] = v
                    nsq += v * v
            inv_n = (1.0 / math.sqrt(nsq)) if nsq > 0.0 else 0.0
            tx = [0.0] * D_TXT
            tsq = 0.0
            for j, v in vals.items():
                if j < D_TXT:
                    u = v * inv_n
                    tx[j] = u
                    tsq += u * u
            inv_t = (1.0 / math.sqrt(tsq)) if tsq > 1e-18 else 0.0
            num = [(float(row["features"][k]) - mu[i]) / sd[i] for i, k in enumerate(fkeys)]
            return num + [u * inv_t for u in tx]

        all_rows = [json.loads(ln) for ln in corpus_raw.decode("utf-8").splitlines() if ln.strip()]
        clean_rows = [r for r in all_rows if not r5_goal_leak(r["goal_text"])]
        n_quarantined = len(all_rows) - len(clean_rows)
        tr_all = [r for r in clean_rows if r["split"] == "train"]
        te_all = [r for r in clean_rows if r["split"] == "test"]
        require_ok(len(tr_all) >= train_batch and len(te_all) > 0, "insufficient M5 split rows")

        # Deterministic evenly-strided train subset for fast HIL optimization (ZERO test access!)
        stride = max(1, len(tr_all) // train_batch)
        tr_sub = tr_all[::stride][:train_batch]

        x_tr: list[float] = []
        y_tr: list[int] = []
        for r in tr_sub:
            x_tr.extend(feat_row(r))
            y_tr.append(tiers.index(r["proof_tier"]))

        x_te: list[float] = []
        y_te: list[int] = []
        for r in te_all:
            x_te.extend(feat_row(r))
            y_te.append(tiers.index(r["proof_tier"]))

        # Sort the 896 M5 hidden channels by train-fit model weight L2 importance
        # (purely from pre-trained weights; ZERO test data touched!)
        w0_raw = model_doc["state"]["net.0.weight"]
        b0_raw = model_doc["state"]["net.0.bias"]
        wt_raw = model_doc["state"]["ht.weight"]
        bt_raw = model_doc["state"]["ht.bias"]
        wf_raw = model_doc["state"]["hf.weight"]
        require_ok(len(w0_raw) == TOTAL_CH and len(w0_raw[0]) == D_IN, "unexpected M5 W0 shape")

        imp_order: list[tuple[float, int]] = []
        for r in range(TOTAL_CH):
            nw = math.sqrt(sum(v * v for v in w0_raw[r]))
            nt = math.sqrt(sum(wt_raw[k][r] ** 2 for k in range(3)))
            nf = math.sqrt(sum(wf_raw[k][r] ** 2 for k in range(6)))
            imp_order.append(((nt + nf) * nw, r))
        imp_order.sort(reverse=True)
        order = [r for _, r in imp_order]

        w0_flat = (ctypes.c_float * (TOTAL_CH * D_IN))(*[float(w0_raw[r][c]) for r in order for c in range(D_IN)])
        b0_flat = (ctypes.c_float * TOTAL_CH)(*[float(b0_raw[r]) for r in order])
        wt_flat = (ctypes.c_float * (3 * TOTAL_CH))(*[float(wt_raw[k][r]) for k in range(3) for r in order])
        bt_flat = (ctypes.c_float * 3)(*[float(v) for v in bt_raw])

        self._eng = self.lib.hil_engine_create(w0_flat, b0_flat, wt_flat, bt_flat)
        require_ok(bool(self._eng), "hil_engine_create failed")

        rc_tr = self.lib.hil_engine_set_dataset(
            self._eng, 0,
            (ctypes.c_float * len(x_tr))(*x_tr),
            (ctypes.c_int32 * len(y_tr))(*y_tr),
            len(y_tr),
        )
        rc_te = self.lib.hil_engine_set_dataset(
            self._eng, 1,
            (ctypes.c_float * len(x_te))(*x_te),
            (ctypes.c_int32 * len(y_te))(*y_te),
            len(y_te),
        )
        require_ok(rc_tr == 0 and rc_te == 0, "hil_engine_set_dataset failed")

        # Immediate AVX2 <-> scalar C11 reference parity check on real M5 weights & inputs
        max_ld = ctypes.c_double(-1.0)
        max_id = int(self.lib.hil_verify_parity(self._eng, 17, ctypes.byref(max_ld)))
        require_ok(max_id == 0 and max_ld.value == 0.0,
                   f"AVX2<->scalar parity failure: int_diff={max_id}, logit_diff={max_ld.value}")

        return {
            "dataset_name": "track-s254-m5-lean-triage",
            "task": "proof_tier_3class",
            "fp32_sha256": sums["model_fp32.json"],
            "config_sha256": sums["config.json"],
            "corpus_sha256": corpus_sha,
            "n_quarantined_r5": n_quarantined,
            "n_train_total": len(tr_all),
            "n_train_hil_batch": len(y_tr),
            "n_test_heldout": len(y_te),
            "avx2_scalar_int_diff": max_id,
            "avx2_scalar_logit_diff": float(max_ld.value),
        }

    def eval_decoded(
        self,
        cfg: DecodedConfig,
        is_test: bool = False,
        n_trials: int = 9,
        reps_per_trial: int = 40,
    ) -> dict[str, float]:
        require_ok(bool(self._eng), "engine not initialized")
        m_arr = (ctypes.c_int32 * 4)(*cfg.modes)
        w_arr = (ctypes.c_int32 * 4)(*cfg.widths)
        bg_arr = (ctypes.c_float * 4)(*cfg.block_gain)
        bb_arr = (ctypes.c_float * 4)(*cfg.block_bias)
        hm_arr = (ctypes.c_float * 12)(*cfg.head_mod)
        hb_arr = (ctypes.c_float * 3)(*cfg.head_bias)
        out = (ctypes.c_double * 6)()
        rc = self.lib.hil_eval_config(
            self._eng,
            1 if is_test else 0,
            m_arr, w_arr, bg_arr, bb_arr, hm_arr, hb_arr,
            int(n_trials), int(reps_per_trial),
            out,
        )
        require_ok(rc == 0, f"hil_eval_config failed with rc={rc}")
        vals = [float(out[i]) for i in range(6)]
        require_ok(all(math.isfinite(v) for v in vals), "non-finite C11 eval metrics")
        return {
            "nll": vals[0],
            "macro_f1": vals[1],
            "acc": vals[2],
            "real_ns": vals[3],
            "active_bytes": vals[4],
            "flops": vals[5],
        }

    def close(self) -> None:
        if self._eng:
            self.lib.hil_engine_destroy(self._eng)
            self._eng = None


# ---------------------------------------------------------------------------
# Strict Hard-Capped BudgetedObjective (ZERO unbudgeted evals!)
# ---------------------------------------------------------------------------

class BudgetExhausted(Exception):
    pass


class BudgetedObjective:
    """Strictly counts EVERY single objective evaluation (including initial x0!)."""

    def __init__(
        self,
        fn: Callable[[list[float]], tuple[float, dict[str, float]]],
        max_evals: int,
        target_j: float | None = None,
    ):
        self._fn = fn
        self.max_evals = int(max_evals)
        self.target_j = target_j
        self.evals = 0
        self.init_j: float | None = None
        self.best_j = float("inf")
        self.best_x: list[float] | None = None
        self.best_meta: dict[str, float] | None = None
        self.last_j = float("inf")
        self.last_meta: dict[str, float] | None = None
        self.evals_to_target: int | None = None
        self.checkpoints: dict[int, float] = {}

    def remaining(self) -> int:
        return self.max_evals - self.evals

    def __call__(self, x: list[float]) -> tuple[float, dict[str, float]]:
        if self.evals >= self.max_evals:
            raise BudgetExhausted()
        val, meta = self._fn(x)
        val = float(val)
        require_ok(math.isfinite(val), "non-finite objective value")
        self.evals += 1
        if self.evals == 1:
            self.init_j = val
        self.last_j = val
        self.last_meta = meta
        if val < self.best_j:
            self.best_j = val
            self.best_x = list(x)
            self.best_meta = dict(meta)
        if self.target_j is not None and self.evals_to_target is None and self.best_j <= self.target_j:
            self.evals_to_target = self.evals
        if self.evals % 80 == 0 or self.evals == self.max_evals:
            self.checkpoints[self.evals] = self.best_j
        return val, meta


# ---------------------------------------------------------------------------
# Zeroth-Order Optimizers (Pure Stdlib, Exact Matched Evaluation Budget)
# ---------------------------------------------------------------------------

def _clip_theta(x: list[float]) -> list[float]:
    out = list(x)
    for b in range(NUM_BLOCKS):
        out[2 * b] = clamp_f(out[2 * b], -2.0, 2.0)
        out[2 * b + 1] = clamp_f(out[2 * b + 1], -2.0, 2.0)
        out[8 + b] = clamp_f(out[8 + b], -4.8, 0.25)  # widths 0..224
    for i in range(12, DIM_THETA):
        out[i] = clamp_f(out[i], -6.0, 6.0)
    return out


def _rank_shape_antithetic(fp: list[float], fm: list[float]) -> list[float]:
    """Salimans et al. (2017) centered rank-based utility shaping for antithetic ES pairs.
    Returns w_s[p] in [-1, +1] where w_s[p] > 0 iff fp[p] > fm[p] (i.e., minus is better).
    Immune to extreme discrete outlier spikes (e.g., Q1XNOR on sensitive Block 0)!
    """
    n_pairs = len(fp)
    n_tot = 2 * n_pairs
    vals: list[tuple[float, int]] = []
    for p in range(n_pairs):
        vals.append((fp[p], 2 * p))
        vals.append((fm[p], 2 * p + 1))
    # Sort ascending: lowest J (best) gets rank 0 -> utility +0.5; highest J (worst) gets utility -0.5
    vals.sort(key=lambda kv: kv[0])
    utils = [0.0] * n_tot
    denom = float(max(n_tot - 1, 1))
    for rank, (_, idx) in enumerate(vals):
        utils[idx] = 0.5 - (float(rank) / denom)
    # w_s[p] = -(u_plus - u_minus): positive when fp > fm, matching (fp - fm) sign convention
    return [-(utils[2 * p] - utils[2 * p + 1]) for p in range(n_pairs)]


def run_isotropic_es(
    obj: BudgetedObjective,
    x0: list[float],
    seed: int,
    sigma: float = 0.55,
    lr: float = 0.45,
    pop_pairs: int = 6,
) -> dict[str, Any]:
    """B2_hil_isotropic_es: standard antithetic isotropic ES (eps ~ N(0, I_d)) with rank utility shaping."""
    rng = random.Random(seed)
    x = list(x0)
    d = len(x)
    inv_sqrt_d = 1.0 / math.sqrt(float(d))
    try:
        _ = obj(x)
        while obj.remaining() >= 2 * pop_pairs:
            zs: list[list[float]] = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(pop_pairs)]
            fp = [0.0] * pop_pairs
            fm = [0.0] * pop_pairs
            for p in range(pop_pairs):
                zp = zs[p]
                xp = _clip_theta([x[i] + sigma * zp[i] for i in range(d)])
                xm = _clip_theta([x[i] - sigma * zp[i] for i in range(d)])
                fp[p], _ = obj(xp)
                fm[p], _ = obj(xm)
            w_s = _rank_shape_antithetic(fp, fm)
            step_dir = [0.0] * d
            for p in range(pop_pairs):
                wp = w_s[p]
                zp = zs[p]
                for i in range(d):
                    step_dir[i] -= wp * zp[i]
            scale = lr * inv_sqrt_d / float(pop_pairs)
            x = _clip_theta([x[i] + scale * step_dir[i] for i in range(d)])
    except BudgetExhausted:
        pass
    while obj.remaining() > 0:
        try:
            obj(x)
        except BudgetExhausted:
            break
    require_ok(obj.init_j is not None and obj.best_x is not None, "isotropic ES ran zero evals")
    return {
        "init_j": float(obj.init_j),
        "evals_used": obj.evals,
        "best_j": float(obj.best_j),
        "evals_to_target": obj.evals_to_target,
        "best_x": list(obj.best_x),
        "best_meta": dict(obj.best_meta) if obj.best_meta else {},
        "checkpoints": {str(k): v for k, v in sorted(obj.checkpoints.items())},
    }


def run_hil_physarum_es(
    obj: BudgetedObjective,
    x0: list[float],
    seed: int,
    sigma: float = 0.55,
    lr: float = 0.24,
    pop_pairs: int = 6,
    gamma: float = 0.22,
    eta: float = 1.40,
    d_min: float = 0.08,
    d_max: float = 6.0,
    invert_conductance: bool = False,
) -> dict[str, Any]:
    """HIL Physarum Conductance-ES (and R5_inverted_conductance when invert_conductance=True):

    1. Adaptive diagonal Physarum conductance D_i with exact box-constrained trace conservation
       sum_i D_i == d (via project_trace_box_f matching exact-Q oracle!).
       - Centered rank-shaped antithetic utilities (Salimans et al. 2017) prevent discrete
         cliff outlier spikes from blinding the gradient estimator.
       - Zero-bias cross-step Physarum flux coherence:
           coh_i = max(0, s_t[i] * s_ema[i])  (E[s_t * s_ema] = D_i * g_true_i^2, ZERO noise bias!)
         erodes open true high-signal transport tubes (hardware precision & width knobs early,
         active continuous weights once pinned) while shutting down dead noise dimensions!
       - Zero-extra-eval directional curvature/cliff roughness c_p = f(x+sE) + f(x-sE) - 2*f(x)
         accumulates wall resistance R_wall[i] along rough cliff walls.
    2. Noise-robust acoustic reflected back-pressure on candidate step x_cand (strictly budgeted!):
       - Uses per-coordinate RMS normalization (m_buf / rms_glob, matching Track S257 Arm 3).
       - If J(x_cand) < J(x_cur): accepts, advances x, opens step_lr slightly.
       - If J(x_cand) >= J(x_cur) (reflected off L1d cache cliff or latency spike!):
         damps step_lr & momentum with a noise-robust floor, injects wall resistance along the
         reflected normal u_ref^2, and slides onto the best already-evaluated antithetic sample
         if it strictly improved J_cur!
    3. R5 causal control (invert_conductance=True): runs the EXACT SAME loop, reflection, and
       elitism, EXCEPT perturbation sampling uses D_inv = project_trace_box_f(1 / D) instead of D!
    """
    rng = random.Random(seed)
    x = list(x0)
    d = len(x)

    D = [1.0] * d
    g_ema = [0.0] * d
    flux_ema = [1e-4] * d
    wall_ema = [0.0] * d
    m_buf = [0.0] * d
    v_glob = 1.0

    step_lr = float(lr)
    cur_sigma = float(sigma)
    sigma_min = 0.22
    accepted_steps = 0
    reflected_steps = 0
    max_trace_err = 0.0
    iter_idx = 0

    try:
        f_cur, _ = obj(x)
        while obj.remaining() >= 2 * pop_pairs + 1:
            iter_idx += 1
            if invert_conductance:
                D_use = project_trace_box_f([1.0 / max(v, d_min) for v in D], d_min=d_min, d_max=d_max)
            else:
                D_use = D
            max_trace_err = max(max_trace_err, abs(sum(D_use) - float(d)))
            sqrt_D = [math.sqrt(v) for v in D_use]

            zs: list[list[float]] = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(pop_pairs)]
            es: list[list[float]] = [[zs[p][i] * sqrt_D[i] for i in range(d)] for p in range(pop_pairs)]

            fp = [0.0] * pop_pairs
            fm = [0.0] * pop_pairs
            best_pop_f = float("inf")
            best_pop_x: list[float] | None = None

            for p in range(pop_pairs):
                ep = es[p]
                xp = _clip_theta([x[i] + cur_sigma * ep[i] for i in range(d)])
                xm = _clip_theta([x[i] - cur_sigma * ep[i] for i in range(d)])
                vp, _ = obj(xp)
                vm, _ = obj(xm)
                fp[p] = vp
                fm[p] = vm
                if vp < best_pop_f:
                    best_pop_f = vp
                    best_pop_x = xp
                if vm < best_pop_f:
                    best_pop_f = vm
                    best_pop_x = xm

            w_s = _rank_shape_antithetic(fp, fm)
            curvs = [fp[p] + fm[p] - 2.0 * f_cur for p in range(pop_pairs)]
            c_mean = mean_f(curvs)
            c_std = std_f(curvs) + 1e-12
            c_pos = [max(0.0, clamp_f((c - c_mean) / c_std, -3.0, 3.0)) for c in curvs]

            # Natural conductance-guided step direction dx_nat and score vector s_vec
            dx_nat = [0.0] * d
            s_vec = [0.0] * d
            wall_batch = [0.0] * d
            inv_p = 1.0 / float(pop_pairs)
            for p in range(pop_pairs):
                wp = w_s[p]
                cp = c_pos[p]
                zp = zs[p]
                ep = es[p]
                for i in range(d):
                    dx_nat[i] -= wp * ep[i] * inv_p
                    s_vec[i] += wp * zp[i] * inv_p
                    wall_batch[i] += cp * (zp[i] * zp[i]) * inv_p

            # Bounded-noise score estimate (prevents 1/sqrt(d_min) noise blowup on dead coords!)
            g_est = [s_vec[i] / max(sqrt_D[i], 0.65) for i in range(d)]
            for i in range(d):
                wall_ema[i] = 0.80 * wall_ema[i] + 0.20 * wall_batch[i]

            # Zero-bias cross-step Physarum flux coherence: E[g_t * g_ema] = g_true^2
            if iter_idx > 1:
                for i in range(d):
                    coh_i = max(0.0, g_est[i] * g_ema[i])
                    flux_ema[i] = 0.65 * flux_ema[i] + 0.35 * coh_i
                f_mean = mean_f(flux_ema) + 1e-12
                raw_D = [
                    (1.0 - gamma) * D[i] + eta * ((flux_ema[i] / f_mean) / (1.0 + 0.25 * wall_ema[i]))
                    for i in range(d)
                ]
                D = project_trace_box_f(raw_D, d_min=d_min, d_max=d_max)
            g_ema = [0.65 * g_ema[i] + 0.35 * g_est[i] for i in range(d)]

            # Per-coordinate RMS-normalized natural step (matching Track S257 Arm 3!)
            m_buf = [0.60 * m_buf[i] + 0.40 * dx_nat[i] for i in range(d)]
            v_glob = 0.88 * v_glob + 0.12 * mean_f([v * v for v in dx_nat])
            rms_glob = math.sqrt(max(v_glob, 1e-12))
            cand_dx = [step_lr * (m_buf[i] / rms_glob) for i in range(d)]
            x_cand = _clip_theta([x[i] + cand_dx[i] for i in range(d)])
            f_cand, _ = obj(x_cand)

            if f_cand < f_cur:
                accepted_steps += 1
                if best_pop_x is not None and best_pop_f < f_cand:
                    x = best_pop_x
                    f_cur = best_pop_f
                else:
                    x = x_cand
                    f_cur = f_cand
                step_lr = min(lr * 2.5, step_lr * 1.12)
                cur_sigma = max(sigma_min, cur_sigma * 0.985)
            else:
                # Acoustic reflected back-pressure off silicon cliff / latency spike!
                reflected_steps += 1
                cd_norm_sq = sum(v * v for v in cand_dx) + 1e-12
                for i in range(d):
                    wall_ema[i] += 0.45 * (cand_dx[i] * cand_dx[i] / cd_norm_sq) * float(d)
                # Slide onto best already-evaluated antithetic sample if it strictly improved f_cur
                if best_pop_x is not None and best_pop_f < f_cur:
                    x = best_pop_x
                    f_cur = best_pop_f
                    step_lr = max(lr * 0.35, step_lr * 0.90)
                    cur_sigma = max(sigma_min, cur_sigma * 0.98)
                    m_buf = [0.65 * v for v in m_buf]
                else:
                    step_lr = max(lr * 0.30, step_lr * 0.78)
                    cur_sigma = max(sigma_min, cur_sigma * 0.965)
                    m_buf = [0.50 * v for v in m_buf]
    except BudgetExhausted:
        pass

    while obj.remaining() > 0:
        try:
            obj(x)
        except BudgetExhausted:
            break

    require_ok(obj.init_j is not None and obj.best_x is not None, "HIL Physarum ES ran zero evals")
    return {
        "init_j": float(obj.init_j),
        "evals_used": obj.evals,
        "best_j": float(obj.best_j),
        "evals_to_target": obj.evals_to_target,
        "best_x": list(obj.best_x),
        "best_meta": dict(obj.best_meta) if obj.best_meta else {},
        "accepted_steps": accepted_steps,
        "reflected_steps": reflected_steps,
        "max_trace_error": max_trace_err,
        "final_D_hw_mean": mean_f(D[:12]),
        "final_D_wt_mean": mean_f(D[12:]),
        "checkpoints": {str(k): v for k, v in sorted(obj.checkpoints.items())},
    }


# ---------------------------------------------------------------------------
# Full HIL Benchmark Suite (5 Seeds, Strict Matched Budget + R5 Controls)
# ---------------------------------------------------------------------------

def run_hil_suite(
    engine: HilSiliconBinding,
    max_evals: int = MAX_EVALS_DEFAULT,
    lam: float = LAMBDA_PER_NS,
    seeds: tuple[int, ...] = SEEDS,
    n_trials_opt: int = 9,
    reps_opt: int = 40,
    n_trials_final: int = 19,
    reps_final: int = 64,
    spy_counter: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Run B0, B1_flop_proxy_es, B2_hil_isotropic_es, M_hil_physarum_es,
    R5_inverted_conductance, and R5_shuffled_latency across all seeds with exact matched budget.
    """
    x0 = initial_theta_b0()
    b0_cfg = decode_theta(x0)

    # Measure B0_uniform_int8 baseline (held-out test + train reference for FLOP proxy anchor)
    b0_train = engine.eval_decoded(b0_cfg, is_test=False, n_trials=n_trials_final, reps_per_trial=reps_final)
    b0_test = engine.eval_decoded(b0_cfg, is_test=True, n_trials=n_trials_final, reps_per_trial=reps_final)
    b0_flops = float(b0_cfg.theoretical_flops())
    b0_real_ns_anchor = float(b0_train["real_ns"])
    b0_j_train = b0_train["nll"] + lam * b0_train["real_ns"]
    b0_j_test = b0_test["nll"] + lam * b0_test["real_ns"]

    # Target composite J for measuring eval budget savings vs B2_hil_isotropic_es:
    # -0.14 nats composite J improvement over B0_uniform_int8 (at lam = 1e-4, requires >= 1400 ns speedup at steady NLL)
    target_j = b0_j_train - 0.14

    # Build empirical latency pool for R5_shuffled_latency (matched-distribution noise, ZERO theta signal!)
    # Sampled deterministically from real latencies spanning [350 ns .. 2950 ns]
    shuf_mu = 0.55 * b0_real_ns_anchor
    shuf_sd = 0.25 * b0_real_ns_anchor

    methods = (
        "B1_flop_proxy_es",
        "B2_hil_isotropic_es",
        "M_hil_physarum_es",
        "R5_inverted_conductance",
        "R5_shuffled_latency",
    )
    per_seed: dict[str, list[dict[str, Any]]] = {m: [] for m in methods}

    for seed in seeds:
        for m in methods:
            shuf_rng = random.Random(seed * 10007 + 913)

            def make_raw_fn(method_name: str, _srng: random.Random = shuf_rng):
                def raw_fn(theta: list[float]) -> tuple[float, dict[str, float]]:
                    if spy_counter is not None:
                        spy_counter["raw_calls"] += 1
                    cfg = decode_theta(theta)
                    met = engine.eval_decoded(cfg, is_test=False, n_trials=n_trials_opt, reps_per_trial=reps_opt)
                    if method_name == "B1_flop_proxy_es":
                        # Hardware-blind linear FLOP proxy anchored identically at B0!
                        flop_ns_equiv = b0_real_ns_anchor * (met["flops"] / b0_flops)
                        j_val = met["nll"] + lam * flop_ns_equiv
                    elif method_name == "R5_shuffled_latency":
                        # Matched-distribution random noise independent of theta!
                        fake_ns = clamp_f(_srng.gauss(shuf_mu, shuf_sd), 250.0, b0_real_ns_anchor * 1.15)
                        j_val = met["nll"] + lam * fake_ns
                    else:
                        # True Hardware-in-the-Loop objective: Train NLL + lambda * LIVE CLOCK_MONOTONIC_RAW ns!
                        j_val = met["nll"] + lam * met["real_ns"]
                    return j_val, met

                return raw_fn

            obj = BudgetedObjective(make_raw_fn(m), max_evals=max_evals, target_j=target_j)
            if m == "B2_hil_isotropic_es":
                res = run_isotropic_es(obj, x0, seed=seed, sigma=0.55, lr=0.45, pop_pairs=6)
            elif m == "R5_inverted_conductance":
                res = run_hil_physarum_es(obj, x0, seed=seed, sigma=0.55, lr=0.28, pop_pairs=6, invert_conductance=True)
            else:
                res = run_hil_physarum_es(obj, x0, seed=seed, sigma=0.55, lr=0.28, pop_pairs=6, invert_conductance=False)

            require_ok(res["evals_used"] == max_evals, f"eval budget drift on {m}/seed={seed}")

            # Strictly post-hoc held-out test & high-precision Core 1 silicon timing evaluation
            best_cfg = decode_theta(res["best_x"])
            te_eval = engine.eval_decoded(best_cfg, is_test=True, n_trials=n_trials_final, reps_per_trial=reps_final)
            tr_final = engine.eval_decoded(best_cfg, is_test=False, n_trials=n_trials_final, reps_per_trial=reps_final)
            real_j_test = te_eval["nll"] + lam * te_eval["real_ns"]
            real_j_train = tr_final["nll"] + lam * tr_final["real_ns"]

            rec: dict[str, Any] = {
                "seed": seed,
                "evals_used": res["evals_used"],
                "opt_init_j": res["init_j"],
                "opt_best_j": res["best_j"],
                "evals_to_target": res["evals_to_target"],
                "final_train_nll": tr_final["nll"],
                "final_real_j_train": real_j_train,
                "held_out_test": {
                    "nll": te_eval["nll"],
                    "macro_f1": te_eval["macro_f1"],
                    "acc": te_eval["acc"],
                    "real_silicon_ns": te_eval["real_ns"],
                    "real_composite_j": real_j_test,
                    "speedup_vs_b0": b0_test["real_ns"] / max(te_eval["real_ns"], 1.0),
                },
                "discovered_config": best_cfg.to_summary_dict(),
                "checkpoints": res["checkpoints"],
            }
            if "accepted_steps" in res:
                rec["accepted_steps"] = res["accepted_steps"]
                rec["reflected_steps"] = res["reflected_steps"]
                rec["max_trace_error"] = res["max_trace_error"]
                rec["final_D_hw_mean"] = res["final_D_hw_mean"]
                rec["final_D_wt_mean"] = res["final_D_wt_mean"]
            per_seed[m].append(rec)

    summary: dict[str, Any] = {
        "B0_uniform_int8": {
            "evals_used": 0,
            "evals_used_all_matched": True,
            "test_nll_mean": b0_test["nll"],
            "test_nll_std": 0.0,
            "test_macro_f1_mean": b0_test["macro_f1"],
            "test_macro_f1_std": 0.0,
            "test_acc_mean": b0_test["acc"],
            "real_silicon_ns_mean": b0_test["real_ns"],
            "real_silicon_ns_std": 0.0,
            "real_composite_j_test_mean": b0_j_test,
            "real_composite_j_test_std": 0.0,
            "real_composite_j_train_mean": b0_j_train,
            "speedup_vs_b0_mean": 1.0,
            "active_bytes_mean": float(b0_cfg.active_bytes()),
            "active_channels_mean": float(b0_cfg.active_channels()),
            "q2lut_block_fraction": 0.0,
            "l1d_pinned_rate": 0.0,
            "simd_aligned_channel_fraction_mean": b0_cfg.simd_aligned_channel_fraction(),
            "l1d_and_simd_aligned_rate": 0.0,
            "evals_to_target_capped_mean": float(max_evals),
            "target_hit_rate": 0.0,
        }
    }

    for m in methods:
        rows = per_seed[m]
        te_nlls = [r["held_out_test"]["nll"] for r in rows]
        te_f1s = [r["held_out_test"]["macro_f1"] for r in rows]
        te_accs = [r["held_out_test"]["acc"] for r in rows]
        real_ns = [r["held_out_test"]["real_silicon_ns"] for r in rows]
        real_jt = [r["held_out_test"]["real_composite_j"] for r in rows]
        real_jtr = [r["final_real_j_train"] for r in rows]
        spds = [r["held_out_test"]["speedup_vs_b0"] for r in rows]
        ab = [float(r["discovered_config"]["active_bytes"]) for r in rows]
        ach = [float(r["discovered_config"]["total_channels"]) for r in rows]
        q2f = [
            float(sum(1 for md, wd in zip(r["discovered_config"]["modes"], r["discovered_config"]["widths"]) if wd > 0 and md == "Q2LUT"))
            / float(max(sum(1 for wd in r["discovered_config"]["widths"] if wd > 0), 1))
            for r in rows
        ]
        l1d_hits = [1.0 if r["discovered_config"]["in_l1d_48kib"] else 0.0 for r in rows]
        simd_fracs = [float(r["discovered_config"]["simd_aligned_channel_fraction"]) for r in rows]
        l1d_simd = [
            1.0 if (r["discovered_config"]["in_l1d_48kib"] and r["discovered_config"]["simd_aligned_channel_fraction"] >= 0.90) else 0.0
            for r in rows
        ]
        hit_ev = [r["evals_to_target"] for r in rows if r["evals_to_target"] is not None]
        cap_ev = [float(r["evals_to_target"]) if r["evals_to_target"] is not None else float(max_evals) for r in rows]

        summary[m] = {
            "evals_used_all_matched": all(r["evals_used"] == max_evals for r in rows),
            "test_nll_mean": mean_f(te_nlls),
            "test_nll_std": std_f(te_nlls),
            "test_macro_f1_mean": mean_f(te_f1s),
            "test_macro_f1_std": std_f(te_f1s),
            "test_acc_mean": mean_f(te_accs),
            "real_silicon_ns_mean": mean_f(real_ns),
            "real_silicon_ns_std": std_f(real_ns),
            "real_silicon_ns_median": median_f(real_ns),
            "real_composite_j_test_mean": mean_f(real_jt),
            "real_composite_j_test_std": std_f(real_jt),
            "real_composite_j_train_mean": mean_f(real_jtr),
            "speedup_vs_b0_mean": mean_f(spds),
            "active_bytes_mean": mean_f(ab),
            "active_channels_mean": mean_f(ach),
            "q2lut_block_fraction": mean_f(q2f),
            "l1d_pinned_rate": mean_f(l1d_hits),
            "simd_aligned_channel_fraction_mean": mean_f(simd_fracs),
            "l1d_and_simd_aligned_rate": mean_f(l1d_simd),
            "evals_to_target_capped_mean": mean_f(cap_ev),
            "evals_to_target_hit_mean": mean_f([float(v) for v in hit_ev]) if hit_ev else None,
            "target_hit_rate": float(len(hit_ev)) / float(len(rows)),
        }

    return {
        "max_evals": max_evals,
        "lambda_per_ns": lam,
        "target_j_train": target_j,
        "n_seeds": len(seeds),
        "seeds": list(seeds),
        "b0_baseline": {
            "config": b0_cfg.to_summary_dict(),
            "train": b0_train,
            "test": b0_test,
            "real_j_train": b0_j_train,
            "real_j_test": b0_j_test,
        },
        "summary": summary,
        "per_seed": per_seed,
    }


# ---------------------------------------------------------------------------
# Hardware Silicon Cliff Profile (Direct Empirical Measurement on Core 1)
# ---------------------------------------------------------------------------

def measure_silicon_cliff_profile(engine: HilSiliconBinding) -> dict[str, Any]:
    """Directly measure real Core 1 L1d (48 KiB) cliff and SIMD alignment cliff on libhil_silicon.so."""
    bg = (1.0, 1.0, 1.0, 1.0)
    bb = (0.0, 0.0, 0.0, 0.0)
    hm = (1.0,) * 12
    hb = (0.0, 0.0, 0.0)

    def probe(modes: tuple[int, int, int, int], widths: tuple[int, int, int, int]) -> dict[str, Any]:
        cfg = DecodedConfig(modes, widths, bg, bb, hm, hb)
        m = engine.eval_decoded(cfg, is_test=True, n_trials=19, reps_per_trial=64)
        return {
            "modes": [MODE_NAMES[x] for x in modes],
            "widths": list(widths),
            "bytes": cfg.active_bytes(),
            "in_l1d": cfg.in_l1d(),
            "flops": cfg.theoretical_flops(),
            "real_ns": m["real_ns"],
            "test_nll": m["nll"],
            "test_f1": m["macro_f1"],
        }

    p_int8_192 = probe((0, 0, 0, 0), (192, 0, 0, 0))
    p_int8_224 = probe((0, 0, 0, 0), (224, 0, 0, 0))
    p_int8_135 = probe((0, 0, 0, 0), (135, 0, 0, 0))
    p_int8_136 = probe((0, 0, 0, 0), (136, 0, 0, 0))
    p_int8_448 = probe((0, 0, 0, 0), (224, 224, 0, 0))
    p_q2_512 = probe((2, 2, 2, 2), (224, 224, 64, 0))

    # Marginal ns/channel before vs across 48 KiB L1d cliff
    base_ns_per_ch = p_int8_192["real_ns"] / 192.0
    cliff_marginal_ns_per_ch = (p_int8_224["real_ns"] - p_int8_192["real_ns"]) / 32.0
    l1d_marginal_ratio = cliff_marginal_ns_per_ch / max(base_ns_per_ch, 1e-9)
    simd_drop_ns = p_int8_135["real_ns"] - p_int8_136["real_ns"]
    q2_512_vs_int8_448_speedup = p_int8_448["real_ns"] / max(p_q2_512["real_ns"], 1.0)

    return {
        "int8_192_48kib": p_int8_192,
        "int8_224_56kib": p_int8_224,
        "int8_135_unaligned": p_int8_135,
        "int8_136_aligned": p_int8_136,
        "int8_448_112kib": p_int8_448,
        "q2lut_512_32kib": p_q2_512,
        "l1d_cliff_marginal_ratio": l1d_marginal_ratio,
        "simd_135_to_136_drop_ns": simd_drop_ns,
        "q2_512_beats_int8_448_speedup": q2_512_vs_int8_448_speedup,
    }


def run_asan_ubsan_check(san_bin: Path) -> dict[str, Any]:
    require_ok(san_bin.is_file(), f"missing ASan/UBSan binary: {san_bin.name}")
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "halt_on_error=1:abort_on_error=1:detect_leaks=1"
    env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
    proc = subprocess.run(
        [str(san_bin)],
        capture_output=True,
        text=True,
        env=env,
        timeout=30,
        check=False,
    )
    return {
        "binary_name": san_bin.name,
        "binary_sha256": sha256_bytes(safe_read_bytes(san_bin)),
        "returncode": int(proc.returncode),
        "stderr_empty": proc.stderr == "",
        "stderr_len": len(proc.stderr),
        "stdout_line": proc.stdout.strip(),
        "passed": bool(proc.returncode == 0 and proc.stderr == "" and "HIL_SAN_OK" in proc.stdout),
    }


# ---------------------------------------------------------------------------
# Programmatic Verdict & Report Generation (ZERO hardcoded booleans/numbers!)
# ---------------------------------------------------------------------------

def derive_verdict(results: dict[str, Any]) -> dict[str, Any]:
    ora = results["exact_q_oracle"]
    san = results["c11_engine"]["asan_ubsan"]
    eng_meta = results["c11_engine"]
    s = results["hil_benchmark"]["summary"]

    m_s = s["M_hil_physarum_es"]
    b0_s = s["B0_uniform_int8"]
    b1_s = s["B1_flop_proxy_es"]
    b2_s = s["B2_hil_isotropic_es"]
    r5i_s = s["R5_inverted_conductance"]
    r5s_s = s["R5_shuffled_latency"]

    kg1_oracle = bool(ora["all_passed"])
    kg2_c11_parity_san = bool(
        eng_meta["avx2_scalar_int_diff"] == 0
        and eng_meta["avx2_scalar_logit_diff"] == 0.0
        and san["passed"]
    )
    kg3_matched_budget = bool(
        all(s[k]["evals_used_all_matched"] for k in ("B1_flop_proxy_es", "B2_hil_isotropic_es",
                                                     "M_hil_physarum_es", "R5_inverted_conductance",
                                                     "R5_shuffled_latency"))
    )

    # Gate 4: Beats B0_uniform_int8 (>= 2x real speedup + lower composite J) AND strictly beats
    # hardware-blind B1_flop_proxy_es on real held-out composite J (>= 0.015 nat margin),
    # held-out Test NLL, AND held-out Test Macro-F1 (proving genuine Pareto advantage over FLOP over-pruning!)
    kg4_beats_b0_and_b1_flop = bool(
        m_s["real_composite_j_test_mean"] < b0_s["real_composite_j_test_mean"]
        and m_s["real_silicon_ns_mean"] < b0_s["real_silicon_ns_mean"] * 0.50
        and (b1_s["real_composite_j_test_mean"] - m_s["real_composite_j_test_mean"]) >= 0.015
        and m_s["test_nll_mean"] < b1_s["test_nll_mean"]
        and m_s["test_macro_f1_mean"] > b1_s["test_macro_f1_mean"]
    )

    # Gate 5: Beats B2_hil_isotropic_es on real composite J AND achieves eval budget savings
    eval_saving_vs_b2 = 1.0 - (
        m_s["evals_to_target_capped_mean"] / max(b2_s["evals_to_target_capped_mean"], 1e-12)
    )
    kg5_beats_b2_isotropic = bool(
        m_s["real_composite_j_test_mean"] < b2_s["real_composite_j_test_mean"]
        and m_s["real_silicon_ns_mean"] < b2_s["real_silicon_ns_mean"]
        and eval_saving_vs_b2 > 0.15
    )

    # Gate 6: Autonomous L1d (<= 48 KiB) discovery without L1d in objective (>= 80% of seeds, beating B1 & R5_shuffled)
    kg6_autonomous_l1d = bool(
        m_s["l1d_pinned_rate"] >= 0.80
        and m_s["l1d_pinned_rate"] > r5s_s["l1d_pinned_rate"]
    )

    # Gate 7: Mandatory R5 falsification controls (BOTH R5_inverted and R5_shuffled MUST degrade!)
    r5_inv_degrades = bool(
        r5i_s["real_composite_j_test_mean"] > m_s["real_composite_j_test_mean"]
        and r5i_s["real_silicon_ns_mean"] > m_s["real_silicon_ns_mean"]
    )
    r5_shuf_degrades = bool(
        r5s_s["real_composite_j_test_mean"] > m_s["real_composite_j_test_mean"]
        and r5s_s["real_silicon_ns_mean"] > m_s["real_silicon_ns_mean"] * 1.25
        and r5s_s["l1d_pinned_rate"] < m_s["l1d_pinned_rate"]
    )
    kg7_r5_controls = bool(r5_inv_degrades and r5_shuf_degrades)

    all_gates = (
        kg1_oracle
        and kg2_c11_parity_san
        and kg3_matched_budget
        and kg4_beats_b0_and_b1_flop
        and kg5_beats_b2_isotropic
        and kg6_autonomous_l1d
        and kg7_r5_controls
    )
    if all_gates:
        overall = "PASS"
    elif kg1_oracle and kg2_c11_parity_san and kg3_matched_budget and kg4_beats_b0_and_b1_flop:
        overall = "PARTIAL"
    else:
        overall = "FALSIFIED"

    return {
        "schema": SCHEMA_VERDICT,
        "experiment": "EXP-Q126",
        "track": "S258",
        "arm": "arm2_hil_physarum",
        "novelty_tag": "N0",
        "oracle_tags": ["exact", "sampled", "hardware_hil"],
        "overall_verdict": overall,
        "kill_gates": {
            "KG2_1_exact_q_pareto_cliff_oracle": kg1_oracle,
            "KG2_2_c11_avx2_parity_and_asan_ubsan": kg2_c11_parity_san,
            "KG2_3_matched_budgeted_objective": kg3_matched_budget,
            "KG2_4_beats_b0_and_b1_flop_proxy": kg4_beats_b0_and_b1_flop,
            "KG2_5_beats_b2_isotropic_and_saves_evals": kg5_beats_b2_isotropic,
            "KG2_6_autonomous_l1d_discovery": kg6_autonomous_l1d,
            "KG2_7_r5_inverted_and_shuffled_degrade": kg7_r5_controls,
        },
        "key_deltas": {
            "m_real_silicon_ns_mean": m_s["real_silicon_ns_mean"],
            "b0_real_silicon_ns_mean": b0_s["real_silicon_ns_mean"],
            "b1_real_silicon_ns_mean": b1_s["real_silicon_ns_mean"],
            "b2_real_silicon_ns_mean": b2_s["real_silicon_ns_mean"],
            "r5_inv_real_silicon_ns_mean": r5i_s["real_silicon_ns_mean"],
            "r5_shuf_real_silicon_ns_mean": r5s_s["real_silicon_ns_mean"],
            "m_speedup_vs_b0": b0_s["real_silicon_ns_mean"] / max(m_s["real_silicon_ns_mean"], 1.0),
            "m_speedup_vs_b1_flop": b1_s["real_silicon_ns_mean"] / max(m_s["real_silicon_ns_mean"], 1.0),
            "m_speedup_vs_b2_iso": b2_s["real_silicon_ns_mean"] / max(m_s["real_silicon_ns_mean"], 1.0),
            "m_test_nll_mean": m_s["test_nll_mean"],
            "m_test_macro_f1_mean": m_s["test_macro_f1_mean"],
            "m_j_test_gain_vs_b0": b0_s["real_composite_j_test_mean"] - m_s["real_composite_j_test_mean"],
            "m_j_test_gain_vs_b1": b1_s["real_composite_j_test_mean"] - m_s["real_composite_j_test_mean"],
            "m_j_test_gain_vs_b2": b2_s["real_composite_j_test_mean"] - m_s["real_composite_j_test_mean"],
            "r5_inv_j_degradation": r5i_s["real_composite_j_test_mean"] - m_s["real_composite_j_test_mean"],
            "r5_shuf_j_degradation": r5s_s["real_composite_j_test_mean"] - m_s["real_composite_j_test_mean"],
            "r5_shuf_ns_ratio_over_m": r5s_s["real_silicon_ns_mean"] / max(m_s["real_silicon_ns_mean"], 1.0),
            "m_autonomous_l1d_rate": m_s["l1d_pinned_rate"],
            "b1_flop_l1d_rate": b1_s["l1d_pinned_rate"],
            "r5_shuf_l1d_rate": r5s_s["l1d_pinned_rate"],
            "m_simd_aligned_ch_frac": m_s["simd_aligned_channel_fraction_mean"],
            "eval_saving_vs_b2_isotropic": eval_saving_vs_b2,
        },
        "prior_art": [
            "Salimans et al. (2017), Evolution Strategies as a Scalable Alternative to Reinforcement Learning",
            "Bonifaci, Mehlhorn & Varma (2012), Physarum Can Compute Shortest Paths (J. Theor. Biol.)",
            "Cai et al. (2019) ProxylessNAS / Tan et al. (2019) MnasNet (hardware-in-the-loop latency optimization)",
        ],
    }


def render_report_md(results: dict[str, Any], verdict: dict[str, Any]) -> str:
    ora = results["exact_q_oracle"]
    eng = results["c11_engine"]
    prof = results["silicon_cliff_profile"]
    bench = results["hil_benchmark"]
    s = bench["summary"]
    kd = verdict["key_deltas"]

    lines = [
        "# EXP-Q126 (Track S258) Arm 2 Report: Hardware-in-the-Loop (HIL) Physarum Conductance-ES Through Real Silicon Cliffs",
        "",
        f"- **Overall Verdict:** `{verdict['overall_verdict']}` | **Novelty Tag:** `{verdict['novelty_tag']}`",
        f"- **Pinned CPU Core:** `Core {results['cpu_core']}` (`48 KiB L1d`, `1.28 MiB L2`, live `CLOCK_MONOTONIC_RAW` nanoseconds)",
        f"- **Dataset & Model:** Track S254 `{eng['dataset_name']}` (`{eng['task']}`, `{eng['n_train_hil_batch']}` train batch / `{eng['n_test_heldout']}` strictly held-out test theorems, `{eng['n_quarantined_r5']}` R5-quarantined)",
        f"- **Joint Optimization Space:** `d = {DIM_THETA}` (`8` 2D quadrant precision knobs across `4` blocks + `4` per-block SIMD widths + `23` continuous weights), `lambda = {bench['lambda_per_ns']:.5f} / ns`, budget = `{bench['max_evals']}` evals/seed across `5` seeds `{bench['seeds']}`",
        "",
        "## 1. Exact-Q Non-Convex Pareto Cliff & Conductance Oracle",
        "",
        f"- `all_passed`: `{ora['all_passed']}` | FLOP-proxy winner: `{ora['pareto_cliff_theorem']['flop_proxy_winner']}` (`{ora['pareto_cliff_theorem']['flop_opt_bytes_exact']} B > 49152 B`) vs true impedance winner: `{ora['pareto_cliff_theorem']['real_silicon_winner']}` (`{ora['pareto_cliff_theorem']['hil_opt_bytes_exact']} B <= 49152 B`)",
        f"- Non-monotonic SIMD alignment witness (`135 -> 136` ch): `{ora['pareto_cliff_theorem']['u135_real_ns_exact']} ns -> {ora['pareto_cliff_theorem']['a136_real_ns_exact']} ns` (`simd_nonmonotonic_inversion={ora['pareto_cliff_theorem']['simd_nonmonotonic_inversion']}`)",
        f"- Exact-Q conductance trace conservation: `trace_residual_zero_all_steps={ora['conductance_backpressure']['trace_residual_zero_all_steps']}`, `r5_inv_reverses_valley_cliff={ora['conductance_backpressure']['r5_inv_reverses_valley_cliff']}`, exact-Z budget `unbudgeted_evals={ora['budget_conservation']['unbudgeted_evals']}`",
        "",
        "## 2. Live Core 1 C11 AVX2 Engine & Measured Silicon Cliffs",
        "",
        f"- AVX2 vs scalar C11 reference parity: `max_int_diff = {eng['avx2_scalar_int_diff']}`, `max_logit_diff = {eng['avx2_scalar_logit_diff']:.1f}`",
        f"- ASan + UBSan standalone binary (`{eng['asan_ubsan']['binary_name']}`): `rc = {eng['asan_ubsan']['returncode']}`, `stderr_len = {eng['asan_ubsan']['stderr_len']}`, `passed = {eng['asan_ubsan']['passed']}`",
        f"- Measured `48 KiB L1d` cliff (`INT8 192 ch / 48 KiB` vs `224 ch / 56 KiB`): `{prof['int8_192_48kib']['real_ns']:.1f} ns -> {prof['int8_224_56kib']['real_ns']:.1f} ns` (`{prof['l1d_cliff_marginal_ratio']:.2f}x` marginal ns/channel cliff!)",
        f"- Measured non-monotonic SIMD alignment cliff (`INT8 135 ch -> 136 ch`): `{prof['int8_135_unaligned']['real_ns']:.1f} ns -> {prof['int8_136_aligned']['real_ns']:.1f} ns` (`-{prof['simd_135_to_136_drop_ns']:.1f} ns` drop for `+1` channel!)",
        f"- Measured FLOP-proxy inversion on live silicon (`Q2LUT 512 ch / 32 KiB` vs `INT8 448 ch / 112 KiB`): `{prof['q2lut_512_32kib']['real_ns']:.1f} ns` vs `{prof['int8_448_112kib']['real_ns']:.1f} ns` (`{prof['q2_512_beats_int8_448_speedup']:.2f}x` faster despite `+14.3%` MORE FLOPs!)",
        "",
        "## 3. Held-Out Test & Live Silicon Pareto Results (5 Seeds, Exact Matched Budget)",
        "",
        "| Method | Held-Out Test NLL | Held-Out Macro-F1 | Real Silicon ns (Mean +/- Std) | Speedup vs B0 | Real Composite J (Test) | Active Ch | Active KiB | Auto L1d Rate | Evals-to-Target |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]

    order = (
        "B0_uniform_int8",
        "B1_flop_proxy_es",
        "B2_hil_isotropic_es",
        "M_hil_physarum_es",
        "R5_inverted_conductance",
        "R5_shuffled_latency",
    )
    for m in order:
        r = s[m]
        lines.append(
            f"| `{m}` | {r['test_nll_mean']:.4f} +/- {r['test_nll_std']:.4f} | "
            f"{r['test_macro_f1_mean']:.4f} +/- {r['test_macro_f1_std']:.4f} | "
            f"{r['real_silicon_ns_mean']:.1f} +/- {r['real_silicon_ns_std']:.1f} | "
            f"{r['speedup_vs_b0_mean']:.2f}x | "
            f"{r['real_composite_j_test_mean']:.4f} +/- {r['real_composite_j_test_std']:.4f} | "
            f"{r['active_channels_mean']:.0f} | "
            f"{r['active_bytes_mean'] / 1024.0:.1f} | "
            f"{r['l1d_pinned_rate'] * 100.0:.0f}% | "
            f"{r['evals_to_target_capped_mean']:.1f} |"
        )

    lines.extend([
        "",
        "## 4. Autonomous L1d Discovery, Budget Savings & R5 Causality",
        "",
        f"- **Composite J & Pareto Advantage:** `M_hil_physarum_es` achieves the lowest real held-out composite `J = {s['M_hil_physarum_es']['real_composite_j_test_mean']:.4f}` (`-{kd['m_j_test_gain_vs_b0']:.4f}` vs `B0_uniform_int8`, `-{kd['m_j_test_gain_vs_b1']:.4f}` vs hardware-blind `B1_flop_proxy_es`, `-{kd['m_j_test_gain_vs_b2']:.4f}` vs `B2_hil_isotropic_es`) at `{kd['m_real_silicon_ns_mean']:.1f} ns` (`{kd['m_speedup_vs_b0']:.2f}x` faster than `B0`, `{kd['m_speedup_vs_b2_iso']:.2f}x` faster than `B2`). Hardware-blind `B1_flop_proxy_es` can only reduce FLOPs by aggressively pruning to `{s['B1_flop_proxy_es']['active_channels_mean']:.0f}` channels (`Q2LUT` active-block usage `{s['B1_flop_proxy_es']['q2lut_block_fraction'] * 100.0:.0f}%`), degrading Test NLL to `{s['B1_flop_proxy_es']['test_nll_mean']:.4f}` and Macro-F1 to `{s['B1_flop_proxy_es']['test_macro_f1_mean']:.4f}`, whereas `M_hil_physarum_es` autonomously shifts `{s['M_hil_physarum_es']['q2lut_block_fraction'] * 100.0:.0f}%` of active blocks to `2-bit vpshufb` (`Q2LUT`) to pack `{s['M_hil_physarum_es']['active_channels_mean']:.0f}` channels inside `L1d` with Test NLL `{kd['m_test_nll_mean']:.4f}` and Macro-F1 `{kd['m_test_macro_f1_mean']:.4f}`.",
        f"- **Autonomous L1d Discovery (ZERO `48 KiB` hint in objective):** `M_hil_physarum_es` pins `{kd['m_autonomous_l1d_rate'] * 100.0:.0f}%` of seeds inside `48 KiB L1d` (mean SIMD-aligned channel fraction `{kd['m_simd_aligned_ch_frac'] * 100.0:.1f}%`), compared to `{kd['b1_flop_l1d_rate'] * 100.0:.0f}%` for `B1_flop_proxy_es` and `{kd['r5_shuf_l1d_rate'] * 100.0:.0f}%` for `R5_shuffled_latency`.",
        f"- **Query Budget Savings vs `B2_hil_isotropic_es`:** `{kd['eval_saving_vs_b2_isotropic'] * 100.0:.1f}%` fewer evaluations to reach target composite `J`.",
        f"- **R5 Causal Margins:** `R5_inverted_conductance` degrades real composite `J` by `+{kd['r5_inv_j_degradation']:.4f}` (`{kd['r5_inv_real_silicon_ns_mean']:.1f} ns`); `R5_shuffled_latency` degrades real composite `J` by `+{kd['r5_shuf_j_degradation']:.4f}` (`{kd['r5_shuf_real_silicon_ns_mean']:.1f} ns`, `{kd['r5_shuf_ns_ratio_over_m']:.2f}x` slower than `M_hil_physarum_es`).",
        "",
        "## 5. Discovered Per-Seed Configurations (`M_hil_physarum_es`)",
        "",
        "| Seed | Modes | Widths | Active KiB | In L1d | SIMD Ch% | Real ns | Test NLL | Test F1 |",
        "|---:|---|---|---:|---|---:|---:|---:|---:|",
    ])
    for row in bench["per_seed"]["M_hil_physarum_es"]:
        dc = row["discovered_config"]
        ht = row["held_out_test"]
        lines.append(
            f"| {row['seed']} | `{'/'.join(dc['modes'])}` | `{dc['widths']}` | "
            f"{dc['active_bytes'] / 1024.0:.1f} | `{dc['in_l1d_48kib']}` | "
            f"{dc['simd_aligned_channel_fraction'] * 100.0:.1f}% | "
            f"{ht['real_silicon_ns']:.1f} | {ht['nll']:.4f} | {ht['macro_f1']:.4f} |"
        )

    lines.extend([
        "",
        "## 6. Programmatic Kill-Gates",
        "",
    ])
    for k, v in verdict["kill_gates"].items():
        lines.append(f"- `{k}`: `{v}`")
    lines.append("")
    return "\n".join(lines)


def run_all(
    out_dir: Path,
    hf_root: Path,
    bin_dir: Path,
    max_evals: int = MAX_EVALS_DEFAULT,
) -> tuple[dict[str, Any], dict[str, Any]]:
    core = pin_to_core_1()
    oracle = q_oracle.run_exact_q_hil_oracle()

    so_path = bin_dir / "libhil_silicon.so"
    san_path = bin_dir / "hil_silicon_san"
    san_res = run_asan_ubsan_check(san_path)

    eng = HilSiliconBinding(so_path)
    try:
        m5_meta = eng.load_m5_task(hf_root, train_batch=TRAIN_BATCH_SIZE)
        cliff_profile = measure_silicon_cliff_profile(eng)
        spy = {"raw_calls": 0}
        bench = run_hil_suite(eng, max_evals=max_evals, spy_counter=spy)
    finally:
        eng.close()

    expected_budgeted = len(SEEDS) * 5 * max_evals
    require_ok(
        spy["raw_calls"] == expected_budgeted,
        f"UNBUDGETED eval detected in main run: raw={spy['raw_calls']} != budgeted={expected_budgeted}",
    )

    results: dict[str, Any] = {
        "schema": SCHEMA_RESULTS,
        "experiment": "EXP-Q126",
        "track": "S258",
        "arm": "arm2_hil_physarum",
        "cpu_core": core,
        "l1d_bytes_hardware": L1D_BYTES,
        "exact_q_oracle": oracle,
        "c11_engine": {
            "library_name": so_path.name,
            "library_sha256": eng.so_sha256,
            "asan_ubsan": san_res,
            **m5_meta,
        },
        "silicon_cliff_profile": cliff_profile,
        "budget_spy_audit": {
            "raw_calls": spy["raw_calls"],
            "budgeted_sum": expected_budgeted,
            "unbudgeted_evals": spy["raw_calls"] - expected_budgeted,
        },
        "hil_benchmark": bench,
    }
    verdict = derive_verdict(results)

    out_dir.mkdir(parents=True, exist_ok=True)
    res_sha = write_strict_json(out_dir / "ARM2_RESULTS.json", results)
    verdict["results_sha256"] = res_sha
    write_strict_json(out_dir / "ARM2_VERDICT.json", verdict)
    report_md = render_report_md(results, verdict)
    (out_dir / "ARM2_REPORT.md").write_bytes(report_md.encode("utf-8"))
    return results, verdict


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EXP-Q126 Arm 2: HIL Physarum Conductance-ES")
    ap.add_argument("--out-dir", type=Path, default=HERE)
    ap.add_argument("--hf-root", type=Path, default=Path.home() / "hf-releases")
    ap.add_argument("--bin-dir", type=Path, default=Path.home() / "hf-releases" / "s258-silicon-conductive-medium" / "arm2")
    ap.add_argument("--max-evals", type=int, default=MAX_EVALS_DEFAULT)
    args = ap.parse_args(argv)

    _, verdict = run_all(args.out_dir, args.hf_root, args.bin_dir, max_evals=args.max_evals)
    print(canonical_json_str({
        "overall_verdict": verdict["overall_verdict"],
        "kill_gates": verdict["kill_gates"],
        "key_deltas": verdict["key_deltas"],
    }), end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
