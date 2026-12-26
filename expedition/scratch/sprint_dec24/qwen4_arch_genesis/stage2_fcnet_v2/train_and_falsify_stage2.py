#!/usr/bin/env python3
"""Stage-2 RTX 3080 Training & Falsification Harness for FC-Net v2 (Post-Blinded-R2 Hardened).

Closes ALL R1 blockers (B1-B13) AND ALL R2 defects (R2-1..R2-11) + actionable N* notes:
  - R2-1/R2-2/R2-3/R2-4: Subnormal-safe stored-center enclosures, attention-length-N FP64
    accumulation bound, log-domain upward dropped-mass bound (immune to exp underflow), and
    full independent verifier checking ub, retained m_lb, dropped-mass inequality, & FP64 ref.
  - R2-5: Fixed B*T causal normalization for Qwen4MiniQSA indexer aux (0.0 complete-Qwen aux leak).
  - R2-6/R2-7: Preserves & validates ALL timed-window decode outputs (5 x 128) against certified
    replay; verified 0 scalar-extract & 0 nonzero ops across ALL 6 decode paths via TorchDispatchMode.
  - R2-8/R2-9: Immutable protocol-dimension & derived-metric recomputation in KG-V2-1..4
    (30/30 verified-PASS-fixture mutations rejected!), exact relative VRAM (zero +1e-3 slack),
    and complete decoupling of equal-work collection from equal-time wall-clock stopping.
  - R2-10/R2-11: 512 MiB allocator headroom + physical device VRAM <= 6144 MiB enforced across
    train/eval/decode; unique run_id binding, required seeds 370+371, guarded run_rc propagation,
    and fail-closed bounded post-exit finalizer that NEVER certifies incomplete/failed/stale runs.

Strict H4=0, offline-only (HF_HUB_OFFLINE=1), 0 bare asserts (3x R4 byte-identical, RO-FS safe).
"""

from __future__ import annotations

import argparse
import copy
import ctypes
import ctypes.util
import fcntl
import gc
import hashlib
import json
import math
import os
import pathlib
import random
import sys
import threading
import time
import weakref
from typing import Any, Callable

import torch
from torch.nn import functional as F
from torch.utils._python_dispatch import TorchDispatchMode

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from architecture_v2 import (  # noqa: E402
    STAGE2_ARMS,
    ClusteredCertifiedArchive,
    FCNetV2,
    FCNetV2Config,
    FCNetV2Stream,
    LlamaRoPE,
    LlamaStream,
    Qwen4Mini,
    Qwen4MiniMoE,
    Qwen4MiniStream,
    StaticFCNetV2Decoder,
    StaticLlamaDecoder,
    _NoTF32,
    build_arm_v2,
    charged_train_macs_per_seq_v2,
    count_params,
    eim1_slow_clock_slack_diagnostic,
    require,
    safe_l2_norm_upper,
)

WIKITEXT_DIR = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/"
    "snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1"
)
WIKITEXT_TRAIN_SHA = "e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7"
WIKITEXT_VAL_SHA = "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
CORE_ARMS = list(STAGE2_ARMS)
IGNORE_INDEX = -100
PARAM_PARITY_MAX_REL = 0.0005      # N6: 0.05% strict parity
EQ_WORK_FLOP_TOL = 0.0005          # B10: <= 0.05% equal-work FLOP budget tolerance
E2E_SPARSE_LOGIT_MAX_ERR = 0.25    # B3: preregistered end-to-end sparse final-logit cap
GRAPH_EAGER_LOGIT_MAX_ERR = 0.15   # B5: preregistered graph-vs-eager final-logit cap
VRAM_CAP_MIB = 6144.0
VRAM_ALLOC_HEADROOM_MIB = 512.0    # R2-10: reserve 512 MiB for CUDA context/workspaces -> 5632 MiB allocator cap
VRAM_ALLOC_CEILING_MIB = VRAM_CAP_MIB - VRAM_ALLOC_HEADROOM_MIB
POST_EXIT_VRAM_CAP_MIB = 50.0
IMMUTABLE_STAGE2_SEEDS = ("370", "371")
EXPECTED_TASK_NAMES = (
    "recall_exact",
    "recall_fuzzy",
    "copy_uniform",
    "copy_struct",
    "state_parity",
    "state_nonabelian",
    "arith_binary",
    "arith_decimal",
)
EXPECTED_KILL_GATES = (
    "KG_V2_1_core_and_ood_quality",
    "KG_V2_2_induction_and_carry",
    "KG_V2_3_pruning_speed_and_vram",
    "KG_V2_4_integrity_and_soundness",
)
DEFAULT_PROTOCOL = {
    "prefill_len": 4096,
    "decode_steps": 128,
    "n_repeats": 5,
    "slot_seconds": 140.0,
    "seq_len": 256,
    "batch_size": 16,
}


def safe_max_finite(a: float, b: float) -> float:
    """NaN-safe max: NEVER conceals NaN/Inf."""
    if not (math.isfinite(a) and math.isfinite(b)):
        return float("nan")
    return a if a >= b else b


def _is_strict_bool(v: Any) -> bool:
    return isinstance(v, bool)


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _finite_in_range(v: Any, lo: float, hi: float) -> bool:
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return False
    fv = float(v)
    return math.isfinite(fv) and (lo <= fv <= hi)


def _finite_pos(v: Any) -> bool:
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return False
    fv = float(v)
    return math.isfinite(fv) and (fv > 0.0)


def expected_fc_v2_pruning_limits(
    prefill_len: int,
    decode_steps: int,
    frame_size: int = 4,
    min_keep_clusters: int = 2,
) -> tuple[int, int, int, int]:
    """R2-8 Fix: Exact (total_causal_evals, cert_queries, live_tail_evals, max_prunable_evals) for fc_net_v2."""
    total_causal = 0
    total_queries = 0
    live_tail = 0
    total_head_queries = 0
    for k in range(decode_steps):
        t = prefill_len + k
        tot_tok = prefill_len + k + 1
        fired = (t % frame_size) == (frame_size - 1)
        n_heads_step = 8 + (2 if fired else 0)
        total_causal += n_heads_step * tot_tok
        live_tail += n_heads_step * (k + 1)
        total_head_queries += n_heads_step
        total_queries += 2 + (1 if fired else 0)
    eligible_clustered = total_causal - live_tail
    min_retained_clustered = min(prefill_len, min_keep_clusters) * total_head_queries if prefill_len > 0 else 0
    max_prunable = max(0, eligible_clustered - min_retained_clustered)
    return total_causal, total_queries, live_tail, max_prunable


def expected_fc_v2_decode_counts(prefill_len: int, decode_steps: int, frame_size: int = 4) -> tuple[int, int]:
    """R2-8 Fix: Exact expected (total_causal_token_evals, local_cert_queries_checked) for fc_net_v2."""
    total_causal, total_queries, _, _ = expected_fc_v2_pruning_limits(prefill_len, decode_steps, frame_size=frame_size)
    return total_causal, total_queries


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_writable_output_path(path: pathlib.Path) -> None:
    """B13 Fix: Validate output path writability BEFORE starting GPU training."""
    path.parent.mkdir(parents=True, exist_ok=True)
    probe = path.with_suffix(path.suffix + ".write_probe")
    try:
        probe.write_text("ok\n")
        probe.unlink()
    except OSError as exc:
        raise RuntimeError(f"B13 output path not writable: {path} ({exc})") from exc


def atomic_write_json(path: pathlib.Path, obj: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
    payload = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    with tmp.open("w", encoding="utf-8") as f:
        f.write(payload)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def load_wikitext_bytes(split: str = "train", verify_hash: bool = True) -> bytes:
    fname = f"{split}-00000-of-00001.parquet"
    path = WIKITEXT_DIR / fname
    require(path.exists(), f"Missing offline WikiText-2 parquet: {path}")
    if verify_hash:
        expected = WIKITEXT_TRAIN_SHA if split == "train" else WIKITEXT_VAL_SHA
        got = sha256_file(path)
        require(got == expected, f"WikiText-2 {split} SHA mismatch: {got} != {expected}")
    import pyarrow.parquet as pq

    table = pq.read_table(path, columns=["text"])
    return "\n".join(table["text"].to_pylist()).encode("utf-8")


# ---------------------------------------------------------------------------
# Anti-Cheat & Extrapolating Synthetic Suite (1x=256 -> 4x=1024)
# ---------------------------------------------------------------------------


def _pad_and_mask(seq: list[int], mask_pos: set[int], length: int) -> tuple[list[int], list[int]]:
    require(len(seq) <= length + 1, f"seq too long: {len(seq)} > {length + 1}")
    padded = seq + [255] * (length + 1 - len(seq))
    inp = padded[:length]
    tgt = [padded[t + 1] if (t in mask_pos and t + 1 < len(seq)) else IGNORE_INDEX for t in range(length)]
    return inp, tgt


def gen_semantic_recall(rng: random.Random, length: int, fuzzy: bool) -> tuple[list[int], list[int]]:
    n_rec = max(2, min(16, length // 32))
    seq = [240 + (1 if fuzzy else 0)]
    mask_pos: set[int] = set()
    keys: list[list[int]] = []
    while len(keys) < n_rec:
        cand = [rng.randrange(1, 200) for _ in range(8)]
        if all(sum(a != b for a, b in zip(cand, k)) >= 4 for k in keys):
            keys.append(cand)
    vals = [rng.randrange(1, 200) for _ in range(n_rec)]
    for k, v in zip(keys, vals):
        seq.extend(k)
        seq.append(v)
        seq.append(238)
    query_budget = n_rec * 10
    gap = max(4, length + 1 - len(seq) - query_budget)
    seq.extend(rng.randrange(200, 235) for _ in range(gap))
    order = list(range(n_rec))
    rng.shuffle(order)
    for idx in order:
        q = list(keys[idx])
        if fuzzy:
            mut_pos = rng.randrange(8)
            q[mut_pos] = (q[mut_pos] + rng.randrange(1, 199)) % 200
        seq.extend(q)
        mask_pos.add(len(seq) - 1)
        seq.append(vals[idx])
        seq.append(239)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_copy(rng: random.Random, length: int, structured: bool) -> tuple[list[int], list[int]]:
    m = max(16, length // 4)
    if structured:
        alphabet = [10, 32, 32, 32, 9, 58] + list(range(97, 115))
        src = [rng.choice(alphabet) for _ in range(m)]
    else:
        src = [rng.randrange(1, 200) for _ in range(m)]
    cue_len = 6
    gap = max(4, length + 1 - 1 - 2 * m)
    seq = [242 + (1 if structured else 0)] + src + [rng.randrange(200, 235) for _ in range(gap)] + src[:cue_len]
    mask_pos: set[int] = set()
    for b in src[cue_len:]:
        mask_pos.add(len(seq) - 1)
        seq.append(b)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_state_tracking(rng: random.Random, length: int, non_abelian: bool) -> tuple[list[int], list[int]]:
    seq = [244 + (1 if non_abelian else 0)]
    state = 0
    n_bits = max(16, length - 2)
    for _ in range(n_bits):
        bit = rng.randrange(2)
        seq.append(bit)
        if non_abelian:
            if bit == 0:
                state = (state + 1) % 4
            else:
                state = 1 if state == 0 else (0 if state == 1 else state)
        else:
            state ^= bit
    mask_pos = {len(seq) - 1}
    seq.append(16 + state)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_arithmetic(rng: random.Random, length: int, decimal_ascii: bool) -> tuple[list[int], list[int]]:
    seq = [246 + (1 if decimal_ascii else 0)]
    mask_pos: set[int] = set()
    if not decimal_ascii:
        width = max(8, (length - 4) // 2)
        a = (1 << width) - 1 if rng.randrange(8) == 0 else rng.getrandbits(width)
        b = 1 if a == (1 << width) - 1 else rng.getrandbits(width)
        s = a + b
        for j in range(width + 1):
            sym = (((a >> j) & 1) << 1) + ((b >> j) & 1)
            seq.append(sym)
            mask_pos.add(len(seq) - 1)
            seq.append(4 + ((s >> j) & 1))
    else:
        w = max(4, (length - 6) // 3)
        a = rng.randrange(10 ** w)
        b = rng.randrange(10 ** w)
        prompt = f"{a:0{w}d}+{b:0{w}d}=".encode("ascii")
        ans = f"{a + b:0{w + 1}d}".encode("ascii")
        seq.extend(prompt)
        for ch in ans:
            mask_pos.add(len(seq) - 1)
            seq.append(ch)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def sample_lm_window(raw: bytes, rng: random.Random, length: int) -> tuple[list[int], list[int]]:
    start = rng.randrange(0, len(raw) - length - 1)
    chunk = list(raw[start : start + length + 1])
    return chunk[:-1], chunk[1:]


def make_mixed_batch(raw_train: bytes, rng: random.Random, batch_size: int, length: int, device: torch.device) -> tuple[torch.Tensor, torch.Tensor]:
    require(batch_size >= 1, f"batch_size must be >= 1, got {batch_size}")
    inps, tgts = [], []
    n_lm = max(1, batch_size // 2) if batch_size > 1 else 1
    for _ in range(n_lm):
        x, y = sample_lm_window(raw_train, rng, length)
        inps.append(x)
        tgts.append(y)
    gens = [
        lambda r, l: gen_semantic_recall(r, l, False),
        lambda r, l: gen_semantic_recall(r, l, True),
        lambda r, l: gen_copy(r, l, False),
        lambda r, l: gen_copy(r, l, True),
        lambda r, l: gen_state_tracking(r, l, False),
        lambda r, l: gen_state_tracking(r, l, True),
        lambda r, l: gen_arithmetic(r, l, False),
        lambda r, l: gen_arithmetic(r, l, True),
    ]
    for i in range(batch_size - n_lm):
        x, y = gens[i % len(gens)](rng, length)
        inps.append(x)
        tgts.append(y)
    order = list(range(batch_size))
    rng.shuffle(order)
    x_t = torch.tensor([inps[i] for i in order], dtype=torch.long, device=device)
    y_t = torch.tensor([tgts[i] for i in order], dtype=torch.long, device=device)
    return x_t, y_t


@torch.no_grad()
def evaluate_model(
    model: torch.nn.Module,
    raw_val: bytes,
    seed: int,
    device: torch.device,
    lengths: tuple[int, ...] = (256, 1024),
    n_lm_windows: int = 32,
    n_task_examples: int = 16,
    eval_batch_size: int = 8,
) -> dict[str, Any]:
    model.eval()
    results: dict[str, Any] = {}
    task_defs = {
        "recall_exact": lambda r, l: gen_semantic_recall(r, l, False),
        "recall_fuzzy": lambda r, l: gen_semantic_recall(r, l, True),
        "copy_uniform": lambda r, l: gen_copy(r, l, False),
        "copy_struct": lambda r, l: gen_copy(r, l, True),
        "state_parity": lambda r, l: gen_state_tracking(r, l, False),
        "state_nonabelian": lambda r, l: gen_state_tracking(r, l, True),
        "arith_binary": lambda r, l: gen_arithmetic(r, l, False),
        "arith_decimal": lambda r, l: gen_arithmetic(r, l, True),
    }
    eim1_slack = None
    for length in lengths:
        lm_loss_sum, lm_toks = 0.0, 0
        lm_inps, lm_tgts = [], []
        for w in range(n_lm_windows):
            st = w * (length + 1)
            if st + length + 1 > len(raw_val):
                break
            chunk = list(raw_val[st : st + length + 1])
            lm_inps.append(chunk[:-1])
            lm_tgts.append(chunk[1:])
        for s in range(0, len(lm_inps), eval_batch_size):
            x = torch.tensor(lm_inps[s : s + eval_batch_size], dtype=torch.long, device=device)
            y = torch.tensor(lm_tgts[s : s + eval_batch_size], dtype=torch.long, device=device)
            if isinstance(model, FCNetV2) and model.compiler is not None and s == 0 and eim1_slack is None:
                logits, _, tr = model(x, return_trace=True)
                eim1_slack = eim1_slow_clock_slack_diagnostic(tr["release_positions"], frame_size=model.cfg.frame_size)
            else:
                logits, _ = model(x)
            ce_val = float(F.cross_entropy(logits.reshape(-1, 256).float(), y.reshape(-1), reduction="sum").item())
            require(math.isfinite(ce_val), f"Non-finite eval LM loss at length={length}")
            lm_loss_sum += ce_val
            lm_toks += int(y.numel())
        results[f"lm_nats_{length}"] = lm_loss_sum / max(1, lm_toks)
        results[f"lm_bpb_{length}"] = results[f"lm_nats_{length}"] / math.log(2.0)

        rng = random.Random(10000 + seed + length)
        accs = {}
        for tname, fn in task_defs.items():
            inps, tgts = [], []
            for _ in range(n_task_examples):
                xi, yi = fn(rng, length)
                inps.append(xi)
                tgts.append(yi)
            correct, total = 0, 0
            for s in range(0, len(inps), eval_batch_size):
                x = torch.tensor(inps[s : s + eval_batch_size], dtype=torch.long, device=device)
                y = torch.tensor(tgts[s : s + eval_batch_size], dtype=torch.long, device=device)
                logits, _ = model(x)
                require(bool(torch.isfinite(logits).all().item()), f"Non-finite eval logits on {tname}")
                preds = logits.argmax(dim=-1)
                valid = y != IGNORE_INDEX
                correct += int((preds[valid] == y[valid]).sum().item())
                total += int(valid.sum().item())
            accs[tname] = correct / max(1, total)
        results[f"tasks_{length}"] = accs
        results[f"macro_acc_{length}"] = sum(accs.values()) / len(accs)
    if eim1_slack is not None:
        results["eim1_slow_clock_slack"] = eim1_slack
    return results


def _measure_device_vram_mib(device: torch.device) -> tuple[float, float, float]:
    """B13 + R2-10 Fix: Return (max_allocated_mib, max_reserved_mib, physical_device_used_mib)."""
    if device.type != "cuda":
        return 0.0, 0.0, 0.0
    torch.cuda.synchronize()
    alloc = torch.cuda.max_memory_allocated(device) / (1024 ** 2)
    res = torch.cuda.max_memory_reserved(device) / (1024 ** 2)
    free_b, total_b = torch.cuda.mem_get_info(device)
    used = (total_b - free_b) / (1024 ** 2)
    return float(alloc), float(res), float(used)


class _NvmlMemoryStruct(ctypes.Structure):
    _fields_ = [("total", ctypes.c_ulonglong), ("free", ctypes.c_ulonglong), ("used", ctypes.c_ulonglong)]


def _make_nvml_sampler(device: torch.device) -> tuple[Callable[[], float], float] | None:
    """R2-10 Fix: Out-of-band NVML physical VRAM sampler returning (sample_fn, initial_reading) without discarding probe."""
    if device.type != "cuda":
        return None
    lib_name = ctypes.util.find_library("nvidia-ml")
    if not lib_name:
        return None
    try:
        lib = ctypes.CDLL(lib_name)
        if lib.nvmlInit_v2() != 0:
            return None
        vis = os.environ.get("CUDA_VISIBLE_DEVICES", "0").split(",")
        local_idx = 0 if device.index is None else int(device.index)
        tok = vis[local_idx].strip() if local_idx < len(vis) else str(local_idx)
        handle = ctypes.c_void_p()
        if tok.isdigit():
            rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(int(tok)), ctypes.byref(handle))
        else:
            rc = lib.nvmlDeviceGetHandleByUUID(tok.encode("utf-8"), ctypes.byref(handle))
        if rc != 0:
            return None

        def _sample() -> float:
            mem = _NvmlMemoryStruct()
            if lib.nvmlDeviceGetMemoryInfo(handle, ctypes.byref(mem)) != 0:
                return float("nan")
            return float(mem.used) / float(1024 ** 2)

        initial_val = _sample()
        return _sample, initial_val
    except Exception:
        return None


class _PhysicalVRAMMonitor:
    """R2-10 Fix: Continuous high-frequency (50 Hz) physical VRAM sampler with fail-closed shutdown."""

    def __init__(
        self,
        device: torch.device,
        interval_s: float = 0.02,
        sample_fn: Callable[[], float] | None = None,
        stop_timeout_s: float = 2.0,
    ) -> None:
        self.device = device
        self.interval_s = float(interval_s)
        self.stop_timeout_s = float(stop_timeout_s)
        self._lock = threading.Lock()
        self._stop_ev = threading.Event()
        self._paused = threading.Event()
        self._thread: threading.Thread | None = None
        self._stopped: bool = False
        self.shutdown_timed_out: bool = False
        self._peak_mib: float = 0.0
        self.sample_count: int = 0
        if sample_fn is not None:
            self._sample_fn = sample_fn
            self.backend = "injected"
        elif device.type == "cuda":
            nvml_pair = _make_nvml_sampler(device)
            if nvml_pair is not None:
                self._sample_fn, init_val = nvml_pair
                self.backend = "nvml"
                self._record_value(init_val)
            else:
                def _cuda_mem_info() -> float:
                    free_b, total_b = torch.cuda.mem_get_info(device)
                    return float(total_b - free_b) / float(1024 ** 2)

                self._sample_fn = _cuda_mem_info
                self.backend = "cuda_mem_get_info"
        else:
            self._sample_fn = lambda: 0.0
            self.backend = "cpu_noop"

    def _record_value(self, val: Any) -> float:
        if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)) or float(val) < 0.0:
            fv = float("nan")
        else:
            fv = float(val)
        with self._lock:
            self.sample_count += 1
            self._peak_mib = safe_max_finite(self._peak_mib, fv)
            return self._peak_mib

    def sample_now(self) -> float:
        try:
            v = self._sample_fn()
        except Exception:
            v = float("nan")
        return self._record_value(v)

    def _loop(self) -> None:
        while not self._stop_ev.is_set():
            if not self._paused.is_set():
                self.sample_now()
            self._stop_ev.wait(self.interval_s)

    def start(self) -> "_PhysicalVRAMMonitor":
        with self._lock:
            self._stopped = False
        self.sample_now()
        self._stop_ev.clear()
        self._thread = threading.Thread(target=self._loop, name="phys-vram-mon", daemon=True)
        self._thread.start()
        return self

    def pause(self) -> None:
        self._paused.set()

    def resume(self) -> None:
        self._paused.clear()
        self.sample_now()

    def stop(self) -> float:
        """R2-10 Fix: Idempotent fail-closed shutdown — checks thr.is_alive() and permanently poisons peak to NaN if worker hangs!"""
        with self._lock:
            if self._stopped:
                return self._peak_mib
            self._stopped = True
            thr = self._thread
            self._thread = None
        self._stop_ev.set()
        if thr is not None:
            thr.join(timeout=self.stop_timeout_s)
            if thr.is_alive():
                with self._lock:
                    self.shutdown_timed_out = True
                    self._peak_mib = float("nan")
                return float("nan")
        return self.sample_now()

    def peak_mib(self) -> float:
        with self._lock:
            return self._peak_mib


def _safe_vram_max(*vals: float) -> float:
    """R2-10 Fix: NaN-poisoning non-negative max (NEVER silently discards NaN/Inf/negative samples!)."""
    acc = 0.0
    for v in vals:
        if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(float(v)) or float(v) < 0.0:
            return float("nan")
        acc = safe_max_finite(acc, float(v))
    return acc


def _enforce_phase_vram(phase: str, arm: str, alloc_mib: float, res_mib: float, dev_used_mib: float) -> None:
    """R2-10 Fix: Enforce allocator ceiling <= 5632 MiB AND physical device VRAM <= 6144 MiB separately."""
    require(
        _finite_in_range(alloc_mib, 0.0, VRAM_ALLOC_CEILING_MIB)
        and _finite_in_range(res_mib, 0.0, VRAM_ALLOC_CEILING_MIB)
        and _finite_in_range(dev_used_mib, 0.0, VRAM_CAP_MIB),
        f"R2-10 {phase} VRAM violation on {arm}: alloc={alloc_mib:.1f}, res={res_mib:.1f} (cap={VRAM_ALLOC_CEILING_MIB}), physical={dev_used_mib:.1f} (cap={VRAM_CAP_MIB})",
    )


def _validate_timed_outputs(
    timed_logits: torch.Tensor,
    timed_out_ids: torch.Tensor,
    diag_logits: torch.Tensor,
    timed_cert_ok: torch.Tensor | None = None,
) -> dict[str, Any]:
    """R2-6 Fix: Validate EVERY timed-window output directly against finite checks, repeatability, & certified replay."""
    tl_f = timed_logits.detach().float().cpu()
    ti_c = timed_out_ids.detach().cpu()
    dg_f = diag_logits.detach().float().cpu()
    timed_all_finite = bool(torch.isfinite(tl_f).all().item())
    diag_all_finite = bool(torch.isfinite(dg_f).all().item())
    timed_cert_all_ok = True if timed_cert_ok is None else bool(timed_cert_ok.detach().cpu().all().item())
    if not (timed_all_finite and diag_all_finite):
        return {
            "timed_all_finite": timed_all_finite,
            "timed_cert_all_ok": timed_cert_all_ok,
            "timed_repeat_max_diff": float("nan"),
            "timed_vs_diag_max_diff": float("nan"),
            "timed_argmax_match": 0.0,
        }
    rep_diff = float((tl_f - tl_f[:1]).abs().max().item()) if tl_f.shape[0] > 1 else 0.0
    diag_diff = float((tl_f[0] - dg_f).abs().max().item())
    exp_ids = dg_f.argmax(dim=-1).unsqueeze(0).expand_as(ti_c)
    argmax_match = float((ti_c == exp_ids).to(torch.float64).mean().item())
    return {
        "timed_all_finite": timed_all_finite,
        "timed_cert_all_ok": timed_cert_all_ok,
        "timed_repeat_max_diff": rep_diff,
        "timed_vs_diag_max_diff": diag_diff,
        "timed_argmax_match": argmax_match,
    }


@torch.no_grad()
def benchmark_decode_eager_or_sparse(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
    prefill_len: int = 4096,
    decode_steps: int = 128,
    n_repeats: int = 5,
    certified_delta: float = 0.0,
) -> dict[str, Any]:
    """B3 + B4 + B12 + R2-6 + R2-7 Fix: Zero-host-sync timed decode preserving ALL timed outputs for verification."""
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    cont = prefix[prefill_len : prefill_len + decode_steps]
    cont_t = torch.tensor(cont, dtype=torch.long, device=device)
    model_dtype = model.embed.weight.dtype
    vocab_size = int(model.embed.weight.shape[0])

    if device.type == "cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)

    t0 = time.perf_counter()
    if arm in ("fc_static_deep", "fc_v2_no_comp", "fc_net_v2"):
        require(isinstance(model, FCNetV2), "expected FCNetV2")
        base_stream = FCNetV2Stream(model, certified_delta=certified_delta)
        base_stream.prefill(prefix[:prefill_len])
    elif arm == "llama":
        require(isinstance(model, LlamaRoPE), "expected LlamaRoPE")
        base_stream = LlamaStream(model)
        inp = torch.tensor([prefix[:prefill_len]], dtype=torch.long, device=device)
        model(inp, kv_caches=base_stream.caches, offset=0)
        base_stream.t = prefill_len
    else:
        require(isinstance(model, Qwen4Mini), "expected Qwen4Mini")
        base_stream = Qwen4MiniStream(model)
        inp = torch.tensor([prefix[:prefill_len]], dtype=torch.long, device=device)
        model(inp, states=base_stream.states, offset=0)
        base_stream.t = prefill_len
    if device.type == "cuda":
        torch.cuda.synchronize()
    prefill_s = time.perf_counter() - t0

    # Pre-allocate on-device timed output AND per-query selection-evidence buffers (R2-6 + R3-1 Fix!)
    timed_logits = torch.empty(n_repeats, decode_steps, vocab_size, dtype=model_dtype, device=device)
    timed_out_ids = torch.empty(n_repeats, decode_steps, dtype=torch.long, device=device)
    is_fc_sparse = isinstance(base_stream, FCNetV2Stream) and (certified_delta > 0.0)
    timed_cert_ok = torch.ones(n_repeats, decode_steps, dtype=torch.bool, device=device) if is_fc_sparse else None
    timed_kept_masks: torch.Tensor | None = None
    diag_kept_masks: torch.Tensor | None = None
    timed_mask_valid: torch.Tensor | None = None
    diag_mask_valid: torch.Tensor | None = None
    timed_pruned_per_q: torch.Tensor | None = None
    diag_pruned_per_q: torch.Tensor | None = None
    exp_q_cnt = 0
    exp_q_specs: list[tuple[int, int, int, tuple[int, ...] | None]] = []
    clus_cnt_per_q_cpu: torch.Tensor | None = None
    if is_fc_sparse:
        require(isinstance(base_stream, FCNetV2Stream), "expected FCNetV2Stream")
        attn_layer_ids = sorted(base_stream.archives.keys())
        last_lid = base_stream.cfg.n_layers - 1
        comp_heads = base_stream._comp_head_indices
        for k_idx in range(decode_steps):
            for lid in attn_layer_ids:
                a_ref = base_stream.archives[lid]
                exp_q_specs.append((lid, a_ref.H, a_ref.n_clusters, None))
            if base_stream.m.compiler is not None and ((prefill_len + k_idx) % base_stream.cfg.frame_size) == (base_stream.cfg.frame_size - 1):
                a_last = base_stream.archives[last_lid]
                exp_q_specs.append((last_lid, len(comp_heads), a_last.n_clusters, comp_heads))
        exp_q_cnt = len(exp_q_specs)
        h_max = max((a.H for a in base_stream.archives.values()), default=1)
        c_max = max(1, max((a.n_clusters for a in base_stream.archives.values()), default=1))
        timed_kept_masks = torch.zeros(n_repeats, exp_q_cnt, h_max, c_max, dtype=torch.bool, device=device)
        diag_kept_masks = torch.zeros(exp_q_cnt, h_max, c_max, dtype=torch.bool, device=device)
        timed_mask_valid = torch.zeros(n_repeats, exp_q_cnt, dtype=torch.bool, device=device)
        diag_mask_valid = torch.zeros(exp_q_cnt, dtype=torch.bool, device=device)
        timed_pruned_per_q = torch.full((n_repeats, exp_q_cnt), float("nan"), dtype=torch.float64, device=device)
        diag_pruned_per_q = torch.full((exp_q_cnt,), float("nan"), dtype=torch.float64, device=device)
        # Reconstruct cluster cardinalities independently from clus_mask for every query slot!
        clus_cnt_per_q_cpu = torch.zeros(exp_q_cnt, h_max, c_max, dtype=torch.float64)
        for q_i, (lid, exp_h, exp_c, h_sl) in enumerate(exp_q_specs):
            a_ref = base_stream.archives[lid]
            if a_ref.clus_mask is not None and exp_c > 0:
                cnt_raw = a_ref.clus_mask.detach().cpu().to(torch.float64).sum(dim=-1)
                cnt_sub = cnt_raw if h_sl is None else cnt_raw[list(h_sl)]
                clus_cnt_per_q_cpu[q_i, :exp_h, :exp_c].copy_(cnt_sub)

    warm = base_stream.clone()
    for k in range(min(16, decode_steps)):
        if isinstance(warm, FCNetV2Stream):
            lg, _ = warm.step_tensor(cont_t[k : k + 1], sync_telemetry=False)
        else:
            lg = warm.step_tensor(cont_t[k : k + 1])
        timed_out_ids[0, k] = lg.argmax()
    if device.type == "cuda":
        torch.cuda.synchronize()
    del warm

    # 1. Clean ZERO-HOST-SYNC timed throughput windows preserving ALL outputs & per-query masks/counts on-device!
    window_bps: list[float] = []
    timed_q_counts: list[int] = []
    dev_used_peak = 0.0
    for rep in range(n_repeats):
        st = base_stream.clone()
        q_cur = 0
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw0 = time.perf_counter()
        for k in range(decode_steps):
            if isinstance(st, FCNetV2Stream):
                lg, _ = st.step_tensor(cont_t[k : k + 1], sync_telemetry=False)
                if (
                    is_fc_sparse
                    and timed_cert_ok is not None
                    and timed_kept_masks is not None
                    and timed_mask_valid is not None
                    and timed_pruned_per_q is not None
                ):
                    timed_cert_ok[rep, k].copy_(st.last_step_cert_ok_t)
                    n_step_q = len(st.last_step_kept_masks)
                    if n_step_q == len(st.last_step_pruned_per_query_t):
                        for q_j in range(n_step_q):
                            km = st.last_step_kept_masks[q_j]
                            pq_t = st.last_step_pruned_per_query_t[q_j]
                            if q_cur < exp_q_cnt:
                                _, exp_h, exp_c, _ = exp_q_specs[q_cur]
                                if (
                                    isinstance(km, torch.Tensor)
                                    and km.dtype == torch.bool
                                    and km.ndim == 2
                                    and tuple(km.shape) == (exp_h, exp_c)
                                    and isinstance(pq_t, torch.Tensor)
                                ):
                                    timed_kept_masks[rep, q_cur, :exp_h, :exp_c].copy_(km)
                                    timed_mask_valid[rep, q_cur].copy_(st._true_t)
                                    timed_pruned_per_q[rep, q_cur].copy_(pq_t)
                            q_cur += 1
            else:
                lg = st.step_tensor(cont_t[k : k + 1])
            timed_logits[rep, k].copy_(lg)
            timed_out_ids[rep, k] = lg.argmax()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw_s = time.perf_counter() - tw0
        window_bps.append(decode_steps / max(1e-9, tw_s))
        timed_q_counts.append(q_cur)
        _, _, du_rep = _measure_device_vram_mib(device)
        dev_used_peak = _safe_vram_max(dev_used_peak, du_rep)
        del st

    # 2. Separate untimed full-window diagnostic & certification pass (ALL decode_steps!)
    st_diag = base_stream.clone()
    q_cur_d = 0
    fast_ms: list[float] = []
    rel_ms: list[float] = []
    all_ms: list[float] = []
    pruned_tok_sum, total_causal_tok_sum = 0, 0
    pruned_c_sum, total_c_sum = 0, 0
    local_cert_ok = True
    local_cert_queries = 0
    local_cert_violations = 0
    local_cert_max_ratio = 0.0
    captured_logits: list[torch.Tensor] = []

    for k in range(decode_steps):
        if device.type == "cuda":
            torch.cuda.synchronize()
        ts = time.perf_counter()
        if isinstance(st_diag, FCNetV2Stream):
            logits, fired = st_diag.step_tensor(cont_t[k : k + 1], verify_local_cert=(certified_delta > 0.0), sync_telemetry=True)
        else:
            logits, fired = st_diag.step_tensor(cont_t[k : k + 1]), False
        if device.type == "cuda":
            torch.cuda.synchronize()
        dt_ms = (time.perf_counter() - ts) * 1000.0
        all_ms.append(dt_ms)
        (rel_ms if fired else fast_ms).append(dt_ms)
        captured_logits.append(logits.detach().float().cpu())
        if isinstance(st_diag, FCNetV2Stream):
            pruned_tok_sum += st_diag.last_pruned_tokens
            total_causal_tok_sum += st_diag.last_total_causal_tokens
            pruned_c_sum += st_diag.last_pruned_clusters
            total_c_sum += st_diag.last_total_clusters
            if is_fc_sparse and diag_kept_masks is not None and diag_mask_valid is not None and diag_pruned_per_q is not None:
                n_step_qd = len(st_diag.last_step_kept_masks)
                if n_step_qd == len(st_diag.last_step_pruned_per_query_t):
                    for q_j in range(n_step_qd):
                        km = st_diag.last_step_kept_masks[q_j]
                        pq_t = st_diag.last_step_pruned_per_query_t[q_j]
                        if q_cur_d < exp_q_cnt:
                            _, exp_h, exp_c, _ = exp_q_specs[q_cur_d]
                            if (
                                isinstance(km, torch.Tensor)
                                and km.dtype == torch.bool
                                and km.ndim == 2
                                and tuple(km.shape) == (exp_h, exp_c)
                                and isinstance(pq_t, torch.Tensor)
                            ):
                                diag_kept_masks[q_cur_d, :exp_h, :exp_c].copy_(km)
                                diag_mask_valid[q_cur_d].copy_(st_diag._true_t)
                                diag_pruned_per_q[q_cur_d].copy_(pq_t)
                        q_cur_d += 1
            if certified_delta > 0.0:
                if not st_diag.last_step_cert_ok:
                    local_cert_ok = False
                local_cert_queries += st_diag.last_step_cert_queries
                local_cert_violations += st_diag.last_step_cert_violations
                local_cert_max_ratio = safe_max_finite(local_cert_max_ratio, st_diag.last_step_cert_max_ratio)
    del st_diag

    # 3. Validate ALL timed outputs, per-query mask validity/equality, & per-query raw counts against clus_mask (R2-6 + R3-1!)
    diag_stack = torch.stack(captured_logits, dim=0)
    timed_val = _validate_timed_outputs(timed_logits, timed_out_ids, diag_stack, timed_cert_ok=timed_cert_ok)
    if (
        is_fc_sparse
        and timed_kept_masks is not None
        and diag_kept_masks is not None
        and timed_mask_valid is not None
        and diag_mask_valid is not None
        and timed_pruned_per_q is not None
        and diag_pruned_per_q is not None
        and clus_cnt_per_q_cpu is not None
    ):
        tk_c = timed_kept_masks.detach().cpu()
        dk_c = diag_kept_masks.detach().cpu()
        tmv_c = timed_mask_valid.detach().cpu()
        dmv_c = diag_mask_valid.detach().cpu()
        tpq_c = timed_pruned_per_q.detach().cpu()
        dpq_c = diag_pruned_per_q.detach().cpu()

        timed_valid_masks_per_rep = [int(tmv_c[r].sum().item()) for r in range(n_repeats)]
        diag_valid_masks = int(dmv_c.sum().item())
        all_masks_present = bool(
            exp_q_cnt > 0
            and diag_valid_masks == exp_q_cnt
            and all(vm == exp_q_cnt for vm in timed_valid_masks_per_rep)
            and q_cur_d == exp_q_cnt
            and all(qc == exp_q_cnt for qc in timed_q_counts)
        )
        # Reconstruct exact per-query token AND cluster counts independently from clus_mask & diag_kept_masks (R3-1 + R2-8b)!
        nonempty_q_mask = clus_cnt_per_q_cpu > 0.0
        drop_q_mask = nonempty_q_mask & (~dk_c)
        recomp_pruned_q = torch.where(drop_q_mask, clus_cnt_per_q_cpu, torch.zeros_like(clus_cnt_per_q_cpu)).sum(dim=(1, 2))
        recomp_total_clusters = int(nonempty_q_mask.sum().item())
        recomp_pruned_clusters = int(drop_q_mask.sum().item())

        timed_selection_exact = bool(
            all_masks_present
            and torch.equal(tk_c, dk_c.unsqueeze(0).expand_as(tk_c))
        )
        tp_fin = bool(torch.isfinite(tpq_c).all().item() and torch.isfinite(dpq_c).all().item())
        timed_pruned_tokens_per_rep = [int(round(float(tpq_c[r].sum().item()))) for r in range(n_repeats)] if tp_fin else []
        timed_pruned_exact = bool(
            all_masks_present
            and tp_fin
            and torch.equal(dpq_c, recomp_pruned_q)
            and torch.equal(tpq_c, dpq_c.unsqueeze(0).expand_as(tpq_c))
            and len(timed_pruned_tokens_per_rep) == n_repeats
            and all(p == pruned_tok_sum for p in timed_pruned_tokens_per_rep)
        )
        timed_cluster_counts_exact = bool(
            all_masks_present
            and (total_c_sum == recomp_total_clusters)
            and (pruned_c_sum == recomp_pruned_clusters)
        )
    else:
        timed_valid_masks_per_rep = [0] * n_repeats
        diag_valid_masks = 0
        timed_selection_exact = True
        timed_pruned_exact = True
        timed_cluster_counts_exact = True
        timed_pruned_tokens_per_rep = [0] * n_repeats

    diag_all_finite = bool(torch.isfinite(diag_stack).all().item())
    all_finite = bool(diag_all_finite and timed_val["timed_all_finite"])
    timed_match_ok = bool(
        timed_val["timed_all_finite"]
        and timed_val["timed_cert_all_ok"]
        and timed_selection_exact
        and timed_pruned_exact
        and timed_cluster_counts_exact
        and _finite_in_range(timed_val["timed_repeat_max_diff"], 0.0, 0.0)
        and _finite_in_range(timed_val["timed_vs_diag_max_diff"], 0.0, 0.0)
        and _finite_in_range(timed_val["timed_argmax_match"], 1.0, 1.0)
    )

    # 4. End-to-end final-logit verification across ALL decode_steps
    e2e_max_logit_err = 0.0
    e2e_argmax_match = 1.0 if all_finite else 0.0
    if isinstance(base_stream, FCNetV2Stream) and certified_delta > 0.0:
        st_dense = base_stream.clone(certified_delta=0.0)
        matches = 0
        for idx in range(decode_steps):
            d_logits, _ = st_dense.step_tensor(cont_t[idx : idx + 1], sync_telemetry=False)
            d_f = d_logits.detach().float().cpu()
            c_f = captured_logits[idx]
            if not (bool(torch.isfinite(d_f).all().item()) and bool(torch.isfinite(c_f).all().item())):
                all_finite = False
                e2e_max_logit_err = float("nan")
            else:
                step_err = float((d_f - c_f).abs().max().item())
                e2e_max_logit_err = safe_max_finite(e2e_max_logit_err, step_err)
                if int(d_f.argmax().item()) == int(c_f.argmax().item()):
                    matches += 1
        e2e_argmax_match = (matches / max(1, decode_steps)) if all_finite else 0.0
        del st_dense

    tok_prune_ratio = pruned_tok_sum / max(1, total_causal_tok_sum)
    clus_prune_ratio = pruned_c_sum / max(1, total_c_sum)
    gate_thresh = float(model.cfg.prune_auto_gate) if isinstance(model, FCNetV2) else 0.50
    local_cert_all_ok = bool(
        local_cert_ok
        and timed_val["timed_cert_all_ok"]
        and local_cert_violations == 0
        and _finite_in_range(local_cert_max_ratio, 0.0, 1.0)
        and (certified_delta <= 0.0 or local_cert_queries > 0)
    )
    prune_gate_active = bool(
        certified_delta > 0.0
        and local_cert_all_ok
        and all_finite
        and timed_match_ok
        and math.isfinite(e2e_max_logit_err)
        and e2e_max_logit_err <= E2E_SPARSE_LOGIT_MAX_ERR
        and e2e_argmax_match >= 0.99
        and tok_prune_ratio >= gate_thresh
    )
    win_sorted = sorted(window_bps)
    all_sorted = sorted(all_ms)
    peak_alloc_mib, peak_res_mib, dev_used_end = _measure_device_vram_mib(device)
    dev_used_mib = _safe_vram_max(dev_used_peak, dev_used_end)
    eim1_decode_slack = (
        eim1_slow_clock_slack_diagnostic(base_stream.release_positions, frame_size=base_stream.cfg.frame_size)
        if isinstance(base_stream, FCNetV2Stream) and base_stream.m.compiler is not None
        else None
    )
    del base_stream, cont_t, timed_logits, timed_out_ids, timed_cert_ok, diag_stack
    del timed_kept_masks, diag_kept_masks, timed_mask_valid, diag_mask_valid, timed_pruned_per_q, diag_pruned_per_q
    return {
        "mode": "sparse_clustered" if certified_delta > 0.0 else "exact_eager",
        "prefill_len": prefill_len,
        "prefill_s": prefill_s,
        "decode_steps": decode_steps,
        "validated_steps": decode_steps,
        "n_repeats": n_repeats,
        "median_window_bytes_per_s": win_sorted[len(win_sorted) // 2],
        "window_bytes_per_s_all": window_bps,
        "step_p50_ms": all_sorted[len(all_sorted) // 2],
        "step_p99_ms": all_sorted[min(len(all_sorted) - 1, int(0.99 * len(all_sorted)))],
        "fast_step_p50_ms": (sorted(fast_ms)[len(fast_ms) // 2] if fast_ms else 0.0),
        "release_step_p50_ms": (sorted(rel_ms)[len(rel_ms) // 2] if rel_ms else 0.0),
        "peak_vram_mib": peak_alloc_mib,
        "peak_reserved_vram_mib": peak_res_mib,
        "device_used_vram_mib": dev_used_mib,
        "certified_delta": certified_delta,
        "total_causal_token_evals": total_causal_tok_sum,
        "pruned_token_evals": pruned_tok_sum,
        "token_prune_ratio": tok_prune_ratio,
        "total_cluster_evals": total_c_sum,
        "pruned_cluster_evals": pruned_c_sum,
        "cluster_prune_ratio": clus_prune_ratio,
        "prune_auto_gate_threshold": gate_thresh,
        "pruning_enabled_gate": prune_gate_active,
        "all_finite": all_finite,
        "sparse_all_finite": all_finite,
        "timed_all_finite": timed_val["timed_all_finite"],
        "timed_cert_all_ok": timed_val["timed_cert_all_ok"],
        "timed_selection_exact": timed_selection_exact,
        "timed_pruned_exact": timed_pruned_exact,
        "timed_cluster_counts_exact": timed_cluster_counts_exact,
        "timed_valid_masks_per_rep": timed_valid_masks_per_rep,
        "diag_valid_masks": diag_valid_masks,
        "timed_pruned_tokens_per_rep": timed_pruned_tokens_per_rep,
        "timed_repeat_max_diff": timed_val["timed_repeat_max_diff"],
        "timed_vs_diag_max_diff": timed_val["timed_vs_diag_max_diff"],
        "timed_argmax_match": timed_val["timed_argmax_match"],
        "local_attention_cert_ok": local_cert_all_ok,
        "local_cert_queries_checked": local_cert_queries,
        "local_cert_violations": local_cert_violations,
        "local_cert_max_ratio": local_cert_max_ratio,
        "end_to_end_logit_max_err": e2e_max_logit_err,
        "end_to_end_argmax_match": e2e_argmax_match,
        "eim1_prefill_slack": eim1_decode_slack,
    }


@torch.no_grad()
def benchmark_decode_static_graph(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
    prefill_len: int = 4096,
    decode_steps: int = 128,
    n_repeats: int = 5,
    vram_mon: _PhysicalVRAMMonitor | None = None,
) -> dict[str, Any] | None:
    """B5 + B12 + R2-6 + R2-10 Fix: Zero-host-sync CUDA-Graph decode preserving & verifying ALL timed outputs + 128/128 eager check!"""
    if arm == "qwen4_mini":
        return None
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    cont = prefix[prefill_len : prefill_len + decode_steps]
    max_len = prefill_len + decode_steps + 2
    model_dtype = model.embed.weight.dtype
    vocab_size = int(model.embed.weight.shape[0])

    if device.type == "cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)

    t0 = time.perf_counter()
    pause_for_cap = (vram_mon is not None) and (vram_mon.backend != "nvml")
    if arm == "llama":
        require(isinstance(model, LlamaRoPE), "expected LlamaRoPE")
        dec = StaticLlamaDecoder(model, max_len=max_len)
        dec.prefill(prefix[:prefill_len])
        if device.type == "cuda":
            if pause_for_cap:
                vram_mon.pause()
            try:
                dec.capture_cuda_graph()
            finally:
                if pause_for_cap:
                    vram_mon.resume()
    else:
        require(isinstance(model, FCNetV2), "expected FCNetV2")
        dec = StaticFCNetV2Decoder(model, max_len=max_len)
        dec.prefill(prefix[:prefill_len])
        if device.type == "cuda":
            if pause_for_cap:
                vram_mon.pause()
            try:
                dec.capture_cuda_graphs()
            finally:
                if pause_for_cap:
                    vram_mon.resume()
    if device.type == "cuda":
        torch.cuda.synchronize()
    prefill_and_capture_s = time.perf_counter() - t0
    base_snap = dec.snapshot_state()

    cont_t = torch.tensor(cont, dtype=torch.long, device=device)
    idx_base = prefill_len + (0 if arm == "llama" else 1)
    pos_t = torch.arange(idx_base, idx_base + decode_steps, dtype=torch.long, device=device)

    # Pre-allocate on-device timed output capture buffers (R2-6 Fix!)
    timed_logits = torch.empty(n_repeats, decode_steps, vocab_size, dtype=model_dtype, device=device)
    timed_out_ids = torch.empty(n_repeats, decode_steps, dtype=torch.long, device=device)

    for k in range(min(16, decode_steps)):
        res = dec.step_tensor(cont_t[k : k + 1], pos_t[k : k + 1])
        lg = res[0] if isinstance(res, tuple) else res
        timed_out_ids[0, k] = lg.argmax()
    if device.type == "cuda":
        torch.cuda.synchronize()

    # 1. Clean ZERO-HOST-SYNC timed windows preserving ALL timed outputs!
    window_bps: list[float] = []
    dev_used_peak = 0.0
    for rep in range(n_repeats):
        dec.restore_state(base_snap)
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw0 = time.perf_counter()
        for k in range(decode_steps):
            res = dec.step_tensor(cont_t[k : k + 1], pos_t[k : k + 1])
            lg = res[0] if isinstance(res, tuple) else res
            timed_logits[rep, k].copy_(lg)
            timed_out_ids[rep, k] = lg.argmax()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw_s = time.perf_counter() - tw0
        window_bps.append(decode_steps / max(1e-9, tw_s))
        _, _, du_rep = _measure_device_vram_mib(device)
        dev_used_peak = _safe_vram_max(dev_used_peak, du_rep)

    # 2. Validate ALL timed outputs directly against fresh eager stream across ALL 128 steps (B5 + R2-6)!
    if arm == "llama":
        ref_st = LlamaStream(model)
        inp = torch.tensor([prefix[:prefill_len]], dtype=torch.long, device=device)
        model(inp, kv_caches=ref_st.caches, offset=0)
        ref_st.t = prefill_len
    else:
        ref_st = FCNetV2Stream(model, certified_delta=0.0)
        ref_st.prefill(prefix[:prefill_len])

    eager_logits_list: list[torch.Tensor] = []
    for k in range(decode_steps):
        if isinstance(ref_st, FCNetV2Stream):
            r_lg, _ = ref_st.step_tensor(cont_t[k : k + 1], sync_telemetry=False)
        else:
            r_lg = ref_st.step_tensor(cont_t[k : k + 1])
        eager_logits_list.append(r_lg.detach().float().cpu())
    eager_stack = torch.stack(eager_logits_list, dim=0)

    # Check repeatability across ALL timed windows + verify timed window 0 directly against eager!
    tl_f = timed_logits.detach().float().cpu()
    ti_c = timed_out_ids.detach().cpu()
    timed_all_finite = bool(torch.isfinite(tl_f).all().item())
    eager_all_finite = bool(torch.isfinite(eager_stack).all().item())
    graph_all_finite = bool(timed_all_finite and eager_all_finite)
    if graph_all_finite:
        graph_repeat_max_diff = float((tl_f - tl_f[:1]).abs().max().item()) if n_repeats > 1 else 0.0
        graph_max_err = float((tl_f[0] - eager_stack).abs().max().item())
        exp_ids = eager_stack.argmax(dim=-1).unsqueeze(0).expand_as(ti_c)
        graph_argmax_match = float((ti_c == exp_ids).to(torch.float64).mean().item())
        # Verify on-device recorded argmax IDs also agree with tl_f argmax
        self_ids = tl_f.argmax(dim=-1)
        timed_ids_exact = bool(torch.equal(ti_c, self_ids))
    else:
        graph_repeat_max_diff = float("nan")
        graph_max_err = float("nan")
        graph_argmax_match = 0.0
        timed_ids_exact = False

    win_sorted = sorted(window_bps)
    peak_alloc_mib, peak_res_mib, dev_used_end = _measure_device_vram_mib(device)
    dev_used_mib = _safe_vram_max(dev_used_peak, dev_used_end)
    dec.release_graphs()
    del dec, base_snap, ref_st, cont_t, pos_t, timed_logits, timed_out_ids, eager_stack, tl_f, ti_c
    if device.type == "cuda":
        gc.collect()
        torch.cuda.empty_cache()
    return {
        "mode": "exact_cuda_graph" if device.type == "cuda" else "exact_static_cpu",
        "cuda_graph_captured": bool(device.type == "cuda"),
        "prefill_len": prefill_len,
        "prefill_and_capture_s": prefill_and_capture_s,
        "decode_steps": decode_steps,
        "validated_steps": decode_steps,
        "n_repeats": n_repeats,
        "median_window_bytes_per_s": win_sorted[len(win_sorted) // 2],
        "window_bytes_per_s_all": window_bps,
        "peak_vram_mib": peak_alloc_mib,
        "peak_reserved_vram_mib": peak_res_mib,
        "device_used_vram_mib": dev_used_mib,
        "graph_all_finite": graph_all_finite,
        "timed_all_finite": timed_all_finite,
        "timed_ids_exact": timed_ids_exact,
        "graph_repeat_max_diff": graph_repeat_max_diff,
        "graph_vs_eager_max_logit_err": graph_max_err,
        "graph_vs_eager_argmax_match": graph_argmax_match,
    }


def verify_trained_arm_integrity(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
) -> dict[str, Any]:
    """B8 + N1 Fix: Unified post-training KG-V2-4 integrity check across ALL 5 arms."""
    m_f = model.float()
    all_params_finite = all(bool(torch.isfinite(p).all().item()) for p in m_f.parameters())

    m_f.train()
    m_f.zero_grad(set_to_none=True)
    probe_seq = list(raw_val[:65])
    x_probe = torch.tensor([probe_seq[:32] + probe_seq[:32], probe_seq[1:33] + probe_seq[1:33]], dtype=torch.long, device=device)
    y_probe = torch.tensor([probe_seq[1:33] + probe_seq[1:33], probe_seq[2:34] + probe_seq[2:34]], dtype=torch.long, device=device)
    with _NoTF32():
        lg_p, ax_p = m_f(x_probe, targets=y_probe)
        ls_p = F.cross_entropy(lg_p.reshape(-1, 256), y_probe.reshape(-1)) + ax_p
        ls_p.backward()
    dead_tensors: list[str] = []
    all_grads_finite = True
    for name, p in m_f.named_parameters():
        if p.grad is None:
            dead_tensors.append(name)
            continue
        if not bool(torch.isfinite(p.grad).all().item()):
            all_grads_finite = False
        elif float(p.grad.square().mean().sqrt().item()) == 0.0:
            dead_tensors.append(name)
    m_f.zero_grad(set_to_none=True)
    m_f.eval()
    del x_probe, y_probe, lg_p, ax_p, ls_p

    with torch.no_grad(), _NoTF32():
        gen = torch.Generator(device=device).manual_seed(370)
        x_c = torch.randint(0, 256, (2, 24), generator=gen, device=device)
        la, _ = m_f(x_c)
        x_mut = x_c.clone()
        x_mut[:, 11:] = (x_mut[:, 11:] + 17) % 256
        lb, _ = m_f(x_mut)
        leak = float((la[:, :11] - lb[:, :11]).abs().max().item())
        leak_tol = 1e-5 if arm == "qwen4_mini" else 0.0
        leak_ok = math.isfinite(leak) and (leak <= leak_tol)

        archive_sound_ok = True
        log_temp_vals: list[float] = []
        if isinstance(m_f, FCNetV2):
            for blk in m_f.blocks:
                if blk.attn is not None:
                    log_temp_vals.extend(float(v) for v in blk.attn.log_temp.detach().cpu().tolist())
            st_chk = FCNetV2Stream(m_f, certified_delta=1e-3)
            st_chk.prefill(probe_seq[:48])
            for k_step in range(8):
                _, _ = st_chk.step(probe_seq[48 + k_step], verify_local_cert=True)
                if not st_chk.last_step_cert_ok or st_chk.last_step_cert_violations > 0:
                    archive_sound_ok = False
            del st_chk

    passed = all_params_finite and all_grads_finite and (len(dead_tensors) == 0) and leak_ok and archive_sound_ok
    return {
        "arm": arm,
        "all_params_finite": all_params_finite,
        "all_probe_grads_finite": all_grads_finite,
        "dead_tensors": dead_tensors,
        "trained_causal_leak": leak,
        "leak_ok": leak_ok,
        "archive_sound_ok": archive_sound_ok,
        "trained_log_temps": log_temp_vals,
        "pass": passed,
    }


def _valid_window_median(rec: dict[str, Any], expected_n_repeats: int) -> tuple[bool, float]:
    """R2-8 Fix: Verify raw throughput windows & return (ok, recomputed_median) with tight 1e-9 parity."""
    ws = rec.get("window_bytes_per_s_all")
    med = rec.get("median_window_bytes_per_s")
    if not (isinstance(ws, list) and len(ws) == expected_n_repeats and _finite_pos(med)):
        return False, float("nan")
    if not all(_finite_pos(w) for w in ws):
        return False, float("nan")
    recomp = sorted(float(w) for w in ws)[len(ws) // 2]
    ok = abs(float(med) - recomp) <= 1e-9 * max(1.0, abs(recomp))
    return ok, recomp


def _valid_eval_dict(ev: Any) -> bool:
    """R2-8 Fix: Verify EVERY required evaluation field (256 & 1024 LM + all 8 tasks + macro means)."""
    if not isinstance(ev, dict):
        return False
    for length in (256, 1024):
        nats = ev.get(f"lm_nats_{length}")
        bpb = ev.get(f"lm_bpb_{length}")
        tasks = ev.get(f"tasks_{length}")
        macro = ev.get(f"macro_acc_{length}")
        if not (_finite_pos(nats) and _finite_pos(bpb)):
            return False
        if abs(float(bpb) - float(nats) / math.log(2.0)) > 1e-4 * max(1.0, abs(float(bpb))):
            return False
        if not isinstance(tasks, dict) or not all(tn in tasks for tn in EXPECTED_TASK_NAMES):
            return False
        vals: list[float] = []
        for tn in EXPECTED_TASK_NAMES:
            if not _finite_in_range(tasks[tn], 0.0, 1.0):
                return False
            vals.append(float(tasks[tn]))
        if not _finite_in_range(macro, 0.0, 1.0):
            return False
        if abs(float(macro) - (sum(vals) / len(vals))) > 1e-5:
            return False
    return True


def _eval_dicts_equal(a: dict[str, Any], b: dict[str, Any]) -> bool:
    """R2-8 Fix: Verify identical checkpoints report matching LM & task evaluations."""
    for length in (256, 1024):
        for k in (f"lm_nats_{length}", f"lm_bpb_{length}", f"macro_acc_{length}"):
            if abs(float(a[k]) - float(b[k])) > 1e-9 * max(1.0, abs(float(a[k]))):
                return False
        ta, tb = a[f"tasks_{length}"], b[f"tasks_{length}"]
        for tn in EXPECTED_TASK_NAMES:
            if abs(float(ta[tn]) - float(tb[tn])) > 1e-9:
                return False
    return True


def _is_exact_step_fraction(val: Any, n_steps: int) -> bool:
    """R2-8 Fix: Verify repeatable argmax agreement is an exact integer multiple k / n_steps."""
    if not _finite_in_range(val, 0.0, 1.0) or n_steps <= 0:
        return False
    scaled = float(val) * float(n_steps)
    return abs(scaled - round(scaled)) <= 1e-9


def evaluate_kill_gates_v2(
    summary: dict[str, Any],
    target_algorithmic_flops: int | None = None,
    require_cuda_graph: bool = True,
    protocol: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """B8 + R2-6 + R2-8 + R2-9 + R2-10 + R2-11 + R3-1 Fix: Immutable-protocol fail-closed kill gates KG-V2-1..4."""
    proto = dict(DEFAULT_PROTOCOL)
    if protocol is not None:
        proto.update(protocol)
    exp_prefill = int(proto["prefill_len"])
    exp_steps = int(proto["decode_steps"])
    exp_repeats = int(proto["n_repeats"])
    exp_slot_s = float(proto["slot_seconds"])
    exp_seq_len = int(proto["seq_len"])
    exp_batch_size = int(proto.get("batch_size", DEFAULT_PROTOCOL["batch_size"]))
    exp_causal_evals, exp_cert_queries, _, exp_max_prunable = expected_fc_v2_pruning_limits(
        exp_prefill, exp_steps, frame_size=4
    )

    arms = summary.get("arms", {})
    if not isinstance(arms, dict) or not all(k in arms and isinstance(arms[k], dict) for k in STAGE2_ARMS):
        return {"status": "FAIL_MISSING_ARMS", "present": sorted(arms.keys()) if isinstance(arms, dict) else [], "gates": {}}

    def _beats_both_256_and_1024(v2_e: Any, ll_e: Any, qw_e: Any) -> bool:
        if not (_valid_eval_dict(v2_e) and _valid_eval_dict(ll_e) and _valid_eval_dict(qw_e)):
            return False
        return bool(
            (float(ll_e["lm_nats_256"]) - float(v2_e["lm_nats_256"]) >= 0.05)
            and (float(qw_e["lm_nats_256"]) - float(v2_e["lm_nats_256"]) >= 0.05)
            and (float(ll_e["lm_nats_1024"]) - float(v2_e["lm_nats_1024"]) >= 0.05)
            and (float(qw_e["lm_nats_1024"]) - float(v2_e["lm_nats_1024"]) >= 0.05)
        )

    # R2-8 + R2-9 Fix: Enforce complete equal-work AND equal-time evals, reachable training counters,
    # batch-stride checkpoint consistency, identical-checkpoint eval equality, & exact slot across ALL 5 arms!
    all5_work_and_time_ok = True
    if not (_is_strict_int(target_algorithmic_flops) and target_algorithmic_flops > 0 and exp_batch_size > 0):
        all5_work_and_time_ok = False
    else:
        for a in STAGE2_ARMS:
            ad = arms[a]
            eqw_ev = ad.get("equal_work_eval")
            eqt_ev = ad.get("equal_time_eval")
            evals_ok = _valid_eval_dict(eqw_ev) and _valid_eval_dict(eqt_ev)
            if not evals_ok:
                all5_work_and_time_ok = False
            eq_t_s = ad.get("eq_time_train_s")
            tr_s = ad.get("train_only_s")
            steps_rec = ad.get("steps")
            seen_rec = ad.get("seen_examples")
            # R2-8 Fix: Exact slot duration <= exp_slot_s (ZERO slack) & positive consistent training totals!
            if not (
                _finite_in_range(eq_t_s, 1e-6, exp_slot_s)
                and _finite_pos(tr_s) and float(tr_s) + 1e-9 >= float(eq_t_s)
                and _is_strict_int(steps_rec) and steps_rec > 0
                and _is_strict_int(seen_rec) and seen_rec > 0
            ):
                all5_work_and_time_ok = False
            alg_macs = charged_train_macs_per_seq_v2(a, exp_seq_len, executed=False)
            exec_macs = charged_train_macs_per_seq_v2(a, exp_seq_len, executed=True)
            exp_ex = compute_exact_eq_work_examples(a, exp_seq_len, target_algorithmic_flops)
            rec_ex = ad.get("eq_work_examples_actual")
            rec_f = ad.get("algorithmic_flops_eq_work")
            rec_ef = ad.get("executed_flops_eq_work")
            exp_f = 6 * exp_ex * alg_macs
            exp_ef = 6 * exp_ex * exec_macs
            if not (
                _is_strict_int(rec_ex) and rec_ex == exp_ex
                and _is_strict_int(rec_f) and rec_f == exp_f
                and _is_strict_int(rec_ef) and rec_ef == exp_ef
            ):
                all5_work_and_time_ok = False
            elif abs(float(rec_f) - float(target_algorithmic_flops)) / float(target_algorithmic_flops) > EQ_WORK_FLOP_TOL:
                all5_work_and_time_ok = False
            # R2-8 Fix: Exact batch-stride reachability for equal-time & seen examples across ALL 5 arms!
            eqt_ex = ad.get("eq_time_examples_actual")
            eqt_af = ad.get("algorithmic_flops_eq_time")
            eqt_ef = ad.get("executed_flops_eq_time")
            if not (
                _is_strict_int(eqt_ex) and eqt_ex > 0
                and _is_strict_int(eqt_af) and eqt_af == 6 * eqt_ex * alg_macs
                and _is_strict_int(eqt_ef) and eqt_ef == 6 * eqt_ex * exec_macs
            ):
                all5_work_and_time_ok = False
            elif _is_strict_int(rec_ex) and _is_strict_int(seen_rec) and _is_strict_int(steps_rec):
                # Every step before eq_work has cur_bs == exp_batch_size; step hitting eq_work has cur_bs <= exp_batch_size;
                # every step after eq_work has cur_bs == exp_batch_size!
                if eqt_ex < rec_ex:
                    eqt_reachable = (eqt_ex >= exp_batch_size) and ((eqt_ex % exp_batch_size) == 0)
                else:
                    eqt_reachable = ((eqt_ex - rec_ex) % exp_batch_size) == 0
                has_partial_eqw = (rec_ex % exp_batch_size) != 0
                exp_min_steps = (seen_rec // exp_batch_size) + (1 if (seen_rec % exp_batch_size) != 0 else 0)
                if has_partial_eqw and seen_rec >= rec_ex:
                    exp_exact_steps = ((rec_ex // exp_batch_size) + 1) + ((seen_rec - rec_ex) // exp_batch_size)
                else:
                    exp_exact_steps = exp_min_steps
                seen_ok = (
                    seen_rec == max(rec_ex, eqt_ex)
                    and ((seen_rec - rec_ex) % exp_batch_size == 0)
                    and steps_rec == exp_exact_steps
                )
                # R2-8a Fix: Exact stopping-duration consistency!
                # When equal-time is final (eqt_ex >= rec_ex), runner breaks immediately -> train_only_s == eq_time_train_s.
                # When equal-work is final (eqt_ex < rec_ex), runner continues past slot -> train_only_s > eq_time_train_s.
                if _finite_pos(tr_s) and _finite_pos(eq_t_s):
                    if eqt_ex >= rec_ex:
                        dur_ok = abs(float(tr_s) - float(eq_t_s)) <= 1e-9
                    else:
                        dur_ok = float(tr_s) > float(eq_t_s)
                else:
                    dur_ok = False
                if not (eqt_reachable and seen_ok and dur_ok):
                    all5_work_and_time_ok = False
                # Identical checkpoints MUST report matching evaluations!
                if eqt_ex == rec_ex and evals_ok and (not _eval_dicts_equal(eqw_ev, eqt_ev)):
                    all5_work_and_time_ok = False

    v2_w, ll_w, qw_w = arms["fc_net_v2"].get("equal_work_eval"), arms["llama"].get("equal_work_eval"), arms["qwen4_mini"].get("equal_work_eval")
    v2_t, ll_t, qw_t = arms["fc_net_v2"].get("equal_time_eval"), arms["llama"].get("equal_time_eval"), arms["qwen4_mini"].get("equal_time_eval")

    gates: dict[str, bool] = {}
    gates["KG_V2_1_core_and_ood_quality"] = bool(
        all5_work_and_time_ok
        and _beats_both_256_and_1024(v2_w, ll_w, qw_w)
        and _beats_both_256_and_1024(v2_t, ll_t, qw_t)
    )

    # KG-V2-2: Strict finite [0, 1] accuracy bounds
    kg2_ok = False
    if _valid_eval_dict(v2_t):
        cu256 = v2_t["tasks_256"].get("copy_uniform")
        cu1024 = v2_t["tasks_1024"].get("copy_uniform")
        ab1024 = v2_t["tasks_1024"].get("arith_binary")
        kg2_ok = bool(
            _finite_in_range(cu256, 0.95, 1.0)
            and _finite_in_range(cu1024, 0.50, 1.0)
            and _finite_in_range(ab1024, 0.99, 1.0)
        )
    gates["KG_V2_2_induction_and_carry"] = kg2_ok

    def _valid_graph_rec(rec: Any) -> tuple[bool, float]:
        if not isinstance(rec, dict):
            return False, float("nan")
        if require_cuda_graph:
            cap_ok = (_is_strict_bool(rec.get("cuda_graph_captured")) and rec["cuda_graph_captured"] is True and rec.get("mode") == "exact_cuda_graph")
        else:
            cap_ok = rec.get("mode") in ("exact_cuda_graph", "exact_static_cpu")
        med_ok, med_raw = _valid_window_median(rec, exp_repeats)
        g_err = rec.get("graph_vs_eager_max_logit_err")
        g_arg = rec.get("graph_vs_eager_argmax_match")
        zero_err_consistent = (not _finite_in_range(g_err, 0.0, 0.0)) or _finite_in_range(g_arg, 1.0, 1.0)
        ok = bool(
            cap_ok
            and _is_strict_int(rec.get("prefill_len")) and rec["prefill_len"] == exp_prefill
            and _is_strict_int(rec.get("decode_steps")) and rec["decode_steps"] == exp_steps
            and _is_strict_int(rec.get("validated_steps")) and rec["validated_steps"] == exp_steps
            and _is_strict_int(rec.get("n_repeats")) and rec["n_repeats"] == exp_repeats
            and med_ok
            and _is_strict_bool(rec.get("graph_all_finite")) and rec["graph_all_finite"] is True
            and _is_strict_bool(rec.get("timed_all_finite")) and rec["timed_all_finite"] is True
            and _is_strict_bool(rec.get("timed_ids_exact")) and rec["timed_ids_exact"] is True
            and _finite_in_range(g_arg, 0.99, 1.0)
            and _is_exact_step_fraction(g_arg, exp_steps)
            and _finite_in_range(g_err, 0.0, GRAPH_EAGER_LOGIT_MAX_ERR)
            and zero_err_consistent
            and _finite_in_range(rec.get("graph_repeat_max_diff"), 0.0, 0.0)
        )
        return ok, med_raw

    # KG-V2-3: Separate allocator (<=5632 MiB) & physical (<=6144 MiB) caps, aggregate consistency, monitor validity, & ALL records!
    all_vram_ok = True
    all_eager_ok = True
    all_graphs_ok = True
    recomp_med_eager: dict[str, float] = {}
    recomp_med_graph: dict[str, float] = {}
    for a in STAGE2_ARMS:
        ad = arms[a]
        alloc_keys = ("peak_train_vram_mib", "peak_eval_vram_mib", "peak_decode_vram_mib", "peak_reserved_vram_mib")
        arm_vram_valid = True
        for vk in alloc_keys:
            if vk not in ad or not _finite_in_range(ad[vk], 0.0, VRAM_ALLOC_CEILING_MIB):
                all_vram_ok = False
                arm_vram_valid = False
        if "device_used_peak_mib" not in ad or not _finite_in_range(ad["device_used_peak_mib"], 0.0, VRAM_CAP_MIB):
            all_vram_ok = False
            arm_vram_valid = False
        # R2-8 + R2-10 Fix: Require valid physical VRAM monitor metadata on GPU runs!
        mon_be = ad.get("physical_vram_monitor_backend")
        mon_n = ad.get("physical_vram_monitor_samples")
        if require_cuda_graph:
            if not (mon_be in ("nvml", "cuda_mem_get_info") and _is_strict_int(mon_n) and mon_n > 0):
                all_vram_ok = False
        else:
            if not (mon_be in ("nvml", "cuda_mem_get_info", "cpu_noop", "injected") and _is_strict_int(mon_n) and mon_n > 0):
                all_vram_ok = False

        dec_allocs: list[float] = []
        dec_res: list[float] = []
        dec_devs: list[float] = []

        dex = ad.get("decode_4k_exact_eager")
        if not isinstance(dex, dict):
            all_vram_ok = False
            all_eager_ok = False
            arm_vram_valid = False
        else:
            for dk_v in ("peak_vram_mib", "peak_reserved_vram_mib"):
                if not _finite_in_range(dex.get(dk_v), 0.0, VRAM_ALLOC_CEILING_MIB):
                    all_vram_ok = False
                    arm_vram_valid = False
            if not _finite_in_range(dex.get("device_used_vram_mib"), 0.0, VRAM_CAP_MIB):
                all_vram_ok = False
                arm_vram_valid = False
            else:
                if _finite_in_range(dex.get("peak_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                    dec_allocs.append(float(dex["peak_vram_mib"]))
                if _finite_in_range(dex.get("peak_reserved_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                    dec_res.append(float(dex["peak_reserved_vram_mib"]))
                dec_devs.append(float(dex["device_used_vram_mib"]))
            e_med_ok, e_med_raw = _valid_window_median(dex, exp_repeats)
            recomp_med_eager[a] = e_med_raw
            if not (
                dex.get("mode") == "exact_eager"
                and _is_strict_int(dex.get("prefill_len")) and dex["prefill_len"] == exp_prefill
                and _is_strict_int(dex.get("decode_steps")) and dex["decode_steps"] == exp_steps
                and _is_strict_int(dex.get("validated_steps")) and dex["validated_steps"] == exp_steps
                and _is_strict_int(dex.get("n_repeats")) and dex["n_repeats"] == exp_repeats
                and e_med_ok
                and _is_strict_bool(dex.get("all_finite")) and dex["all_finite"] is True
                and _is_strict_bool(dex.get("timed_all_finite")) and dex["timed_all_finite"] is True
                and _finite_in_range(dex.get("timed_repeat_max_diff"), 0.0, 0.0)
                and _finite_in_range(dex.get("timed_vs_diag_max_diff"), 0.0, 0.0)
                and _finite_in_range(dex.get("timed_argmax_match"), 1.0, 1.0)
                # R2-8b Fix: Reject ANY positive pruning evidence or nonzero certified_delta in exact_eager records!
                and _finite_in_range(dex.get("certified_delta"), 0.0, 0.0)
                and _is_strict_int(dex.get("pruned_token_evals")) and dex["pruned_token_evals"] == 0
                and _finite_in_range(dex.get("token_prune_ratio"), 0.0, 0.0)
                and _is_strict_int(dex.get("pruned_cluster_evals")) and dex["pruned_cluster_evals"] == 0
                and _finite_in_range(dex.get("cluster_prune_ratio"), 0.0, 0.0)
                and _is_strict_bool(dex.get("pruning_enabled_gate")) and dex["pruning_enabled_gate"] is False
                and _is_strict_int(dex.get("local_cert_queries_checked")) and dex["local_cert_queries_checked"] == 0
                and isinstance(dex.get("timed_pruned_tokens_per_rep"), list)
                and len(dex["timed_pruned_tokens_per_rep"]) == exp_repeats
                and all(_is_strict_int(p) and p == 0 for p in dex["timed_pruned_tokens_per_rep"])
            ):
                all_eager_ok = False

        # R2-8 Fix: Validate EVERY executed decode_4k_exact_graph across ALL graph-capable arms (incl. ablations!)
        dgr = ad.get("decode_4k_exact_graph")
        if a == "qwen4_mini":
            if dgr is not None:
                all_graphs_ok = False
        else:
            g_ok, g_med_raw = _valid_graph_rec(dgr)
            recomp_med_graph[a] = g_med_raw
            if not g_ok:
                all_graphs_ok = False
            if isinstance(dgr, dict):
                for dk_v in ("peak_vram_mib", "peak_reserved_vram_mib"):
                    if not _finite_in_range(dgr.get(dk_v), 0.0, VRAM_ALLOC_CEILING_MIB):
                        all_vram_ok = False
                        arm_vram_valid = False
                if not _finite_in_range(dgr.get("device_used_vram_mib"), 0.0, VRAM_CAP_MIB):
                    all_vram_ok = False
                    arm_vram_valid = False
                else:
                    if _finite_in_range(dgr.get("peak_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                        dec_allocs.append(float(dgr["peak_vram_mib"]))
                    if _finite_in_range(dgr.get("peak_reserved_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                        dec_res.append(float(dgr["peak_reserved_vram_mib"]))
                    dec_devs.append(float(dgr["device_used_vram_mib"]))
            else:
                all_vram_ok = False
                arm_vram_valid = False

        dsp = ad.get("decode_4k_sparse_clustered")
        if a != "fc_net_v2":
            if dsp is not None:
                all_vram_ok = False
        elif dsp is not None:
            if not isinstance(dsp, dict):
                all_vram_ok = False
                arm_vram_valid = False
            else:
                for dk_v in ("peak_vram_mib", "peak_reserved_vram_mib"):
                    if not _finite_in_range(dsp.get(dk_v), 0.0, VRAM_ALLOC_CEILING_MIB):
                        all_vram_ok = False
                        arm_vram_valid = False
                if not _finite_in_range(dsp.get("device_used_vram_mib"), 0.0, VRAM_CAP_MIB):
                    all_vram_ok = False
                    arm_vram_valid = False
                else:
                    if _finite_in_range(dsp.get("peak_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                        dec_allocs.append(float(dsp["peak_vram_mib"]))
                    if _finite_in_range(dsp.get("peak_reserved_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                        dec_res.append(float(dsp["peak_reserved_vram_mib"]))
                    dec_devs.append(float(dsp["device_used_vram_mib"]))

        for sub_dec in (dex, dgr, dsp):
            if isinstance(sub_dec, dict):
                pa_d, pr_d, pd_d = sub_dec.get("peak_vram_mib"), sub_dec.get("peak_reserved_vram_mib"), sub_dec.get("device_used_vram_mib")
                if _finite_in_range(pa_d, 0.0, VRAM_ALLOC_CEILING_MIB) and _finite_in_range(pr_d, 0.0, VRAM_ALLOC_CEILING_MIB) and _finite_in_range(pd_d, 0.0, VRAM_CAP_MIB):
                    if float(pa_d) > float(pr_d) + 1e-6 or float(pr_d) > float(pd_d) + 1e-6:
                        all_vram_ok = False

        # R2-8 Fix: Cross-check aggregate memory peaks against every constituent phase!
        if arm_vram_valid and dec_allocs and dec_res and dec_devs:
            if float(ad["peak_decode_vram_mib"]) + 1e-6 < max(dec_allocs):
                all_vram_ok = False
            min_res_req = max(float(ad["peak_train_vram_mib"]), float(ad["peak_eval_vram_mib"]), float(ad["peak_decode_vram_mib"]), max(dec_res))
            if float(ad["peak_reserved_vram_mib"]) + 1e-6 < min_res_req:
                all_vram_ok = False
            min_dev_req = max(float(ad["peak_reserved_vram_mib"]), max(dec_devs))
            if float(ad["device_used_peak_mib"]) + 1e-6 < min_dev_req:
                all_vram_ok = False

    b_v2_sp = arms["fc_net_v2"].get("decode_4k_sparse_clustered")
    b_v2_gr = arms["fc_net_v2"].get("decode_4k_exact_graph")
    b_ll_gr = arms["llama"].get("decode_4k_exact_graph")
    b_qw_ex = arms["qwen4_mini"].get("decode_4k_exact_eager")

    # R2-8 + R2-8b + R3-1 Fix: Constrain token pruning (<= exp_max_prunable) AND cluster pruning
    # (exact integer ceiling <= (C_max-2)/C_max = 126/128 = 0.984375 with min_keep_clusters=2) + valid masks!
    sparse_counts_ok = False
    sp_med_ok, sp_med_raw = (False, float("nan"))
    exp_head_queries = sum(8 + (2 if ((exp_prefill + k_i) % 4 == 3) else 0) for k_i in range(exp_steps))
    c_max_proto = min(128, max(1, exp_prefill // 8))
    if isinstance(b_v2_sp, dict):
        sp_med_ok, sp_med_raw = _valid_window_median(b_v2_sp, exp_repeats)
        tot_ev = b_v2_sp.get("total_causal_token_evals")
        pr_ev = b_v2_sp.get("pruned_token_evals")
        rep_ratio = b_v2_sp.get("token_prune_ratio")
        tot_c_ev = b_v2_sp.get("total_cluster_evals")
        pr_c_ev = b_v2_sp.get("pruned_cluster_evals")
        cl_ratio = b_v2_sp.get("cluster_prune_ratio")
        gate_thr = b_v2_sp.get("prune_auto_gate_threshold")
        tp_reps = b_v2_sp.get("timed_pruned_tokens_per_rep")
        vm_reps = b_v2_sp.get("timed_valid_masks_per_rep")
        d_vm = b_v2_sp.get("diag_valid_masks")
        cluster_math_ok = (
            _is_strict_int(tot_c_ev) and exp_head_queries <= tot_c_ev <= c_max_proto * exp_head_queries
            and _is_strict_int(pr_c_ev) and 0 <= pr_c_ev <= tot_c_ev - exp_head_queries
            and (pr_c_ev * c_max_proto <= max(0, c_max_proto - 2) * tot_c_ev)
            and _finite_in_range(cl_ratio, 0.0, 1.0)
            and abs(float(cl_ratio) - (float(pr_c_ev) / float(tot_c_ev))) <= 1e-9
            and ((pr_ev == 0 and pr_c_ev == 0) or (_is_strict_int(pr_ev) and pr_ev > 0 and pr_c_ev > 0))
        )
        if (
            _is_strict_int(tot_ev) and tot_ev == exp_causal_evals
            and _is_strict_int(pr_ev) and 0 <= pr_ev <= exp_max_prunable
            and _finite_in_range(gate_thr, 0.50, 0.50)
            and _finite_in_range(rep_ratio, float(gate_thr), 1.0)
            and cluster_math_ok
            and isinstance(tp_reps, list) and len(tp_reps) == exp_repeats
            and all(_is_strict_int(p) and p == pr_ev for p in tp_reps)
            and isinstance(vm_reps, list) and len(vm_reps) == exp_repeats
            and all(_is_strict_int(vm) and vm == exp_cert_queries for vm in vm_reps)
            and _is_strict_int(d_vm) and d_vm == exp_cert_queries
        ):
            recomp_ratio = float(pr_ev) / float(tot_ev)
            sparse_counts_ok = (recomp_ratio >= float(gate_thr)) and (abs(float(rep_ratio) - recomp_ratio) <= 1e-9)

    sp_e2e_err = b_v2_sp.get("end_to_end_logit_max_err") if isinstance(b_v2_sp, dict) else None
    sp_e2e_arg = b_v2_sp.get("end_to_end_argmax_match") if isinstance(b_v2_sp, dict) else None
    sp_zero_err_consistent = (not _finite_in_range(sp_e2e_err, 0.0, 0.0)) or _finite_in_range(sp_e2e_arg, 1.0, 1.0)

    sparse_ok = bool(
        isinstance(b_v2_sp, dict)
        and b_v2_sp.get("mode") == "sparse_clustered"
        and sparse_counts_ok
        and _is_strict_int(b_v2_sp.get("prefill_len")) and b_v2_sp["prefill_len"] == exp_prefill
        and _is_strict_int(b_v2_sp.get("decode_steps")) and b_v2_sp["decode_steps"] == exp_steps
        and _is_strict_int(b_v2_sp.get("validated_steps")) and b_v2_sp["validated_steps"] == exp_steps
        and _is_strict_int(b_v2_sp.get("n_repeats")) and b_v2_sp["n_repeats"] == exp_repeats
        and sp_med_ok
        and _is_strict_bool(b_v2_sp.get("all_finite")) and b_v2_sp["all_finite"] is True
        and _is_strict_bool(b_v2_sp.get("sparse_all_finite")) and b_v2_sp["sparse_all_finite"] is True
        and _is_strict_bool(b_v2_sp.get("timed_all_finite")) and b_v2_sp["timed_all_finite"] is True
        and _is_strict_bool(b_v2_sp.get("timed_cert_all_ok")) and b_v2_sp["timed_cert_all_ok"] is True
        and _is_strict_bool(b_v2_sp.get("timed_selection_exact")) and b_v2_sp["timed_selection_exact"] is True
        and _is_strict_bool(b_v2_sp.get("timed_pruned_exact")) and b_v2_sp["timed_pruned_exact"] is True
        and _is_strict_bool(b_v2_sp.get("timed_cluster_counts_exact")) and b_v2_sp["timed_cluster_counts_exact"] is True
        and _finite_in_range(b_v2_sp.get("timed_repeat_max_diff"), 0.0, 0.0)
        and _finite_in_range(b_v2_sp.get("timed_vs_diag_max_diff"), 0.0, 0.0)
        and _finite_in_range(b_v2_sp.get("timed_argmax_match"), 1.0, 1.0)
        and _is_strict_bool(b_v2_sp.get("local_attention_cert_ok")) and b_v2_sp["local_attention_cert_ok"] is True
        and _is_strict_int(b_v2_sp.get("local_cert_violations")) and b_v2_sp["local_cert_violations"] == 0
        and _is_strict_int(b_v2_sp.get("local_cert_queries_checked")) and b_v2_sp["local_cert_queries_checked"] == exp_cert_queries
        and _finite_in_range(b_v2_sp.get("local_cert_max_ratio"), 0.0, 1.0)
        and _finite_in_range(b_v2_sp.get("certified_delta"), 1e-3 - 1e-12, 1e-3 + 1e-12)
        and _finite_in_range(sp_e2e_err, 0.0, E2E_SPARSE_LOGIT_MAX_ERR)
        and _finite_in_range(sp_e2e_arg, 0.99, 1.0)
        and _is_exact_step_fraction(sp_e2e_arg, exp_steps)
        and sp_zero_err_consistent
        and _is_strict_bool(b_v2_sp.get("pruning_enabled_gate")) and b_v2_sp["pruning_enabled_gate"] is True
    )

    speed_ok = False
    vram_rel_ok = False
    if all_vram_ok and all_eager_ok and sparse_ok and all_graphs_ok and isinstance(b_qw_ex, dict):
        # R2-8 Fix: Compute speed threshold DIRECTLY from RECOMPUTED raw window medians (never stored medians!)
        ll_gr_bps = recomp_med_graph["llama"]
        qw_ex_bps = recomp_med_eager["qwen4_mini"]
        v2_gr_bps = recomp_med_graph["fc_net_v2"]
        v2_sp_bps = sp_med_raw
        speed_ok = max(v2_gr_bps, v2_sp_bps) >= 1.8 * max(ll_gr_bps, qw_ex_bps)
        # R2-8 Fix: Exact relative VRAM comparison with ZERO undeclared slack!
        v2_vram = max(float(b_v2_gr["peak_vram_mib"]), float(b_v2_sp["peak_vram_mib"]))
        base_vram = max(float(b_ll_gr["peak_vram_mib"]), float(b_qw_ex["peak_vram_mib"]))
        vram_rel_ok = v2_vram <= base_vram

    gates["KG_V2_3_pruning_speed_and_vram"] = bool(all_vram_ok and all_eager_ok and sparse_ok and all_graphs_ok and speed_ok and vram_rel_ok)

    # KG-V2-4: Directly verify EVERY integrity sub-field (incl. arm identity, finite log_temps, & teardown reserved!)
    exp_n_temps = {"llama": 0, "qwen4_mini": 0, "fc_static_deep": 4, "fc_v2_no_comp": 8, "fc_net_v2": 8}
    kg4_ok = True
    for a in STAGE2_ARMS:
        ad = arms[a]
        if not (_is_strict_bool(ad.get("train_integrity_ok")) and ad["train_integrity_ok"] is True):
            kg4_ok = False
        if "post_teardown_allocated_bytes" not in ad or not _is_strict_int(ad["post_teardown_allocated_bytes"]) or ad["post_teardown_allocated_bytes"] != 0:
            kg4_ok = False
        td_res = ad.get("post_teardown_reserved_mib")
        pk_res = ad.get("peak_reserved_vram_mib")
        if not (
            _finite_in_range(td_res, 0.0, VRAM_ALLOC_CEILING_MIB)
            and _finite_in_range(pk_res, 0.0, VRAM_ALLOC_CEILING_MIB)
            and float(td_res) <= float(pk_res) + 1e-6
        ):
            kg4_ok = False
        integ = ad.get("integrity")
        if not isinstance(integ, dict):
            kg4_ok = False
            continue
        leak_tol = 1e-5 if a == "qwen4_mini" else 0.0
        ltemps = integ.get("trained_log_temps")
        temps_ok = (
            isinstance(ltemps, list)
            and len(ltemps) == exp_n_temps[a]
            and all(_finite_in_range(t, -10.0, 10.0) for t in ltemps)
        )
        if not (
            integ.get("arm") == a
            and temps_ok
            and _is_strict_bool(integ.get("all_params_finite")) and integ["all_params_finite"] is True
            and _is_strict_bool(integ.get("all_probe_grads_finite")) and integ["all_probe_grads_finite"] is True
            and isinstance(integ.get("dead_tensors"), list) and len(integ["dead_tensors"]) == 0
            and _is_strict_bool(integ.get("leak_ok")) and integ["leak_ok"] is True
            and _finite_in_range(integ.get("trained_causal_leak"), 0.0, leak_tol)
            and _is_strict_bool(integ.get("archive_sound_ok")) and integ["archive_sound_ok"] is True
            and _is_strict_bool(integ.get("pass")) and integ["pass"] is True
        ):
            kg4_ok = False

    if "post_exit_vram_mib" in summary and summary["post_exit_vram_mib"] is not None:
        if not _finite_in_range(summary["post_exit_vram_mib"], 0.0, POST_EXIT_VRAM_CAP_MIB - 1e-6):
            kg4_ok = False
    gates["KG_V2_4_integrity_and_soundness"] = kg4_ok

    require(len(gates) == 4, "Expected all 4 Stage-2 kill gates")
    return {"status": "PASS" if all(gates.values()) else "FAIL", "gates": gates}


# ---------------------------------------------------------------------------
# Full Clean Rollback Helper (B11 + N4 Fix: Zero Grads Before Snapshot!)
# ---------------------------------------------------------------------------


def capture_full_training_snapshot(
    model: torch.nn.Module,
    opt: torch.optim.Optimizer,
    rng: random.Random,
    device: torch.device,
) -> dict[str, Any]:
    """B11 + N4 Fix: Clear preexisting grads & capture CPU-resident snapshot of model, optimizer, & RNGs."""
    opt.zero_grad(set_to_none=True)
    raw_opt = opt.state_dict()
    opt_cpu = {
        "param_groups": copy.deepcopy(raw_opt["param_groups"]),
        "state": {
            pid: {
                sk: (sv.detach().cpu().clone() if torch.is_tensor(sv) else copy.deepcopy(sv))
                for sk, sv in st.items()
            }
            for pid, st in raw_opt["state"].items()
        },
    }
    snap: dict[str, Any] = {
        "model": {k: v.detach().cpu().clone() for k, v in model.state_dict().items()},
        "opt": opt_cpu,
        "py_rng": rng.getstate(),
        "torch_rng": torch.get_rng_state().clone(),
    }
    if device.type == "cuda":
        snap["cuda_rng"] = [s.clone() for s in torch.cuda.get_rng_state_all()]
    return snap


def restore_full_training_snapshot(
    model: torch.nn.Module,
    opt: torch.optim.Optimizer,
    rng: random.Random,
    device: torch.device,
    snap: dict[str, Any],
) -> None:
    """B11 Fix: Restore live model, optimizer (onto device), Python/Torch/CUDA RNGs, and clear gradients."""
    opt.zero_grad(set_to_none=True)
    model.load_state_dict({k: v.to(device) for k, v in snap["model"].items()})
    opt_rest = {
        "param_groups": copy.deepcopy(snap["opt"]["param_groups"]),
        "state": {
            pid: {
                sk: (
                    sv.clone() if (torch.is_tensor(sv) and sk == "step")
                    else (sv.to(device).clone() if torch.is_tensor(sv) else copy.deepcopy(sv))
                )
                for sk, sv in st.items()
            }
            for pid, st in snap["opt"]["state"].items()
        },
    }
    opt.load_state_dict(opt_rest)
    rng.setstate(snap["py_rng"])
    torch.set_rng_state(snap["torch_rng"].clone())
    if device.type == "cuda" and "cuda_rng" in snap:
        torch.cuda.set_rng_state_all([s.clone() for s in snap["cuda_rng"]])


def compute_exact_eq_work_examples(arm: str, seq_len: int, target_flops: int) -> int:
    """B10 Fix: Exact integer example count minimizing |6 * N * alg_macs - target_flops|."""
    alg_macs = charged_train_macs_per_seq_v2(arm, seq_len, executed=False)
    return max(1, int(round(target_flops / float(6 * alg_macs))))


# ---------------------------------------------------------------------------
# Complete R4 CPU Self-Test Suite (--cpu-selftest, ZERO GPU, Defeats R2-1..11!)
# ---------------------------------------------------------------------------


class _SyncOpTracer(TorchDispatchMode):
    """R2-7 Verification Tracer: counts scalar extractions (.item), nonzero ops, AND Python-data tensor constructions (lift_fresh)."""

    def __init__(self) -> None:
        super().__init__()
        self.scalar_ops = 0
        self.nonzero_ops = 0
        self.host_tensor_ops = 0

    def __torch_dispatch__(self, func, types, args=(), kwargs=None):
        name = str(func)
        if "_local_scalar_dense" in name:
            self.scalar_ops += 1
        if "nonzero" in name:
            self.nonzero_ops += 1
        if "lift_fresh" in name:
            self.host_tensor_ops += 1
        return func(*args, **(kwargs or {}))


def _make_verified_passing_fixture(target_flops: int) -> dict[str, Any]:
    """B8 + R2-8 + R3-1 Fix: Clean 5-arm fixture conforming to ALL immutable Stage-2 protocol dimensions."""
    exp_causal, exp_queries = expected_fc_v2_decode_counts(4096, 128, frame_size=4)
    pruned_ev = int(round(0.72 * exp_causal))
    prune_ratio = float(pruned_ev) / float(exp_causal)
    base_tasks_256 = {
        "recall_exact": 0.80, "recall_fuzzy": 0.75, "copy_uniform": 0.98, "copy_struct": 0.99,
        "state_parity": 0.80, "state_nonabelian": 0.50, "arith_binary": 1.00, "arith_decimal": 0.20,
    }
    base_tasks_1024 = {
        "recall_exact": 0.50, "recall_fuzzy": 0.45, "copy_uniform": 0.72, "copy_struct": 0.80,
        "state_parity": 0.65, "state_nonabelian": 0.40, "arith_binary": 0.995, "arith_decimal": 0.15,
    }
    m256 = sum(base_tasks_256.values()) / len(base_tasks_256)
    m1024 = sum(base_tasks_1024.values()) / len(base_tasks_1024)

    def _ev(lm256: float, lm1024: float) -> dict[str, Any]:
        return {
            "lm_nats_256": lm256, "lm_bpb_256": lm256 / math.log(2.0),
            "lm_nats_1024": lm1024, "lm_bpb_1024": lm1024 / math.log(2.0),
            "tasks_256": dict(base_tasks_256), "tasks_1024": dict(base_tasks_1024),
            "macro_acc_256": m256, "macro_acc_1024": m1024,
        }

    exp_n_temps = {"llama": 0, "qwen4_mini": 0, "fc_static_deep": 4, "fc_v2_no_comp": 8, "fc_net_v2": 8}
    arms: dict[str, Any] = {}
    for a in STAGE2_ARMS:
        lm256 = 1.25 if a == "fc_net_v2" else 1.40
        lm1024 = 1.22 if a == "fc_net_v2" else 1.45
        bps_ex = 500.0 if a != "qwen4_mini" else 130.0
        bps_gr = 2000.0 if a == "fc_net_v2" else 1000.0
        vram_dec = 120.0 if a != "qwen4_mini" else 720.0
        vram_dec_peak = 150.0 if a == "fc_net_v2" else vram_dec
        vram_res_peak = max(650.0, vram_dec_peak + 50.0)
        dev_used_peak = max(900.0, vram_res_peak + 100.0)
        alg_m = charged_train_macs_per_seq_v2(a, 256, executed=False)
        exec_m = charged_train_macs_per_seq_v2(a, 256, executed=True)
        n_ex = compute_exact_eq_work_examples(a, 256, target_flops)
        n_ex_t = n_ex + 160
        has_partial = (n_ex % 16) != 0
        n_steps = ((n_ex // 16) + (1 if has_partial else 0)) + ((n_ex_t - n_ex) // 16)
        arms[a] = {
            "steps": n_steps,
            "seen_examples": n_ex_t,
            "train_only_s": 139.8,
            "eq_work_examples_actual": n_ex,
            "algorithmic_flops_eq_work": 6 * n_ex * alg_m,
            "executed_flops_eq_work": 6 * n_ex * exec_m,
            "eq_time_examples_actual": n_ex_t,
            "algorithmic_flops_eq_time": 6 * n_ex_t * alg_m,
            "executed_flops_eq_time": 6 * n_ex_t * exec_m,
            "eq_time_train_s": 139.8,
            "peak_train_vram_mib": 500.0,
            "peak_eval_vram_mib": 400.0,
            "peak_decode_vram_mib": vram_dec_peak,
            "peak_reserved_vram_mib": vram_res_peak,
            "device_used_peak_mib": dev_used_peak,
            "physical_vram_monitor_backend": "nvml",
            "physical_vram_monitor_samples": 7200,
            "post_teardown_allocated_bytes": 0,
            "post_teardown_reserved_mib": 0.0,
            "train_integrity_ok": True,
            "equal_work_eval": _ev(lm256, lm1024),
            "equal_time_eval": _ev(lm256, lm1024),
            "decode_4k_exact_eager": {
                "mode": "exact_eager",
                "prefill_len": 4096, "decode_steps": 128, "validated_steps": 128, "n_repeats": 5,
                "median_window_bytes_per_s": bps_ex, "window_bytes_per_s_all": [bps_ex] * 5,
                "peak_vram_mib": vram_dec, "peak_reserved_vram_mib": vram_dec + 50.0, "device_used_vram_mib": vram_dec + 100.0,
                "certified_delta": 0.0, "pruned_token_evals": 0, "token_prune_ratio": 0.0,
                "total_cluster_evals": 0, "pruned_cluster_evals": 0, "cluster_prune_ratio": 0.0,
                "pruning_enabled_gate": False, "local_cert_queries_checked": 0,
                "timed_pruned_tokens_per_rep": [0] * 5,
                "all_finite": True, "timed_all_finite": True, "timed_repeat_max_diff": 0.0,
                "timed_vs_diag_max_diff": 0.0, "timed_argmax_match": 1.0,
            },
            "decode_4k_exact_graph": (
                None if a == "qwen4_mini" else {
                    "mode": "exact_cuda_graph",
                    "cuda_graph_captured": True, "prefill_len": 4096, "decode_steps": 128, "validated_steps": 128,
                    "n_repeats": 5, "median_window_bytes_per_s": bps_gr, "window_bytes_per_s_all": [bps_gr] * 5,
                    "peak_vram_mib": vram_dec, "peak_reserved_vram_mib": vram_dec + 50.0, "device_used_vram_mib": vram_dec + 100.0,
                    "graph_all_finite": True, "timed_all_finite": True, "timed_ids_exact": True,
                    "graph_vs_eager_argmax_match": 1.0, "graph_vs_eager_max_logit_err": 0.01,
                    "graph_repeat_max_diff": 0.0,
                }
            ),
            "decode_4k_sparse_clustered": (
                None if a != "fc_net_v2" else {
                    "mode": "sparse_clustered",
                    "prefill_len": 4096, "decode_steps": 128, "validated_steps": 128, "n_repeats": 5,
                    "certified_delta": 1e-3, "median_window_bytes_per_s": 1900.0, "window_bytes_per_s_all": [1900.0] * 5,
                    "peak_vram_mib": 150.0, "peak_reserved_vram_mib": 200.0, "device_used_vram_mib": 300.0,
                    "all_finite": True, "sparse_all_finite": True, "timed_all_finite": True, "timed_cert_all_ok": True,
                    "timed_selection_exact": True, "timed_pruned_exact": True, "timed_cluster_counts_exact": True,
                    "timed_valid_masks_per_rep": [exp_queries] * 5,
                    "diag_valid_masks": exp_queries,
                    "timed_pruned_tokens_per_rep": [pruned_ev] * 5,
                    "timed_repeat_max_diff": 0.0, "timed_vs_diag_max_diff": 0.0, "timed_argmax_match": 1.0,
                    "local_attention_cert_ok": True, "local_cert_queries_checked": exp_queries,
                    "local_cert_violations": 0, "local_cert_max_ratio": 0.12,
                    "total_causal_token_evals": exp_causal, "pruned_token_evals": pruned_ev,
                    "token_prune_ratio": prune_ratio,
                    "total_cluster_evals": 139264, "pruned_cluster_evals": 100270,
                    "cluster_prune_ratio": 100270.0 / 139264.0,
                    "prune_auto_gate_threshold": 0.50, "pruning_enabled_gate": True,
                    "end_to_end_logit_max_err": 0.05, "end_to_end_argmax_match": 1.0,
                }
            ),
            "integrity": {
                "arm": a,
                "all_params_finite": True, "all_probe_grads_finite": True, "dead_tensors": [],
                "leak_ok": True, "trained_causal_leak": 0.0, "archive_sound_ok": True,
                "trained_log_temps": [2.5] * exp_n_temps[a],
                "pass": True,
            },
        }
    return {"arms": arms, "post_exit_vram_mib": 2.0}


_FINALIZE_INPROC_LOCK = threading.Lock()


def finalize_post_exit_vram_dict(
    data: dict[str, Any],
    post_exit_vram_mib: float,
    expected_run_id: str | None = None,
    run_rc: int | None = None,
    expected_seeds: tuple[str, ...] = IMMUTABLE_STAGE2_SEEDS,
) -> tuple[dict[str, Any], int]:
    """R2-11 Fix: Strict one-shot, immutable-seed, non-empty-run-id, explicit-rc, no-promotion fail-closed finalizer."""
    out = copy.deepcopy(data) if isinstance(data, dict) else {}
    raw_finalized = out.get("finalized")
    prior_status = out.get("overall_status")
    has_preexisting_terminal = (
        ("guarded_run_rc" in out and out["guarded_run_rc"] is not None)
        or ("prior_overall_status" in out and out["prior_overall_status"] is not None)
        or ("post_exit_vram_mib" in out and out["post_exit_vram_mib"] is not None)
    )
    strict_pending_unfinalized = _is_strict_bool(raw_finalized) and (raw_finalized is False)

    out["prior_overall_status"] = prior_status
    out["finalized"] = True
    out["post_exit_vram_mib"] = float(post_exit_vram_mib) if (not isinstance(post_exit_vram_mib, bool) and isinstance(post_exit_vram_mib, (int, float))) else float("nan")
    out["guarded_run_rc"] = int(run_rc) if _is_strict_int(run_rc) else None

    vram_ok = _finite_in_range(post_exit_vram_mib, 0.0, POST_EXIT_VRAM_CAP_MIB - 1e-6)
    seeds_arg_ok = isinstance(expected_seeds, (tuple, list)) and tuple(expected_seeds) == IMMUTABLE_STAGE2_SEEDS
    rec_exp_seeds = out.get("expected_seeds")
    rec_seeds_meta_ok = isinstance(rec_exp_seeds, list) and tuple(rec_exp_seeds) == IMMUTABLE_STAGE2_SEEDS
    run_id_ok = (
        isinstance(expected_run_id, str)
        and len(expected_run_id.strip()) > 0
        and isinstance(out.get("run_id"), str)
        and out.get("run_id") == expected_run_id
    )
    run_rc_present = _is_strict_int(run_rc)
    proto = dict(DEFAULT_PROTOCOL)
    exp_target_flops = 6 * 6176 * charged_train_macs_per_seq_v2("llama", int(proto["seq_len"]), executed=False)
    target_flops = out.get("target_algorithmic_flops")
    slot_s = out.get("slot_seconds")
    pc = out.get("param_counts")
    pc_ok = (
        isinstance(pc, dict)
        and all(_is_strict_int(pc.get(a)) and pc[a] > 0 for a in STAGE2_ARMS)
        and all(abs(pc[a] - pc["llama"]) / float(pc["llama"]) <= PARAM_PARITY_MAX_REL for a in STAGE2_ARMS)
    )
    meta_ok = (
        _is_strict_int(target_flops) and target_flops == exp_target_flops
        and _finite_in_range(slot_s, float(proto["slot_seconds"]), float(proto["slot_seconds"]))
        and pc_ok
        and rec_seeds_meta_ok
    )
    seeds_dict = out.get("seeds")
    seeds_present_ok = (
        isinstance(seeds_dict, dict)
        and sorted(seeds_dict.keys()) == sorted(IMMUTABLE_STAGE2_SEEDS)
        and all(isinstance(seeds_dict[s], dict) and isinstance(seeds_dict[s].get("arms"), dict) for s in IMMUTABLE_STAGE2_SEEDS)
    )

    all_seeds_pass = False
    prior_seed_gates_consistent = False
    if seeds_present_ok and meta_ok and seeds_arg_ok:
        all_seeds_pass = True
        prior_seed_gates_consistent = True
        any_prior_seed_failed = False
        for s in IMMUTABLE_STAGE2_SEEDS:
            sd = seeds_dict[s]
            prior_kg = sd.get("kill_gates")
            sd["prior_kill_gates"] = copy.deepcopy(prior_kg)

            kg_pre_exit = evaluate_kill_gates_v2(
                {"arms": sd.get("arms", {})},
                target_algorithmic_flops=target_flops,
                require_cuda_graph=True,
                protocol=proto,
            )
            kg_post_exit = evaluate_kill_gates_v2(
                {"arms": sd.get("arms", {}), "post_exit_vram_mib": float(post_exit_vram_mib)},
                target_algorithmic_flops=target_flops,
                require_cuda_graph=True,
                protocol=proto,
            )
            # R2-11 Fix: Validate & preserve existing per-seed kill_gates before replacement!
            prior_kg_valid = (
                isinstance(prior_kg, dict)
                and prior_kg.get("status") in ("PASS", "FAIL")
                and isinstance(prior_kg.get("gates"), dict)
                and set(prior_kg["gates"].keys()) == set(EXPECTED_KILL_GATES)
                and all(_is_strict_bool(prior_kg["gates"][gk]) for gk in EXPECTED_KILL_GATES)
                and prior_kg["status"] == ("PASS" if all(prior_kg["gates"].values()) else "FAIL")
                and prior_kg == kg_pre_exit
            )
            if not prior_kg_valid:
                prior_seed_gates_consistent = False
            elif prior_kg["status"] != "PASS":
                any_prior_seed_failed = True
                if prior_status == "PENDING_POST_EXIT_VRAM_PASS":
                    prior_seed_gates_consistent = False

            sd["kill_gates"] = kg_post_exit
            if kg_post_exit["status"] != "PASS":
                all_seeds_pass = False
        if prior_status == "FAIL_SCIENTIFIC_GATES" and not any_prior_seed_failed:
            prior_seed_gates_consistent = False

    if not strict_pending_unfinalized:
        out["overall_status"] = "FAIL_ALREADY_FINALIZED_OR_INVALID_FLAG"
        return out, 1
    if has_preexisting_terminal:
        out["overall_status"] = "FAIL_PREEXISTING_TERMINAL_EVIDENCE"
        return out, 1
    if not run_rc_present:
        out["overall_status"] = "FAIL_MISSING_RUN_RC"
        return out, 1
    if not seeds_arg_ok:
        out["overall_status"] = "FAIL_INVALID_EXPECTED_SEEDS"
        return out, 1
    if not vram_ok:
        out["overall_status"] = "FAIL_POST_EXIT_VRAM_LEAK"
        return out, 1
    if not run_id_ok:
        out["overall_status"] = "FAIL_STALE_OR_MISSING_RUN_ID"
        return out, 1
    if run_rc not in (0, 2):
        out["overall_status"] = "FAIL_INCOMPLETE_OR_CRASHED"
        return out, 1
    if not (meta_ok and seeds_present_ok):
        out["overall_status"] = "FAIL_INCOMPLETE_EVIDENCE"
        return out, 1
    if not prior_seed_gates_consistent:
        out["overall_status"] = "FAIL_CONTRADICTORY_SEED_VERDICT"
        return out, 1
    if prior_status == "PENDING_POST_EXIT_VRAM_PASS" and run_rc == 0 and all_seeds_pass:
        out["overall_status"] = "PASS"
        return out, 0
    if prior_status == "FAIL_SCIENTIFIC_GATES" and run_rc == 2:
        out["overall_status"] = "FAIL"
        return out, 2
    if prior_status == "PENDING_POST_EXIT_VRAM_PASS" and not all_seeds_pass:
        out["overall_status"] = "FAIL"
        return out, 2
    out["overall_status"] = "FAIL_TERMINAL_OR_INVALID_STATE"
    return out, 1


def _finalize_serialized_txn(
    read_fn: Callable[[], dict[str, Any]],
    write_fn: Callable[[dict[str, Any]], None],
    post_exit_vram_mib: float,
    expected_run_id: str | None = None,
    run_rc: int | None = None,
    expected_seeds: tuple[str, ...] = IMMUTABLE_STAGE2_SEEDS,
) -> int:
    """R2-11 Fix: In-process serialized read-validate-commit transaction (never overwrites already-finalized records!)."""
    with _FINALIZE_INPROC_LOCK:
        data = read_fn()
        if not isinstance(data, dict):
            return 1
        if data.get("finalized") is True:
            return 1
        final_data, rc = finalize_post_exit_vram_dict(
            data,
            post_exit_vram_mib=post_exit_vram_mib,
            expected_run_id=expected_run_id,
            run_rc=run_rc,
            expected_seeds=expected_seeds,
        )
        write_fn(final_data)
        return rc


def finalize_post_exit_vram(
    json_path: pathlib.Path,
    post_exit_vram_mib: float,
    expected_run_id: str | None = None,
    run_rc: int | None = None,
    expected_seeds: tuple[str, ...] = IMMUTABLE_STAGE2_SEEDS,
) -> int:
    """R2-11 Fix: Transactionally serialized one-shot finalization (in-process lock + OS fcntl.flock)."""
    if not json_path.is_file():
        return 1
    lock_path = json_path.with_suffix(json_path.suffix + ".finalize.lock")
    lock_fd: int | None = None
    try:
        lock_fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR, 0o600)
        fcntl.flock(lock_fd, fcntl.LOCK_EX)

        def _read_disk() -> dict[str, Any]:
            return json.loads(json_path.read_text())

        def _write_disk(obj: dict[str, Any]) -> None:
            atomic_write_json(json_path, obj)

        try:
            return _finalize_serialized_txn(
                _read_disk,
                _write_disk,
                post_exit_vram_mib=post_exit_vram_mib,
                expected_run_id=expected_run_id,
                run_rc=run_rc,
                expected_seeds=expected_seeds,
            )
        except (OSError, ValueError):
            return 1
    except OSError:
        return 1
    finally:
        if lock_fd is not None:
            try:
                fcntl.flock(lock_fd, fcntl.LOCK_UN)
            finally:
                os.close(lock_fd)


def run_cpu_selftest(out_json: pathlib.Path | None = None) -> dict[str, Any]:
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'Set CUDA_VISIBLE_DEVICES="" for CPU selftest')
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    device = torch.device("cpu")
    report: dict[str, Any] = {"mode": "stage2_cpu_selftest_post_r2"}

    # --- Gate 1: Strict <=0.05% param parity (N6) + B9 tri-solve MACs + B10 exact eq-work ---
    param_counts = {arm: count_params(build_arm_v2(arm)) for arm in CORE_ARMS}
    ref_p = param_counts["llama"]
    max_rel = max(abs(c - ref_p) / float(ref_p) for c in param_counts.values())
    require(max_rel <= PARAM_PARITY_MAX_REL, f"N6 param parity violated: {max_rel:.5%}")
    macs_alg = {arm: charged_train_macs_per_seq_v2(arm, 256, executed=False) for arm in CORE_ARMS}
    macs_exec = {arm: charged_train_macs_per_seq_v2(arm, 256, executed=True) for arm in CORE_ARMS}
    require(macs_exec["qwen4_mini"] == 196902912 and macs_exec["fc_static_deep"] == 265945088, macs_exec)
    require(macs_exec["fc_v2_no_comp"] == 282656768 and macs_exec["fc_net_v2"] == 282697728, macs_exec)
    require(charged_train_macs_per_seq_v2("fc_net_v2", 40, executed=True) > charged_train_macs_per_seq_v2("fc_net_v2", 40, executed=False), "B9 pad")
    target_flops = 6 * 6176 * macs_alg["llama"]
    eq_w_err = {}
    for arm in CORE_ARMS:
        n_ex = compute_exact_eq_work_examples(arm, 256, target_flops)
        rel_err = abs(6 * n_ex * macs_alg[arm] - target_flops) / float(target_flops)
        require(rel_err <= EQ_WORK_FLOP_TOL, f"B10 eq-work err on {arm}: {rel_err}")
        eq_w_err[arm] = {"examples": n_ex, "rel_err": rel_err}
    report["gate1_param_macs_b9_b10"] = {"param_counts": param_counts, "max_rel_delta": max_rel, "macs_alg_256": macs_alg, "macs_exec_256": macs_exec, "eq_work_b10": eq_w_err, "pass": True}
    print(f"[Gate 1 PASS] 5-arm param max_delta={max_rel:.5%}<=0.05% | B9 exec MACs v2={macs_exec['fc_net_v2']:,} qw={macs_exec['qwen4_mini']:,} | B10 max_eqW_err={max(v['rel_err'] for v in eq_w_err.values()):.5%}")

    # --- Gate 2A: Exact 0.0 FP64 leak, stream/prefill/static parity, N2 ent rows, B6 MoE + R2-5 COMPLETE Qwen aux grad leak! ---
    seq_bytes = list(b"The quick brown fox jumps over 123 lazy dogs!\n\t\x00\xff")
    x_test = torch.tensor([seq_bytes[:27], seq_bytes[::-1][:27]], dtype=torch.long)
    y_test = torch.tensor([seq_bytes[1:28], seq_bytes[::-1][1:28]], dtype=torch.long)
    stream_checks: dict[str, Any] = {}
    for arm in CORE_ARMS:
        torch.manual_seed(370)
        m = build_arm_v2(arm).double().eval()
        with torch.no_grad():
            par_logits, _ = m(x_test)
            max_leak = 0.0
            for cut in (1, 3, 4, 7, 11, 16, 23):
                alt = x_test.clone(); alt[:, cut:] = (alt[:, cut:] + 13) % 256
                alt_logits, _ = m(alt)
                max_leak = max(max_leak, float((par_logits[:, :cut] - alt_logits[:, :cut]).abs().max().item()))
            max_trunc = 0.0
            for cut in (1, 2, 3, 4, 5, 11, 17, 26):
                tr_logits, _ = m(x_test[:, :cut])
                max_trunc = max(max_trunc, float((par_logits[:, :cut] - tr_logits).abs().max().item()))
            max_stream = 0.0
            for bi in range(x_test.shape[0]):
                st = LlamaStream(m) if arm == "llama" else (Qwen4MiniStream(m) if arm == "qwen4_mini" else FCNetV2Stream(m, certified_delta=0.0))
                inc = []
                for tok in x_test[bi].tolist():
                    out = st.step(tok)
                    inc.append(out[0] if isinstance(out, tuple) else out)
                max_stream = max(max_stream, float((par_logits[bi] - torch.stack(inc, dim=0)).abs().max().item()))
            prefill_err, static_err = 0.0, 0.0
            if arm in ("fc_static_deep", "fc_v2_no_comp", "fc_net_v2"):
                st_pf = FCNetV2Stream(m, certified_delta=0.0)
                pf_last = st_pf.prefill(x_test[0, :19].tolist())
                prefill_err = max(prefill_err, float((pf_last - par_logits[0, 18]).abs().max().item()))
                for pos in range(19, 27):
                    l_pos, _ = st_pf.step_tensor(x_test[0, pos : pos + 1])
                    prefill_err = max(prefill_err, float((l_pos - par_logits[0, pos]).abs().max().item()))
                sd = StaticFCNetV2Decoder(m, max_len=32)
                sd_last = sd.prefill(x_test[0, :19].tolist())
                static_err = max(static_err, float((sd_last - par_logits[0, 18]).abs().max().item()))
                for pos in range(19, 27):
                    l_pos, _ = sd.step_tensor(x_test[0, pos : pos + 1], torch.tensor([pos + 1], dtype=torch.long))
                    static_err = max(static_err, float((l_pos - par_logits[0, pos]).abs().max().item()))
            elif arm == "llama":
                sd_l = StaticLlamaDecoder(m, max_len=32)
                sd_last = sd_l.prefill(x_test[0, :19].tolist())
                static_err = max(static_err, float((sd_last - par_logits[0, 18]).abs().max().item()))
                for pos in range(19, 27):
                    l_pos = sd_l.step_tensor(x_test[0, pos : pos + 1], torch.tensor([pos], dtype=torch.long))
                    static_err = max(static_err, float((l_pos - par_logits[0, pos]).abs().max().item()))
        require(max_leak == 0.0 and max_trunc < 1e-11 and max_stream < 1e-11 and prefill_err < 1e-11 and static_err < 1e-11, (arm, max_leak, max_trunc, max_stream, prefill_err, static_err))
        stream_checks[arm] = {"leak": max_leak, "trunc": max_trunc, "stream": max_stream, "prefill_err": prefill_err, "static_err": static_err}

    # N2 direct per-token entropy row invariance
    torch.manual_seed(371)
    m_ent = build_arm_v2("fc_net_v2").double().eval()
    with torch.no_grad():
        _, aux_a, tr_a = m_ent(x_test, targets=y_test, return_ent_rows=True)
        x_f = x_test.clone(); x_f[:, 16:] = (x_f[:, 16:] + 29) % 256
        _, _, tr_b = m_ent(x_f, targets=y_test, return_ent_rows=True)
        ent_row_leak = max(float((ea[:, :, :16] - eb[:, :, :16]).abs().max().item()) for ea, eb in zip(tr_a["ent_rows"], tr_b["ent_rows"]))
        require(ent_row_leak == 0.0 and float(aux_a.item()) > 0.0, f"N2 ent leak={ent_row_leak}")
        _, _, tr_v2 = m_ent(torch.randint(0, 256, (1, 64)), return_trace=True)
        eim1_v2 = eim1_slow_clock_slack_diagnostic(tr_v2["release_positions"], frame_size=4)
    require(eim1_v2["min_gap"] == 4 and eim1_v2["max_gap"] == 4 and eim1_v2["slack_grid"]["B2_L4"] == 3, eim1_v2)

    # B6 + R2-5 Regression Test: Complete Qwen4Mini loss (CE + ALL 4 MoE aux + QSA indexer aux!)
    # Exact R2-5 counterexample: seq 0..20 with token 8 -> 0, then mutate tokens 11..20 -> 0!
    # Tests: (a) direct MoE aux grad on moes[0], AND (b) complete Qwen4Mini.forward(inp, targets) loss
    #        grad wrt prefix index-query iq[:, :10] (exact R2-5 hook!), last-layer router logits [:10],
    #        and prefix output logits[:, :10] (all have ZERO downstream causal path to t>=10 -> diff MUST be 0.0!).
    torch.manual_seed(377)
    m_qw = build_arm_v2("qwen4_mini").double()
    x_moe_a = torch.randn(1, 20, m_qw.cfg.d_model, dtype=torch.float64, requires_grad=True)
    x_moe_b = x_moe_a.detach().clone()
    x_moe_b[:, 10:] = torch.randn(1, 10, m_qw.cfg.d_model, dtype=torch.float64)
    x_moe_b.requires_grad_(True)
    _, aux_m1 = m_qw.moes[0](x_moe_a)
    _, aux_m2 = m_qw.moes[0](x_moe_b)
    b6_moe_grad_diff = float((torch.autograd.grad(aux_m1, x_moe_a)[0][:, :10] - torch.autograd.grad(aux_m2, x_moe_b)[0][:, :10]).abs().max().item())
    require(b6_moe_grad_diff == 0.0, f"B6 MoE aux grad leak: {b6_moe_grad_diff}")

    seq_r25 = list(range(21)); seq_r25[8] = 0
    seq_r25_mut = list(seq_r25)
    for j in range(11, 21):
        seq_r25_mut[j] = 0
    inp1 = torch.tensor([seq_r25[:20]], dtype=torch.long)
    tgt1 = torch.tensor([seq_r25[1:21]], dtype=torch.long)
    inp2 = torch.tensor([seq_r25_mut[:20]], dtype=torch.long)
    tgt2 = torch.tensor([seq_r25_mut[1:21]], dtype=torch.long)

    def _run_qw_complete_loss_grads(inp_t: torch.Tensor, tgt_t: torch.Tensor):
        m_qw.zero_grad(set_to_none=True)
        captured: dict[str, torch.Tensor] = {}

        def _hook_iq(_mod, _inp, out):
            out.retain_grad()
            captured["iq"] = out

        def _hook_r_last(_mod, _inp, out):
            out.retain_grad()
            captured["r_last"] = out

        h1 = m_qw.mixers[-1].idx_qn.register_forward_hook(_hook_iq)
        h2 = m_qw.moes[-1].router.register_forward_hook(_hook_r_last)
        try:
            logits, full_aux = m_qw(inp_t, targets=tgt_t)
            logits.retain_grad()
            total_loss = F.cross_entropy(logits.reshape(-1, 256), tgt_t.reshape(-1)) + full_aux
            total_loss.backward()
        finally:
            h1.remove()
            h2.remove()
        return (
            logits.detach().clone(),
            captured["iq"].detach().clone(),
            captured["iq"].grad.detach().clone(),
            captured["r_last"].grad.detach().clone(),
            logits.grad.detach().clone(),
        )

    l_q1, iq_q1, giq_q1, gr_q1, gl_q1 = _run_qw_complete_loss_grads(inp1, tgt1)
    l_q2, iq_q2, giq_q2, gr_q2, gl_q2 = _run_qw_complete_loss_grads(inp2, tgt2)
    r25_fwd_logit_diff = float((l_q1[:, :10] - l_q2[:, :10]).abs().max().item())
    r25_fwd_iq_diff = float((iq_q1[:, :10] - iq_q2[:, :10]).abs().max().item())
    r25_iq_grad_diff = float((giq_q1[:, :10] - giq_q2[:, :10]).abs().max().item())
    r25_iq_pos7_grad = float(giq_q1[:, 7].abs().max().item())
    r25_router_last_grad_diff = float((gr_q1[:10] - gr_q2[:10]).abs().max().item())
    r25_logit_grad_diff = float((gl_q1[:, :10] - gl_q2[:, :10]).abs().max().item())
    require(
        r25_fwd_logit_diff == 0.0
        and r25_fwd_iq_diff == 0.0
        and r25_iq_grad_diff == 0.0
        and r25_iq_pos7_grad > 0.0
        and r25_router_last_grad_diff == 0.0
        and r25_logit_grad_diff == 0.0,
        f"R2-5 complete Qwen loss leak: fwd={r25_fwd_logit_diff} iq={r25_iq_grad_diff} pos7={r25_iq_pos7_grad} rlast={r25_router_last_grad_diff} lgrad={r25_logit_grad_diff}",
    )

    report["gate2a_causality_b6_r25_n2"] = {
        "arms": stream_checks, "n2_ent_row_leak": ent_row_leak,
        "b6_moe_grad_diff": b6_moe_grad_diff,
        "r25_iq_grad_diff": r25_iq_grad_diff,
        "r25_iq_pos7_grad": r25_iq_pos7_grad,
        "r25_router_last_grad_diff": r25_router_last_grad_diff,
        "eim1_rigid_slack": eim1_v2, "pass": True,
    }
    print(f"[Gate 2A PASS] 5-arm FP64 leak=0.0 | N2 ent=0.0 | B6+R2-5 complete Qwen loss grad leak=0.0 (iq@7={r25_iq_pos7_grad:.2e}) | static v2={stream_checks['fc_net_v2']['static_err']:.2e}")

    # --- Gate 2B: Defeats ALL B1, B2, B3, B4, B7, R2-1, R2-2, R2-3, R2-4, N2, PTE Counterexamples! ---
    # B1 CEs 1, 2, 3 + overflow fail-closed
    a_b1_1 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_b1_1.build_prefill_clusters(torch.tensor([[[1.0, 0.0], [-1.0, 0.0]]], dtype=torch.float64), torch.ones(1, 2, 2, dtype=torch.float64), chronological=True, block_size=2)
    require(float(a_b1_1.block_upper_bounds(torch.tensor([[1e-200, 0.0]], dtype=torch.float64))[0, 0].item()) >= 1e-200, "B1-CE1")

    a_b1_2 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_b1_2.build_prefill_clusters(torch.tensor([[[0.0, 0.0], [0.0, 0.0], [-10.0, 0.0]]], dtype=torch.float64), torch.tensor([[[1e-200, 0.0], [1e-200, 0.0], [0.0, 0.0]]], dtype=torch.float64), chronological=True, block_size=1)
    q_b1_2 = torch.tensor([[1.0, 0.0]], dtype=torch.float64)
    y_b1_2_s = a_b1_2.query(q_b1_2, delta=1e-3, min_keep_clusters=2)
    ok_b1_2, _ = a_b1_2.verify_query_certificate(q_b1_2, y_b1_2_s, 1e-3)
    require(a_b1_2.v_max >= 1e-200 and ok_b1_2, "B1-CE2")

    a_b1_3 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 1, dtype=torch.float64))
    k_b1_3 = torch.tensor([[[1e200, 0.0], [-1e200, 0.0], [1e200, 0.0], [-1e200, 0.0], [1e200, 0.0], [-1e200, 0.0]]], dtype=torch.float64)
    v_b1_3 = torch.tensor([[[1.0], [0.0], [1.0], [0.0], [1.0], [0.0]]], dtype=torch.float64)
    a_b1_3.build_prefill_clusters(k_b1_3, v_b1_3, chronological=True, block_size=2)
    q_b1_3 = torch.tensor([[1e-200, 0.0]], dtype=torch.float64)
    y_b1_3_s = a_b1_3.query(q_b1_3, delta=1e-3, min_keep_clusters=2)
    ok_b1_3, _ = a_b1_3.verify_query_certificate(q_b1_3, y_b1_3_s, 1e-3)
    require(ok_b1_3, "B1-CE3")
    _ = a_b1_3.query(torch.tensor([[1e200, 0.0]], dtype=torch.float64), delta=1e-3, min_keep_clusters=2)
    require((not a_b1_3.last_cert_ok) and a_b1_3.last_pruned_tokens == 0, "B1-ovf")

    # R2-1 Counterexample: 32D chronological cluster {0, u*1} with u=2^-1074, q=1e300*1 -> ub MUST be >= 32 * u * 1e300!
    u_sub = math.nextafter(0.0, 1.0)
    a_r21 = ClusteredCertifiedArchive(torch.zeros(1, 32, dtype=torch.float64), torch.zeros(1, 1, dtype=torch.float64))
    k_r21 = torch.stack((torch.zeros(32, dtype=torch.float64), torch.full((32,), u_sub, dtype=torch.float64)), dim=0).unsqueeze(0)
    a_r21.build_prefill_clusters(k_r21, torch.ones(1, 2, 1, dtype=torch.float64), chronological=True, block_size=2)
    q_r21 = torch.full((1, 32), 1e300, dtype=torch.float64)
    ub_r21 = float(a_r21.block_upper_bounds(q_r21)[0, 0].item())
    exact_r21 = 32.0 * (u_sub * 1e300)
    require(math.isfinite(ub_r21) and ub_r21 >= exact_r21, f"R2-1 FAILED: ub={ub_r21} < exact={exact_r21}")

    # R2-2 Counterexample: 3 chronological clusters of 1365 tokens, all v=1, null=-100, c0=-37, c1={0,-37..}, c2=-100, delta=1e-16!
    a_r22 = ClusteredCertifiedArchive(torch.tensor([[-100.0]], dtype=torch.float64), torch.tensor([[1.0]], dtype=torch.float64))
    c0 = torch.full((1365, 1), -37.0, dtype=torch.float64)
    c1 = torch.full((1365, 1), -37.0, dtype=torch.float64); c1[0, 0] = 0.0
    c2 = torch.full((1365, 1), -100.0, dtype=torch.float64)
    k_r22 = torch.cat((c0, c1, c2), dim=0).unsqueeze(0)
    a_r22.build_prefill_clusters(k_r22, torch.ones(1, 4095, 1, dtype=torch.float64), chronological=True, block_size=1365)
    q_r22 = torch.tensor([[1.0]], dtype=torch.float64)
    y_r22_s = a_r22.query(q_r22, delta=1e-16, min_keep_clusters=2)
    ok_r22, rat_r22 = a_r22.verify_query_certificate(q_r22, y_r22_s, 1e-16)
    require(ok_r22 and rat_r22 <= 1.0, f"R2-2 FAILED: ok={ok_r22}, rat={rat_r22}")

    # R2-3 Counterexample: 3 clusters of 64 tokens, null=0, c0/c1={-40, -900*63}, c2={-746*64}, delta=2*u_sub -> MUST prune 0 tokens!
    a_r23 = ClusteredCertifiedArchive(torch.tensor([[0.0]], dtype=torch.float64), torch.tensor([[0.0]], dtype=torch.float64))
    c_a = torch.full((64, 1), -900.0, dtype=torch.float64); c_a[0, 0] = -40.0
    c_b = torch.full((64, 1), -746.0, dtype=torch.float64)
    k_r23 = torch.cat((c_a, c_a.clone(), c_b), dim=0).unsqueeze(0)
    a_r23.build_prefill_clusters(k_r23, torch.ones(1, 192, 1, dtype=torch.float64), chronological=True, block_size=64)
    _ = a_r23.query(torch.tensor([[1.0]], dtype=torch.float64), delta=2.0 * u_sub, min_keep_clusters=2)
    require(a_r23.last_pruned_tokens == 0, f"R2-3 FAILED: pruned {a_r23.last_pruned_tokens} tokens at subnormal delta!")

    # R2-4 Counterexamples (ALL 4: direct m_lb=1024, input-aliasing immunity + forced NaN dot bound, corrupted cardinality 64->1, & faulty producer _rigorous_logsumexp_lower=1024!)
    a_r24 = ClusteredCertifiedArchive(torch.tensor([[0.0]], dtype=torch.float64), torch.tensor([[0.0]], dtype=torch.float64))
    a_r24.build_prefill_clusters(torch.zeros(1, 3, 1, dtype=torch.float64), torch.zeros(1, 3, 1, dtype=torch.float64), chronological=True, block_size=1)
    q_r24 = torch.tensor([[1.0]], dtype=torch.float64)
    y_r24 = a_r24.query(q_r24, delta=1e-3, min_keep_clusters=2)
    a_r24.last_m_lb = torch.tensor([[1024.0]], dtype=torch.float64)
    a_r24.last_kept_cluster_mask = torch.tensor([[True, True, False]], dtype=torch.bool)
    ok_r24, _ = a_r24.verify_query_certificate(q_r24, y_r24, 1e-3)
    require(not ok_r24, "R2-4 CE0 FAILED: verifier accepted corrupted m_lb=1024 & 0.25 dropped mass!")

    k_r24_1 = torch.tensor([[[0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [-1e-199, 0.0], [-1e-199, 0.0]]], dtype=torch.float64)
    a_r24_1 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_r24_1.build_prefill_clusters(k_r24_1, torch.zeros(1, 6, 2, dtype=torch.float64), chronological=True, block_size=2)
    k_r24_1[0, 5] = torch.tensor([0.0, -1e200], dtype=torch.float64)  # external mutation MUST NOT alias archive!
    q_r24_1 = torch.tensor([[1e200, 0.0]], dtype=torch.float64)
    y_r24_1 = a_r24_1.query(q_r24_1, delta=1e-3, min_keep_clusters=2)
    ok_r24_1_clean, _ = a_r24_1.verify_query_certificate(q_r24_1, y_r24_1, 1e-3)
    require(ok_r24_1_clean and float(a_r24_1.k_clus[0, 2, 1, 1].item()) == 0.0, "R2-4 CE1 aliasing immunity failed!")
    a_r24_1.k_clus[0, 2, 1] = torch.tensor([0.0, -1e200], dtype=torch.float64)  # internal corruption forcing NaN independent dot!
    ok_r24_1_nan, _ = a_r24_1.verify_query_certificate(q_r24_1, y_r24_1, 1e-3)
    require(not ok_r24_1_nan, "R2-4 CE1 FAILED: verifier accepted NaN independent dot bound!")

    k_r24_2 = torch.cat((torch.zeros(1, 128, 2, dtype=torch.float64), torch.full((1, 64, 2), -5.0, dtype=torch.float64)), dim=1)
    a_r24_2 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_r24_2.build_prefill_clusters(k_r24_2, torch.zeros(1, 192, 2, dtype=torch.float64), chronological=True, block_size=64)
    a_r24_2.clus_counts[0, 2] = 1.0  # tamper cached cardinality 64 -> 1!
    q_r24_2 = torch.tensor([[1.0, 0.0]], dtype=torch.float64)
    y_r24_2 = a_r24_2.query(q_r24_2, delta=1e-3, min_keep_clusters=2)
    ok_r24_2, _ = a_r24_2.verify_query_certificate(q_r24_2, y_r24_2, 1e-3)
    require(not ok_r24_2, "R2-4 CE2 FAILED: verifier accepted corrupted cluster cardinality!")

    a_r24_3 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_r24_3.build_prefill_clusters(torch.zeros(1, 3, 2, dtype=torch.float64), torch.zeros(1, 3, 2, dtype=torch.float64), chronological=True, block_size=1)
    orig_prod_lse = ClusteredCertifiedArchive.__dict__["_rigorous_logsumexp_lower"]
    ClusteredCertifiedArchive._rigorous_logsumexp_lower = staticmethod(lambda d, m: torch.full((d.shape[0], 1), 1024.0, dtype=torch.float64))
    try:
        q_r24_3 = torch.zeros(1, 2, dtype=torch.float64)
        y_r24_3 = a_r24_3.query(q_r24_3, delta=1e-3, min_keep_clusters=2)
        ok_r24_3, _ = a_r24_3.verify_query_certificate(q_r24_3, y_r24_3, 1e-3)
    finally:
        ClusteredCertifiedArchive._rigorous_logsumexp_lower = orig_prod_lse
    require(not ok_r24_3, "R2-4 CE3 FAILED: shared producer _rigorous_logsumexp_lower fault fooled verifier!")

    # R2-4 R4 Counterexamples (CE4: corrupted shared _head_idx_cache (0,1)->(2,3) in FP64 & BF16;
    # CE5: external null-value mutation aliasing; CE6: monkey-patched certified_error_bound=1024!)
    for dt_ce4 in (torch.float64, torch.bfloat16):
        k_n4 = torch.zeros(4, 2, dtype=dt_ce4)
        v_n4 = torch.zeros(4, 2, dtype=dt_ce4)
        a_ce4 = ClusteredCertifiedArchive(k_n4, v_n4)
        k_c4 = torch.zeros(4, 3, 2, dtype=dt_ce4)
        k_c4[2:, 2, 0] = -20.0
        v_c4 = torch.zeros(4, 3, 2, dtype=dt_ce4)
        v_c4[:2, 2, 0] = 1.0
        a_ce4.build_prefill_clusters(k_c4, v_c4, chronological=True, block_size=1)
        a_ce4._head_idx_cache[(0, 1)] = torch.tensor([2, 3], dtype=torch.long)
        q_ce4 = torch.tensor([[1.0, 0.0], [1.0, 0.0]], dtype=dt_ce4)
        y_ce4 = a_ce4.query(q_ce4, delta=1e-3, min_keep_clusters=2, head_indices=(0, 1))
        ok_ce4, _ = a_ce4.verify_query_certificate(q_ce4, y_ce4, 1e-3, head_indices=(0, 1))
        require(not ok_ce4, f"R2-4 CE4 FAILED ({dt_ce4}): corrupted _head_idx_cache fooled verifier!")

    k_n5 = torch.zeros(1, 2, dtype=torch.float64)
    v_n5 = torch.zeros(1, 2, dtype=torch.float64)
    a_ce5 = ClusteredCertifiedArchive(k_n5, v_n5)
    v_n5[0, 0] = 250.0  # external mutation MUST NOT alias archive null value!
    y_ce5 = a_ce5.query(torch.zeros(1, 2, dtype=torch.float64), delta=0.0)
    require(float(y_ce5.abs().max().item()) == 0.0, f"R2-4 CE5 FAILED: null value aliased -> {y_ce5}")

    a_ce6 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_ce6.build_prefill_clusters(torch.zeros(1, 3, 2, dtype=torch.float64), torch.zeros(1, 3, 2, dtype=torch.float64), chronological=True, block_size=1)
    q_ce6 = torch.zeros(1, 2, dtype=torch.float64)
    _ = a_ce6.query(q_ce6, delta=1e-3, min_keep_clusters=2)
    a_ce6.certified_error_bound = lambda *a, **kw: 1024.0  # type: ignore[method-assign]
    ok_ce6, _ = a_ce6.verify_query_certificate(q_ce6, torch.full((1, 2), 10.0, dtype=torch.float64), 1e-3)
    require(not ok_ce6, "R2-4 CE6 FAILED: monkey-patched certified_error_bound=1024 fooled verifier!")

    # B2, B3, B4, B7, Clustered>=80%, N2(W1/W2/W3), PTE
    k_null_b2 = torch.zeros(1, 32, dtype=torch.bfloat16)
    k_null_b2[0, 0] = float(2 ** 65); k_null_b2[0, 1] = -1024.0; k_null_b2[0, 2] = -float(2 ** 65); k_null_b2[0, 3] = 1024.0
    k_b2 = torch.zeros(1, 24, 32, dtype=torch.bfloat16)
    for ci in range(3):
        k_b2[0, ci * 8 : (ci + 1) * 8, 4 + ci] = 1.0
    a_b2 = ClusteredCertifiedArchive(k_null_b2, torch.zeros(1, 1, dtype=torch.bfloat16), n_clusters=3)
    a_b2.build_prefill_clusters(k_b2, torch.ones(1, 24, 1, dtype=torch.bfloat16), chronological=True, block_size=8)
    q_b2 = torch.zeros(1, 32, dtype=torch.bfloat16); q_b2[0, :4] = 1.0
    _ = a_b2.query(q_b2, delta=1e-3, min_keep_clusters=2)
    require(a_b2.last_pruned_tokens == 0, f"B2 FAILED: pruned {a_b2.last_pruned_tokens}")

    a_b3 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float32), torch.ones(1, 1, dtype=torch.float32))
    bnd_b3_dual = a_b3.certified_error_bound(1e-3, out_dtype=torch.bfloat16, compare_both_cast=True)
    require(bnd_b3_dual >= 0.0078125, f"B3 dual-cast FAILED: {bnd_b3_dual}")

    a_b4 = ClusteredCertifiedArchive(torch.zeros(2, 4, dtype=torch.float64), torch.zeros(2, 4, dtype=torch.float64))
    a_b4.build_prefill_clusters(torch.randn(2, 32, 4, dtype=torch.float64), torch.randn(2, 32, 4, dtype=torch.float64), chronological=True, block_size=16)
    for _ in range(5):
        a_b4.push_step(torch.randn(2, 4, dtype=torch.float64), torch.randn(2, 4, dtype=torch.float64))
    _ = a_b4.query(torch.randn(2, 4, dtype=torch.float64), delta=1e-3, min_keep_clusters=1)
    require(a_b4.last_total_causal_tokens == 74, f"B4 denom={a_b4.last_total_causal_tokens}")

    a_b7 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 1, dtype=torch.float64))
    a_b7.build_prefill_clusters(torch.zeros(1, 16, 2, dtype=torch.float64), torch.ones(1, 16, 1, dtype=torch.float64), chronological=True, block_size=16)
    a_b7.build_prefill_clusters(torch.zeros(1, 1, 2, dtype=torch.float64), torch.zeros(1, 1, 1, dtype=torch.float64), chronological=True, block_size=16)
    require(float(a_b7.query(torch.zeros(1, 2, dtype=torch.float64), delta=0.0).item()) == 0.0 and a_b7.n_clusters == 0, "B7")

    torch.manual_seed(371)
    H_t, dk, dv, n_toks = 4, 32, 32, 1024
    k_null = F.normalize(torch.randn(H_t, dk, dtype=torch.float64), dim=-1)
    v_null = torch.randn(H_t, dv, dtype=torch.float64)
    keys_all = torch.zeros(H_t, n_toks, dk, dtype=torch.float64)
    vals_all = torch.randn(H_t, n_toks, dv, dtype=torch.float64) * 0.5
    for h in range(H_t):
        centers = F.normalize(torch.randn(32, dk, dtype=torch.float64), dim=-1) * math.sqrt(dk)
        for i in range(n_toks):
            k_i = centers[i % 32] + 0.12 * torch.randn(dk, dtype=torch.float64)
            keys_all[h, i] = k_i / k_i.pow(2).mean().sqrt()
    arch_cl = ClusteredCertifiedArchive(k_null, v_null, n_clusters=64, n_iters=6)
    arch_cl.build_prefill_clusters(keys_all, vals_all, chronological=False)
    arch_ch = ClusteredCertifiedArchive(k_null, v_null, n_clusters=64)
    arch_ch.build_prefill_clusters(keys_all, vals_all, chronological=True, block_size=16)
    scale_25 = math.exp(2.5) / math.sqrt(dk)
    q_cl = torch.stack([keys_all[h, 77] * scale_25 for h in range(H_t)], dim=0)
    y_cl_s = arch_cl.query(q_cl, delta=1e-3, min_keep_clusters=2)
    cl_ok, cl_rat = arch_cl.verify_query_certificate(q_cl, y_cl_s, 1e-3)
    cl_tok_prune = arch_cl.last_pruned_tokens / max(1, arch_cl.last_total_causal_tokens)
    _ = arch_ch.query(q_cl, delta=1e-3, min_keep_clusters=2)
    ch_tok_prune = arch_ch.last_pruned_tokens / max(1, arch_ch.last_total_causal_tokens)
    require(cl_ok and cl_tok_prune >= 0.80 and cl_tok_prune > ch_tok_prune, (cl_ok, cl_rat, cl_tok_prune, ch_tok_prune))

    report["gate2b_archive_r21_to_r24"] = {
        "r21_ub": ub_r21, "r21_exact": exact_r21, "r22_ok": ok_r22, "r22_ratio": rat_r22,
        "r23_pruned": a_r23.last_pruned_tokens,
        "r24_all7_rejected": (not ok_r24) and (not ok_r24_1_nan) and (not ok_r24_2) and (not ok_r24_3) and (not ok_ce4) and (not ok_ce6),
        "b2_2p65_pruned": a_b2.last_pruned_tokens, "b3_dual_bnd": bnd_b3_dual,
        "clustered_tok_prune": cl_tok_prune, "chrono_tok_prune": ch_tok_prune, "pass": True,
    }
    print(
        f"[Gate 2B PASS] R2-1(subnorm ub={ub_r21:.3e}>={exact_r21:.3e}) R2-2(N-acc rat={rat_r22:.2e}) "
        f"R2-3(log-drop pruned=0) R2-4(7/7 indep fault-inj rejected) B1/B2/B3/B4/B7=OK | tok_prune={cl_tok_prune:.3f}"
    )

    # --- Gate 2C: B1 BF16 AMP + R2-6 timed-output fault injection + R2-7 ZERO scalar/nonzero across ALL 6 decode paths + B11 rollback! ---
    x_amp = torch.randint(0, 256, (2, 32))
    y_amp = torch.randint(0, 256, (2, 32))
    for arm in CORE_ARMS:
        torch.manual_seed(380)
        m_amp = build_arm_v2(arm).float()
        with torch.amp.autocast(device_type="cpu", dtype=torch.bfloat16):
            lg, ax = m_amp(x_amp, targets=y_amp)
            ls = F.cross_entropy(lg.reshape(-1, 256).float(), y_amp.reshape(-1)) + ax
        require(bool(torch.isfinite(ls).item()), f"B1 BF16 AMP fail on {arm}")
        ls.backward()
        require(all(p.grad is not None and bool(torch.isfinite(p.grad).all().item()) for p in m_amp.parameters()), f"B1 grad fail on {arm}")

    # R2-6 Regression Test: Corrupting ANY timed output MUST fail _validate_timed_outputs!
    good_dg = torch.zeros(4, 256)
    bad_tl = torch.zeros(2, 4, 256); bad_tl[1, 2, 0] = float("nan")
    bad_ti = torch.zeros(2, 4, dtype=torch.long)
    tv_bad = _validate_timed_outputs(bad_tl, bad_ti, good_dg, timed_cert_ok=torch.ones(2, 4, dtype=torch.bool))
    require(not tv_bad["timed_all_finite"], f"R2-6 NaN timed output not caught: {tv_bad}")
    bad_cert = torch.ones(2, 4, dtype=torch.bool); bad_cert[0, 3] = False
    tv_badc = _validate_timed_outputs(torch.zeros(2, 4, 256), bad_ti, good_dg, timed_cert_ok=bad_cert)
    require(not tv_badc["timed_cert_all_ok"], f"R2-6 timed cert fail not caught: {tv_badc}")

    # R2-7 Regression Test: Verify 0 scalar, 0 nonzero, AND 0 Python-data tensor constructions (lift_fresh)
    # on BOTH ordinary AND release steps across ALL 6 decode paths!
    tok1 = torch.tensor([42], dtype=torch.long)
    pos66 = torch.tensor([66], dtype=torch.long)
    pos67 = torch.tensor([67], dtype=torch.long)
    pos68 = torch.tensor([68], dtype=torch.long)
    pref66 = list(range(66))
    sync_counts: dict[str, tuple[int, int, int]] = {}
    with torch.no_grad():
        m_ll_t = build_arm_v2("llama").to(torch.bfloat16).eval()
        st_ll_t = LlamaStream(m_ll_t); m_ll_t(torch.tensor([pref66]), kv_caches=st_ll_t.caches, offset=0); st_ll_t.t = 66
        with _SyncOpTracer() as tr:
            _ = st_ll_t.step_tensor(tok1).argmax()
        sync_counts["llama_eager"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)

        sd_ll_t = StaticLlamaDecoder(m_ll_t, 80); sd_ll_t.prefill(pref66)
        with _SyncOpTracer() as tr:
            _ = sd_ll_t.step_tensor(tok1, pos66).argmax()
        sync_counts["llama_static"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)

        m_qw_t = build_arm_v2("qwen4_mini").to(torch.bfloat16).eval()
        st_qw_t = Qwen4MiniStream(m_qw_t); m_qw_t(torch.tensor([pref66]), states=st_qw_t.states, offset=0); st_qw_t.t = 66
        with _SyncOpTracer() as tr:
            _ = st_qw_t.step_tensor(tok1).argmax()
        sync_counts["qwen4_eager"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)

        m_v2_t = build_arm_v2("fc_net_v2").to(torch.bfloat16).eval()
        st_ex_t = FCNetV2Stream(m_v2_t, certified_delta=0.0); st_ex_t.prefill(pref66)
        with _SyncOpTracer() as tr:
            lg_eo, fired_eo = st_ex_t.step_tensor(tok1, sync_telemetry=False); _ = lg_eo.argmax()
        require(not fired_eo, "Expected ordinary step at t=66")
        sync_counts["fc_v2_eager_ord"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)
        with _SyncOpTracer() as tr:
            lg_er, fired_er = st_ex_t.step_tensor(tok1, sync_telemetry=False); _ = lg_er.argmax()
        require(fired_er, "Expected release step at t=67")
        sync_counts["fc_v2_eager_rel"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)

        st_sp_t = FCNetV2Stream(m_v2_t, certified_delta=1e-3); st_sp_t.prefill(pref66)
        with _SyncOpTracer() as tr:
            lg_so, fired_so = st_sp_t.step_tensor(tok1, sync_telemetry=False); _ = lg_so.argmax()
        require(not fired_so, "Expected sparse ordinary step at t=66")
        sync_counts["fc_v2_sparse_ord"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)
        with _SyncOpTracer() as tr:
            lg_sr, fired_sr = st_sp_t.step_tensor(tok1, sync_telemetry=False); _ = lg_sr.argmax()
        require(fired_sr, "Expected sparse release step at t=67")
        sync_counts["fc_v2_sparse_rel"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)

        sd_v2_t = StaticFCNetV2Decoder(m_v2_t, 80); sd_v2_t.prefill(pref66)
        with _SyncOpTracer() as tr:
            lg_go, fired_go = sd_v2_t.step_tensor(tok1, pos67); _ = lg_go.argmax()
        require(not fired_go, "Expected static ordinary step at t=66")
        sync_counts["fc_v2_static_ord"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)
        with _SyncOpTracer() as tr:
            lg_gr, fired_gr = sd_v2_t.step_tensor(tok1, pos68); _ = lg_gr.argmax()
        require(fired_gr, "Expected static release step at t=67")
        sync_counts["fc_v2_static_rel"] = (tr.scalar_ops, tr.nonzero_ops, tr.host_tensor_ops)

    for p_name, (sc, nz, ht) in sync_counts.items():
        require(sc == 0 and nz == 0 and ht == 0, f"R2-7 asymmetric sync in {p_name}: scalar={sc}, nonzero={nz}, host_tensor={ht}")

    # R3-1 Regression Test: Forcing dense selection during timed sparse windows while keeping sparse diagnostic replay
    # MUST be caught (timed_selection_exact=False, timed_pruned_exact=False, pruning_enabled_gate=False)!
    torch.manual_seed(385)
    m_r31 = build_arm_v2("fc_net_v2").to(torch.bfloat16).eval()
    with torch.no_grad():
        for blk in m_r31.blocks:
            if blk.attn is not None:
                blk.attn.log_temp.fill_(3.5)
        if m_r31.compiler is not None:
            m_r31.compiler.slow_log_temp.fill_(3.5)
    raw_r31 = bytes(([10, 20, 30, 40] * 16) + ([10, 20, 30, 40, 200, 210, 220, 230] * 4))
    orig_arch_query = ClusteredCertifiedArchive.query

    def _r31_fault_query(self, q_scaled, delta=0.0, min_keep_clusters=2, head_indices=None, sync_telemetry=True):
        # Force dense (delta=0.0) ONLY on timed calls (sync_telemetry=False), keep real sparse on diag!
        eff_delta = 0.0 if (not sync_telemetry and delta > 0.0) else delta
        return orig_arch_query(self, q_scaled, delta=eff_delta, min_keep_clusters=min_keep_clusters, head_indices=head_indices, sync_telemetry=sync_telemetry)

    ClusteredCertifiedArchive.query = _r31_fault_query  # type: ignore[method-assign]
    try:
        r31_res = benchmark_decode_eager_or_sparse("fc_net_v2", m_r31, raw_r31, device=device, prefill_len=64, decode_steps=8, n_repeats=2, certified_delta=1e-3)
    finally:
        ClusteredCertifiedArchive.query = orig_arch_query  # type: ignore[method-assign]
    require(
        r31_res["pruned_token_evals"] > 0
        and r31_res["token_prune_ratio"] >= 0.50
        and r31_res["timed_pruned_tokens_per_rep"] == [0, 0]
        and (not r31_res["timed_selection_exact"])
        and (not r31_res["timed_pruned_exact"])
        and (not r31_res["pruning_enabled_gate"]),
        f"R3-1 FAIL-OPEN: forced-dense timed run admitted: {r31_res}",
    )

    # R3-1 R4 Counterexamples: (a) Missing masks (None) on BOTH timed & diagnostic sides MUST fail closed;
    # (b) Per-step offsetting per-query count swap ([q0, q1] -> [q0+1, q1-1]) MUST fail closed!
    orig_step_embed = FCNetV2Stream._step_from_embed

    def _r31_none_masks(self, x_t, verify_local_cert=False, sync_telemetry=True):
        out_l, fired = orig_step_embed(self, x_t, verify_local_cert=verify_local_cert, sync_telemetry=sync_telemetry)
        self.last_step_kept_masks = [None for _ in self.last_step_kept_masks]
        return out_l, fired

    FCNetV2Stream._step_from_embed = _r31_none_masks  # type: ignore[method-assign]
    try:
        r31_none = benchmark_decode_eager_or_sparse("fc_net_v2", m_r31, raw_r31, device=device, prefill_len=64, decode_steps=8, n_repeats=2, certified_delta=1e-3)
    finally:
        FCNetV2Stream._step_from_embed = orig_step_embed  # type: ignore[method-assign]
    require(
        r31_none["timed_valid_masks_per_rep"] == [0, 0]
        and r31_none["diag_valid_masks"] == 0
        and (not r31_none["timed_selection_exact"])
        and (not r31_none["timed_pruned_exact"])
        and (not r31_none["pruning_enabled_gate"]),
        f"R3-1 FAIL-OPEN: None==None missing masks admitted: {r31_none}",
    )

    def _r31_swap_counts(self, x_t, verify_local_cert=False, sync_telemetry=True):
        out_l, fired = orig_step_embed(self, x_t, verify_local_cert=verify_local_cert, sync_telemetry=sync_telemetry)
        if (not sync_telemetry) and len(self.last_step_pruned_per_query_t) >= 2:
            self.last_step_pruned_per_query_t[0] = self.last_step_pruned_per_query_t[0] + 1.0
            self.last_step_pruned_per_query_t[1] = self.last_step_pruned_per_query_t[1] - 1.0
        return out_l, fired

    FCNetV2Stream._step_from_embed = _r31_swap_counts  # type: ignore[method-assign]
    try:
        r31_swap = benchmark_decode_eager_or_sparse("fc_net_v2", m_r31, raw_r31, device=device, prefill_len=64, decode_steps=8, n_repeats=2, certified_delta=1e-3)
    finally:
        FCNetV2Stream._step_from_embed = orig_step_embed  # type: ignore[method-assign]
    require(
        r31_swap["timed_selection_exact"]
        and (not r31_swap["timed_pruned_exact"])
        and (not r31_swap["pruning_enabled_gate"]),
        f"R3-1 FAIL-OPEN: offsetting per-query count swap admitted: {r31_swap}",
    )

    # R2-8b R5 Counterexample: Corrupted 100% diagnostic cluster count MUST disagree with clus_mask reconstruction!
    def _r28b_corrupt_cluster_count(self, x_t, verify_local_cert=False, sync_telemetry=True):
        out_l, fired = orig_step_embed(self, x_t, verify_local_cert=verify_local_cert, sync_telemetry=sync_telemetry)
        if sync_telemetry:
            self.last_pruned_clusters = self.last_total_clusters
        return out_l, fired

    FCNetV2Stream._step_from_embed = _r28b_corrupt_cluster_count  # type: ignore[method-assign]
    try:
        r28b_bad_c = benchmark_decode_eager_or_sparse("fc_net_v2", m_r31, raw_r31, device=device, prefill_len=64, decode_steps=8, n_repeats=2, certified_delta=1e-3)
    finally:
        FCNetV2Stream._step_from_embed = orig_step_embed  # type: ignore[method-assign]
    require(
        r28b_bad_c["cluster_prune_ratio"] == 1.0
        and (not r28b_bad_c["timed_cluster_counts_exact"])
        and (not r28b_bad_c["pruning_enabled_gate"]),
        f"R2-8b FAIL-OPEN: corrupted 100% cluster count admitted: {r28b_bad_c}",
    )

    # B11 full rollback + pre-step NaN grad reject
    torch.manual_seed(384)
    m_rb = build_arm_v2("fc_net_v2").float()
    opt_rb = torch.optim.AdamW(m_rb.parameters(), lr=1e-3, foreach=False)
    rng_rb = random.Random(384)
    lg1, ax1 = m_rb(x_amp, targets=y_amp)
    (F.cross_entropy(lg1.reshape(-1, 256), y_amp.reshape(-1)) + ax1).backward()
    opt_rb.step()
    snap_rb = capture_full_training_snapshot(m_rb, opt_rb, rng_rb, device)
    exp_py, exp_th = rng_rb.random(), float(torch.rand(1).item())
    restore_full_training_snapshot(m_rb, opt_rb, rng_rb, device, snap_rb)
    _ = rng_rb.random(); _ = torch.rand(1)
    lg2, ax2 = m_rb(x_amp, targets=y_amp)
    (F.cross_entropy(lg2.reshape(-1, 256), y_amp.reshape(-1)) + ax2).backward()
    opt_rb.step()
    restore_full_training_snapshot(m_rb, opt_rb, rng_rb, device, snap_rb)
    require(
        max(float((p.detach() - snap_rb["model"][k]).abs().max().item()) for k, p in m_rb.state_dict().items()) == 0.0
        and all(p.grad is None for p in m_rb.parameters())
        and rng_rb.random() == exp_py and float(torch.rand(1).item()) == exp_th,
        "B11 rollback failed",
    )

    report["gate2c_amp_sync_r26_r27_r31_b11"] = {
        "B1_all5_amp": True, "r26_timed_fault_caught": True, "r31_all3_faults_caught": True,
        "r28b_cluster_count_corruption_caught": True,
        "r27_sync_counts": sync_counts, "B11_rollback": True, "pass": True,
    }
    print("[Gate 2C PASS] B1(all5 AMP)=OK R2-6(timed NaN/cert)=OK R3-1+R2-8b(4/4 dense+None+swap+clus100% caught)=OK R2-7(0/0/0 sync ALL 6 paths ord+rel)=OK B11=OK")

    # --- Gate 3: Zero dead tensors across ALL 5 arms + FP64 stream autograd parity ---
    grad_summary: dict[str, Any] = {}
    for arm in CORE_ARMS:
        torch.manual_seed(372)
        m = build_arm_v2(arm).double()
        x_g = torch.stack([torch.randperm(256) for _ in range(2)])[:, :65]
        x_g = torch.cat((x_g[:, :33], x_g[:, :32]), dim=1)
        logits, aux = m(x_g[:, :-1], targets=x_g[:, 1:])
        loss = F.cross_entropy(logits.reshape(-1, 256), x_g[:, 1:].reshape(-1)) + aux
        loss.backward()
        rms_vals, dead = [], []
        for name, p in m.named_parameters():
            if p.grad is None or not bool(torch.isfinite(p.grad).all().item()):
                dead.append(name)
                continue
            r = float(p.grad.square().mean().sqrt().item())
            rms_vals.append(r)
            if r == 0.0:
                dead.append(name)
        require(len(dead) == 0, f"Dead tensors in {arm}: {dead}")
        grad_summary[arm] = {"n_tensors": len(rms_vals), "min_rms": min(rms_vals), "max_rms": max(rms_vals)}

    torch.manual_seed(373)
    m_ag = FCNetV2(FCNetV2Config(d_model=32, n_layers=2, attn_layers=(0, 1), attn_heads=2, attn_head_dim=8, hd_heads=2, hd_head_dim=8, mlp_hidden=48, compiler_hidden=48)).double()
    seq_ag = torch.tensor([1, 5, 9, 13, 17, 21, 1, 5, 9, 13, 25, 29, 33], dtype=torch.long)
    w_ag = torch.randn(len(seq_ag), 256, dtype=torch.float64)
    params = tuple(m_ag.parameters())
    par_l, _ = m_ag(seq_ag.unsqueeze(0))
    g_par = torch.autograd.grad((par_l[0] * w_ag).sum(), params)
    st_ag = FCNetV2Stream(m_ag, certified_delta=0.0)
    inc_l = torch.stack([st_ag.step(c)[0] for c in seq_ag.tolist()], dim=0)
    g_inc = torch.autograd.grad((inc_l * w_ag).sum(), params)
    max_grel = max(float((a - b).abs().max().item()) / max(1.0, float(a.abs().max().item())) for a, b in zip(g_par, g_inc))
    require(max_grel < 1e-12, f"Stream autograd rel={max_grel}")
    report["gate3_gradients"] = {"arms": grad_summary, "stream_autograd_rel_diff": max_grel, "pass": True}
    print(f"[Gate 3 PASS] 0 dead tensors ALL 5 arms (v2=75 min_rms={grad_summary['fc_net_v2']['min_rms']:.2e}) stream_grad_rel={max_grel:.2e}")

    # --- Gate 4: 5-Arm Dry-Run + 30/30 R2-8 Verified-PASS-Fixture Mutations + R2-11 Finalizer Tests! ---
    raw_train = load_wikitext_bytes("train", verify_hash=True)
    raw_val = load_wikitext_bytes("validation", verify_hash=True)
    dry_arms: dict[str, Any] = {}
    for arm in CORE_ARMS:
        torch.manual_seed(370)
        rng = random.Random(370)
        m = build_arm_v2(arm).float().to(device)
        opt = torch.optim.AdamW(m.parameters(), lr=1e-3, betas=(0.9, 0.95), weight_decay=0.1, foreach=False)
        losses = []
        for _ in range(2):
            x_b, y_b = make_mixed_batch(raw_train, rng, batch_size=4, length=64, device=device)
            opt.zero_grad(set_to_none=True)
            logits, aux = m(x_b, targets=y_b)
            loss = F.cross_entropy(logits.reshape(-1, 256), y_b.reshape(-1), ignore_index=IGNORE_INDEX) + aux
            require(bool(torch.isfinite(loss).item()), f"Non-finite dry-run loss on {arm}")
            loss.backward()
            torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
            opt.step()
            losses.append(float(loss.item()))
        ev = evaluate_model(m, raw_val, seed=370, device=device, lengths=(64,), n_lm_windows=2, n_task_examples=2, eval_batch_size=2)
        ev["lm_nats_256"] = ev["lm_nats_64"]; ev["lm_nats_1024"] = ev["lm_nats_64"]
        ev["lm_bpb_256"] = ev["lm_bpb_64"]; ev["lm_bpb_1024"] = ev["lm_bpb_64"]
        ev["tasks_256"] = ev["tasks_64"]; ev["tasks_1024"] = ev["tasks_64"]
        ev["macro_acc_256"] = ev["macro_acc_64"]; ev["macro_acc_1024"] = ev["macro_acc_64"]
        dec_ex = benchmark_decode_eager_or_sparse(arm, m, raw_val, device=device, prefill_len=48, decode_steps=12, n_repeats=2, certified_delta=0.0)
        dec_gr = benchmark_decode_static_graph(arm, m, raw_val, device=device, prefill_len=48, decode_steps=12, n_repeats=2)
        dec_sp = (
            benchmark_decode_eager_or_sparse(arm, m, raw_val, device=device, prefill_len=48, decode_steps=12, n_repeats=2, certified_delta=1e-3)
            if arm == "fc_net_v2"
            else None
        )
        require(dec_ex["timed_all_finite"] and dec_ex["timed_vs_diag_max_diff"] == 0.0 and dec_ex["timed_argmax_match"] == 1.0, dec_ex)
        if dec_sp is not None:
            exp_c_dry, exp_q_dry = expected_fc_v2_decode_counts(48, 12, frame_size=4)
            require(
                dec_sp["local_attention_cert_ok"] and dec_sp["local_cert_violations"] == 0
                and dec_sp["local_cert_queries_checked"] == exp_q_dry
                and dec_sp["total_causal_token_evals"] == exp_c_dry
                and dec_sp["timed_selection_exact"] and dec_sp["timed_pruned_exact"]
                and dec_sp["timed_vs_diag_max_diff"] == 0.0 and dec_sp["timed_cert_all_ok"],
                dec_sp,
            )
        if dec_gr is not None:
            require(dec_gr["validated_steps"] == 12 and dec_gr["graph_repeat_max_diff"] == 0.0 and dec_gr["timed_ids_exact"], dec_gr)
        integ = verify_trained_arm_integrity(arm, m, raw_val, device)
        require(integ["pass"], f"Integrity failed on {arm}: {integ}")
        eq_ex_dry = compute_exact_eq_work_examples(arm, 256, target_flops)
        dry_arms[arm] = {
            "losses": losses,
            "steps": 2,
            "seen_examples": 8,
            "train_only_s": 1.0,
            "eq_work_examples_actual": eq_ex_dry,
            "algorithmic_flops_eq_work": 6 * eq_ex_dry * macs_alg[arm],
            "executed_flops_eq_work": 6 * eq_ex_dry * macs_exec[arm],
            "eq_time_examples_actual": 8,
            "algorithmic_flops_eq_time": 6 * 8 * macs_alg[arm],
            "executed_flops_eq_time": 6 * 8 * macs_exec[arm],
            "eq_time_train_s": 1.0, "peak_train_vram_mib": 0.0, "peak_eval_vram_mib": 0.0,
            "peak_decode_vram_mib": 0.0, "peak_reserved_vram_mib": 0.0, "device_used_peak_mib": 0.0,
            "physical_vram_monitor_backend": "cpu_noop", "physical_vram_monitor_samples": 1,
            "post_teardown_allocated_bytes": 0, "post_teardown_reserved_mib": 0.0,
            "equal_work_eval": ev, "equal_time_eval": ev,
            "decode_4k_exact_eager": dec_ex, "decode_4k_exact_graph": dec_gr, "decode_4k_sparse_clustered": dec_sp,
            "integrity": integ, "train_integrity_ok": True,
        }
        del m, opt
    kg_dry = evaluate_kill_gates_v2(
        {"arms": dry_arms}, target_algorithmic_flops=target_flops, require_cuda_graph=False,
        protocol={"prefill_len": 48, "decode_steps": 12, "n_repeats": 2, "slot_seconds": 140.0, "seq_len": 256, "batch_size": 4},
    )
    require(kg_dry["gates"]["KG_V2_4_integrity_and_soundness"], f"Dry KG-V2-4 failed: {kg_dry}")

    # R2-10 Regression Test: Nonfinite sample poisoning [NaN, 1, 1] -> NaN (NEVER 1!) on BOTH eager & static benchmarks
    # + continuous _PhysicalVRAMMonitor transient spike, idempotent stop() boundary sample [1, 1, 7000] / [1, 1, NaN], & NVML initial probe!
    orig_meas = globals()["_measure_device_vram_mib"]
    m_vram_t = build_arm_v2("llama").to(torch.bfloat16).eval()
    for seq_label, seq_vals, expect_nan in [("nan_first", [float("nan"), 1.0, 1.0], True), ("spike_7000", [7000.0, 1.0, 1.0], False)]:
        for bench_kind in ("eager", "static"):
            it_v = iter(seq_vals)
            globals()["_measure_device_vram_mib"] = lambda _dev, _it=it_v: (0.0, 0.0, next(_it, 1.0))
            try:
                if bench_kind == "eager":
                    rb = benchmark_decode_eager_or_sparse("llama", m_vram_t, raw_val, device=device, prefill_len=16, decode_steps=4, n_repeats=2)
                else:
                    rb = benchmark_decode_static_graph("llama", m_vram_t, raw_val, device=device, prefill_len=16, decode_steps=4, n_repeats=2)
            finally:
                globals()["_measure_device_vram_mib"] = orig_meas
            require(rb is not None, "Expected benchmark result")
            got_v = rb["device_used_vram_mib"]
            if expect_nan:
                require(math.isnan(got_v), f"R2-10 FAIL: {bench_kind} discarded NaN sample -> {got_v}")
            else:
                require(got_v == 7000.0, f"R2-10 FAIL: {bench_kind} missed 7000 MiB -> {got_v}")
    del m_vram_t

    spike_seq = iter([100.0, 7000.0, 120.0, 120.0])
    mon_sp = _PhysicalVRAMMonitor(device, interval_s=0.002, sample_fn=lambda: next(spike_seq, 120.0)).start()
    time.sleep(0.025)
    sp_peak = mon_sp.stop()
    require(sp_peak == 7000.0 and mon_sp.sample_count >= 3, f"R2-10 monitor missed transient spike: peak={sp_peak}, n={mon_sp.sample_count}")
    nan_seq = iter([float("nan"), 1.0, 1.0])
    mon_nan = _PhysicalVRAMMonitor(device, interval_s=0.002, sample_fn=lambda: next(nan_seq, 1.0)).start()
    time.sleep(0.015)
    nan_peak = mon_nan.stop()
    require(math.isnan(nan_peak), f"R2-10 monitor discarded NaN sample: {nan_peak}")

    # R2-10 R4 boundary test: idempotent stop() NEVER takes an extra uncaptured sample; final [1, 1, 7000] & [1, 1, NaN] preserved!
    for b_seq, exp_nan in [([1.0, 1.0, 7000.0, 9999.0], False), ([1.0, 1.0, float("nan"), 1.0], True)]:
        b_it = iter(b_seq)
        mon_b = _PhysicalVRAMMonitor(device, interval_s=10.0, sample_fn=lambda _it=b_it: next(_it, 1.0))
        mon_b.sample_now()
        mon_b.sample_now()
        p1 = mon_b.stop()
        n_after_1 = mon_b.sample_count
        p2 = mon_b.stop()
        require(mon_b.sample_count == n_after_1 and n_after_1 == 3, f"R2-10 stop() not idempotent: {mon_b.sample_count} vs {n_after_1}")
        if exp_nan:
            require(math.isnan(p1) and math.isnan(p2) and math.isnan(mon_b.peak_mib()), f"R2-10 boundary NaN lost: {p1}, {p2}")
        else:
            require(p1 == 7000.0 and p2 == 7000.0 and mon_b.peak_mib() == 7000.0, f"R2-10 boundary 7000 lost: {p1}, {p2}")

    # R2-10 R4 NVML initial-probe test: initial probe reading (7000 MiB or NaN) MUST NEVER be discarded!
    orig_nvml = globals()["_make_nvml_sampler"]
    for init_v, exp_nan_i in [(7000.0, False), (float("nan"), True)]:
        globals()["_make_nvml_sampler"] = lambda _dev, _iv=init_v: (lambda: 1.0, _iv)
        try:
            mon_nv = _PhysicalVRAMMonitor(torch.device("cuda"), interval_s=10.0)
            nv_p = mon_nv.stop()
        finally:
            globals()["_make_nvml_sampler"] = orig_nvml
        require(mon_nv.backend == "nvml" and mon_nv.sample_count == 2, f"R2-10 NVML probe count={mon_nv.sample_count}")
        if exp_nan_i:
            require(math.isnan(nv_p), f"R2-10 initial NVML NaN discarded -> {nv_p}")
        else:
            require(nv_p == 7000.0, f"R2-10 initial NVML 7000 discarded -> {nv_p}")

    # R2-10 R5 Shutdown-Race Test: Delayed worker outliving bounded stop() join MUST fail closed
    # (shutdown_timed_out=True and peak permanently poisoned to NaN, never silently returning clean pre-hang peak)!
    for late_val in (7000.0, float("nan")):
        entered_ev = threading.Event()
        release_ev = threading.Event()
        call_n = [0]

        def _slow_worker_sample(_ent=entered_ev, _rel=release_ev, _cn=call_n, _lv=late_val) -> float:
            _cn[0] += 1
            if _cn[0] == 1:
                return 100.0
            if _cn[0] == 2:
                _ent.set()
                _rel.wait(timeout=2.0)
                return _lv
            return 100.0

        mon_hang = _PhysicalVRAMMonitor(device, interval_s=0.002, sample_fn=_slow_worker_sample, stop_timeout_s=0.03).start()
        try:
            require(entered_ev.wait(timeout=1.0), "R2-10 delayed worker did not enter slow probe")
            hang_peak = mon_hang.stop()
            require(
                mon_hang.shutdown_timed_out
                and math.isnan(hang_peak)
                and math.isnan(mon_hang.peak_mib())
                and math.isnan(mon_hang.stop()),
                f"R2-10 FAIL-OPEN on shutdown timeout (late={late_val}): timed_out={mon_hang.shutdown_timed_out}, peak={hang_peak}",
            )
        finally:
            release_ev.set()
            if mon_hang._thread is not None:
                mon_hang._thread.join(timeout=1.0)
        # Even after the delayed worker eventually wakes and records late_val, peak MUST remain NaN-poisoned!
        require(math.isnan(mon_hang.peak_mib()), f"R2-10 poison cleared after delayed worker exit: {mon_hang.peak_mib()}")

    # B8 + R2-8 Adversarial Suite: 30 mutations on a VERIFIED ALL-4-GATES-PASS fixture!
    base_pass = _make_verified_passing_fixture(target_flops)
    res_base = evaluate_kill_gates_v2(base_pass, target_algorithmic_flops=target_flops, require_cuda_graph=True)
    require(res_base["status"] == "PASS" and all(res_base["gates"].values()), f"Base passing fixture failed: {res_base}")

    mut_count = 0

    def _assert_mut_fails(label: str, mut_fn) -> None:
        nonlocal mut_count
        fx = copy.deepcopy(base_pass)
        mut_fn(fx)
        r = evaluate_kill_gates_v2(fx, target_algorithmic_flops=target_flops, require_cuda_graph=True)
        require(r["status"] == "FAIL", f"B8/R2-8 FAIL-OPEN on '{label}': returned {r}")
        mut_count += 1

    # Original 17 B8 mutations
    _assert_mut_fails("llama_eval_vram_nan", lambda f: f["arms"]["llama"].__setitem__("peak_eval_vram_mib", float("nan")))
    _assert_mut_fails("qwen_eager_bps_nan", lambda f: f["arms"]["qwen4_mini"]["decode_4k_exact_eager"].__setitem__("median_window_bytes_per_s", float("nan")))
    _assert_mut_fails("fc_sparse_bps_nan", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("median_window_bytes_per_s", float("nan")))
    _assert_mut_fails("fc_sparse_vram_nan", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("peak_vram_mib", float("nan")))
    _assert_mut_fails("llama_graph_not_captured", lambda f: f["arms"]["llama"]["decode_4k_exact_graph"].__setitem__("cuda_graph_captured", False))
    _assert_mut_fails("qwen_eager_nonfinite", lambda f: f["arms"]["qwen4_mini"]["decode_4k_exact_eager"].__setitem__("all_finite", False))
    _assert_mut_fails("missing_teardown_field", lambda f: f["arms"]["fc_net_v2"].pop("post_teardown_allocated_bytes"))
    _assert_mut_fails("copy_acc_pos_inf", lambda f: f["arms"]["fc_net_v2"]["equal_time_eval"]["tasks_256"].__setitem__("copy_uniform", float("inf")))
    _assert_mut_fails("sparse_delta_0p1", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("certified_delta", 0.1))
    _assert_mut_fails("nonempty_dead_tensors_stale_pass", lambda f: f["arms"]["fc_net_v2"]["integrity"].__setitem__("dead_tensors", ["u"]))
    _assert_mut_fails("scaled_lm_head_e2e_err_8192", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("end_to_end_logit_max_err", 8192.0))
    _assert_mut_fails("partial_graph_validation_16_of_128", lambda f: f["arms"]["fc_net_v2"]["decode_4k_exact_graph"].__setitem__("validated_steps", 16))
    _assert_mut_fails("b10_eq_work_overshoot_0p2pct", lambda f: f["arms"]["fc_net_v2"].__setitem__("algorithmic_flops_eq_work", int(target_flops * 1.002)))
    _assert_mut_fails("b13_post_exit_vram_50mib", lambda f: f.__setitem__("post_exit_vram_mib", 50.0))
    _assert_mut_fails("b13_post_exit_vram_nan", lambda f: f.__setitem__("post_exit_vram_mib", float("nan")))
    _assert_mut_fails("b4_prune_49pct", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("token_prune_ratio", 0.49))
    _assert_mut_fails("b12_llama_graph_too_fast", lambda f: f["arms"]["llama"]["decode_4k_exact_graph"].update({"median_window_bytes_per_s": 1200.0, "window_bytes_per_s_all": [1200.0] * 5}))
    # All 13 NEW R2-8 & R2-10 mutations!
    _assert_mut_fails("r28_llama_graph_steps_16", lambda f: f["arms"]["llama"]["decode_4k_exact_graph"].update({"decode_steps": 16, "validated_steps": 16}))
    _assert_mut_fails("r28_fc_sparse_steps_1", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].update({"decode_steps": 1, "validated_steps": 1}))
    _assert_mut_fails("r28_qwen_eager_prefill_1", lambda f: f["arms"]["qwen4_mini"]["decode_4k_exact_eager"].update({"prefill_len": 1, "validated_steps": 0}))
    _assert_mut_fails("r28_sparse_queries_1", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("local_cert_queries_checked", 1))
    _assert_mut_fails("r28_sparse_cert_ratio_1p1", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("local_cert_max_ratio", 1.1))
    _assert_mut_fails("r28_sparse_pruned_0_stale_ratio", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("pruned_token_evals", 0))
    _assert_mut_fails("r28_sparse_all_finite_false", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("all_finite", False))
    _assert_mut_fails("r28_qwen_slot_141s", lambda f: f["arms"]["qwen4_mini"].__setitem__("eq_time_train_s", 141.0))
    _assert_mut_fails("r28_fc_eq_work_ex_1", lambda f: f["arms"]["fc_net_v2"].__setitem__("eq_work_examples_actual", 1))
    _assert_mut_fails("r28_missing_static_deep_eqw", lambda f: f["arms"]["fc_static_deep"].pop("algorithmic_flops_eq_work"))
    _assert_mut_fails("r28_llama_stale_median_vs_windows", lambda f: f["arms"]["llama"]["decode_4k_exact_graph"].__setitem__("window_bytes_per_s_all", [3000.0] * 5))
    _assert_mut_fails("r210_device_vram_7000", lambda f: f["arms"]["llama"].__setitem__("device_used_peak_mib", 7000.0))
    _assert_mut_fails("r28_relative_vram_0p0005_slack", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("peak_vram_mib", 720.0005))
    # All 12 NEW R3 R2-8 + R3-1 mutations!
    _assert_mut_fails("r3_r28_empty_static_deep_evals", lambda f: f["arms"]["fc_static_deep"].update({"equal_work_eval": {}, "equal_time_eval": {}}))
    _assert_mut_fails("r3_r28_missing_qwen_eqt_examples", lambda f: f["arms"]["qwen4_mini"].pop("eq_time_examples_actual"))
    _assert_mut_fails("r3_r28_llama_zero_eqt_examples_flops", lambda f: f["arms"]["llama"].update({"eq_time_examples_actual": 0, "algorithmic_flops_eq_time": 0, "executed_flops_eq_time": 0}))
    _assert_mut_fails("r3_r28_slot_140p0000005", lambda f: f["arms"]["qwen4_mini"].__setitem__("eq_time_train_s", 140.0000005))
    _assert_mut_fails(
        "r3_r28_impossible_100pct_prune_4526720",
        lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].update({
            "pruned_token_evals": 4526720, "token_prune_ratio": 1.0, "timed_pruned_tokens_per_rep": [4526720] * 5,
        }),
    )
    _assert_mut_fails("r3_r28_ablation_graph_nonfinite", lambda f: f["arms"]["fc_static_deep"]["decode_4k_exact_graph"].__setitem__("timed_all_finite", False))
    _assert_mut_fails("r3_r28_wrong_arm_integrity_nan_temp", lambda f: f["arms"]["fc_net_v2"]["integrity"].update({"arm": "llama", "trained_log_temps": [float("nan")] * 8}))
    _assert_mut_fails("r3_r28_agg_device_peak_zero_vs_decode", lambda f: f["arms"]["llama"].__setitem__("device_used_peak_mib", 0.0))
    _assert_mut_fails("r3_r28_reserved_6100_exceeds_5632_alloc_cap", lambda f: f["arms"]["llama"].update({"peak_reserved_vram_mib": 6100.0, "device_used_peak_mib": 6100.0}))
    _assert_mut_fails(
        "r3_r28_raw_windows_1799p999_stale_med_1800",
        lambda f: (
            f["arms"]["fc_net_v2"]["decode_4k_exact_graph"].update({"window_bytes_per_s_all": [1799.999] * 5, "median_window_bytes_per_s": 1800.0}),
            f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].update({"window_bytes_per_s_all": [1500.0] * 5, "median_window_bytes_per_s": 1500.0}),
        ),
    )
    _assert_mut_fails("r3_r31_timed_selection_exact_false", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("timed_selection_exact", False))
    _assert_mut_fails("r3_r31_timed_pruned_zero_vs_diag", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("timed_pruned_tokens_per_rep", [0] * 5))
    # All 11 NEW R4 R2-8 + R3-1 mutations!
    _assert_mut_fails("r4_r28_zero_steps_seen_time", lambda f: f["arms"]["llama"].update({"steps": 0, "seen_examples": 0, "train_only_s": 0.0}))
    _assert_mut_fails(
        "r4_r28_llama_eqt_1_example",
        lambda f: f["arms"]["llama"].update({
            "eq_time_examples_actual": 1,
            "algorithmic_flops_eq_time": 6 * 1 * macs_alg["llama"],
            "executed_flops_eq_time": 6 * 1 * macs_exec["llama"],
        }),
    )
    _assert_mut_fails(
        "r4_r28_identical_ckpt_divergent_evals",
        lambda f: (
            f["arms"]["fc_net_v2"].update({
                "eq_time_examples_actual": f["arms"]["fc_net_v2"]["eq_work_examples_actual"],
                "seen_examples": f["arms"]["fc_net_v2"]["eq_work_examples_actual"],
                "steps": (f["arms"]["fc_net_v2"]["eq_work_examples_actual"] // 16) + (1 if (f["arms"]["fc_net_v2"]["eq_work_examples_actual"] % 16) != 0 else 0),
                "algorithmic_flops_eq_time": f["arms"]["fc_net_v2"]["algorithmic_flops_eq_work"],
                "executed_flops_eq_time": f["arms"]["fc_net_v2"]["executed_flops_eq_work"],
            }),
            f["arms"]["fc_net_v2"]["equal_time_eval"].update({"lm_nats_256": 1.15, "lm_bpb_256": 1.15 / math.log(2.0)}),
        ),
    )
    _assert_mut_fails("r4_r28_graph_mode_static_cpu", lambda f: f["arms"]["fc_net_v2"]["decode_4k_exact_graph"].__setitem__("mode", "exact_static_cpu"))
    _assert_mut_fails("r4_r28_graph_zero_err_127of128", lambda f: f["arms"]["fc_net_v2"]["decode_4k_exact_graph"].update({"graph_vs_eager_max_logit_err": 0.0, "graph_vs_eager_argmax_match": 127.0 / 128.0}))
    _assert_mut_fails("r4_r28_graph_impossible_0p9999", lambda f: f["arms"]["fc_net_v2"]["decode_4k_exact_graph"].__setitem__("graph_vs_eager_argmax_match", 0.9999))
    _assert_mut_fails(
        "r4_r28_pos_tok_prune_zero_cluster_prune",
        lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].update({"pruned_cluster_evals": 0, "cluster_prune_ratio": 0.0}),
    )
    _assert_mut_fails("r4_r28_prune_ratio_0p72_vs_thresh_0p90", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("prune_auto_gate_threshold", 0.90))
    _assert_mut_fails("r4_r28_monitor_cpu_noop", lambda f: f["arms"]["llama"].update({"physical_vram_monitor_backend": "cpu_noop", "physical_vram_monitor_samples": 0}))
    _assert_mut_fails("r4_r28_post_teardown_reserved_7000", lambda f: f["arms"]["llama"].__setitem__("post_teardown_reserved_mib", 7000.0))
    _assert_mut_fails("r4_r31_zero_valid_masks", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].update({"timed_valid_masks_per_rep": [0] * 5, "diag_valid_masks": 0}))
    # All 7 NEW R5 R2-8a + R2-8b mutations!
    _assert_mut_fails(
        "r5_r28a_unreachable_history_seen_gt_max_ckpt",
        lambda f: f["arms"]["llama"].update({"seen_examples": f["arms"]["llama"]["eq_time_examples_actual"] + 1600, "steps": f["arms"]["llama"]["steps"] + 100}),
    )
    _assert_mut_fails(
        "r5_r28a_extra_step_beyond_both_ckpts",
        lambda f: f["arms"]["fc_net_v2"].update({"seen_examples": f["arms"]["fc_net_v2"]["eq_time_examples_actual"] + 16, "steps": f["arms"]["fc_net_v2"]["steps"] + 1}),
    )
    _assert_mut_fails(
        "r5_r28a_train_only_280_when_eqt_final",
        lambda f: f["arms"]["llama"].__setitem__("train_only_s", 280.0),
    )
    _assert_mut_fails(
        "r5_r28a_train_only_not_gt_eqt_when_eqw_final",
        lambda f: f["arms"]["llama"].update({
            "eq_time_examples_actual": f["arms"]["llama"]["eq_work_examples_actual"] - 16,
            "algorithmic_flops_eq_time": 6 * (f["arms"]["llama"]["eq_work_examples_actual"] - 16) * macs_alg["llama"],
            "executed_flops_eq_time": 6 * (f["arms"]["llama"]["eq_work_examples_actual"] - 16) * macs_exec["llama"],
            "seen_examples": f["arms"]["llama"]["eq_work_examples_actual"],
            "steps": f["arms"]["llama"]["eq_work_examples_actual"] // 16,
            "train_only_s": f["arms"]["llama"]["eq_time_train_s"],
        }),
    )
    _assert_mut_fails(
        "r5_r28b_impossible_100pct_cluster_prune",
        lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].update({"pruned_cluster_evals": 139264, "cluster_prune_ratio": 1.0}),
    )
    _assert_mut_fails(
        "r5_r28b_cluster_counts_exact_false",
        lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("timed_cluster_counts_exact", False),
    )
    _assert_mut_fails(
        "r5_r28b_exact_eager_positive_pruning",
        lambda f: f["arms"]["fc_net_v2"]["decode_4k_exact_eager"].update({"certified_delta": 1e-3, "pruned_token_evals": 100, "token_prune_ratio": 0.01}),
    )

    # R2-11 Finalizer Regression Suite (20/20 adversarial rejects + concurrent double-finalization serialization!)
    pre_exit_kg_pass = evaluate_kill_gates_v2({"arms": base_pass["arms"]}, target_algorithmic_flops=target_flops, require_cuda_graph=True)
    require(pre_exit_kg_pass["status"] == "PASS", f"Expected pre-exit PASS fixture: {pre_exit_kg_pass}")
    full_2seed = {
        "mode": "gpu_stage2_fcnet_v2_post_r5",
        "run_id": "run-test-370",
        "param_counts": param_counts,
        "target_algorithmic_flops": target_flops,
        "slot_seconds": 140.0,
        "expected_seeds": ["370", "371"],
        "post_exit_vram_mib": None,
        "overall_status": "PENDING_POST_EXIT_VRAM_PASS",
        "finalized": False,
        "seeds": {
            "370": {"arms": copy.deepcopy(base_pass["arms"]), "kill_gates": copy.deepcopy(pre_exit_kg_pass)},
            "371": {"arms": copy.deepcopy(base_pass["arms"]), "kill_gates": copy.deepcopy(pre_exit_kg_pass)},
        },
    }
    d_ok, rc_ok = finalize_post_exit_vram_dict(full_2seed, 2.0, expected_run_id="run-test-370", run_rc=0, expected_seeds=IMMUTABLE_STAGE2_SEEDS)
    require(
        rc_ok == 0 and d_ok["overall_status"] == "PASS" and d_ok["finalized"] is True
        and d_ok["seeds"]["370"]["prior_kill_gates"] == pre_exit_kg_pass
        and d_ok["seeds"]["371"]["prior_kill_gates"] == pre_exit_kg_pass,
        (rc_ok, d_ok["overall_status"]),
    )
    d_124, rc_124 = finalize_post_exit_vram_dict(full_2seed, 2.0, expected_run_id="run-test-370", run_rc=124, expected_seeds=IMMUTABLE_STAGE2_SEEDS)
    require(rc_124 == 1 and d_124["overall_status"] == "FAIL_INCOMPLETE_OR_CRASHED", (rc_124, d_124["overall_status"]))

    def _with_seed370_kg(kg_val: Any) -> dict[str, Any]:
        c = copy.deepcopy(full_2seed)
        c["seeds"]["370"]["kill_gates"] = kg_val
        return c

    kg_fake_fail = copy.deepcopy(pre_exit_kg_pass)
    kg_fake_fail["status"] = "FAIL"
    kg_fake_fail["gates"]["KG_V2_1_core_and_ood_quality"] = False
    kg_inconsistent_pass = copy.deepcopy(pre_exit_kg_pass)
    kg_inconsistent_pass["gates"]["KG_V2_1_core_and_ood_quality"] = False

    r211_cases = [
        ("empty_json", {}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("empty_seeds", {**full_2seed, "seeds": {}}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("only_seed_370", {**full_2seed, "seeds": {"370": full_2seed["seeds"]["370"]}}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("empty_expected_seeds_override", {**full_2seed, "seeds": {}}, 2.0, "run-test-370", 0, ()),
        ("single_seed_expected_override", {**full_2seed, "seeds": {"370": full_2seed["seeds"]["370"]}}, 2.0, "run-test-370", 0, ("370",)),
        ("missing_run_id_none", full_2seed, 2.0, None, 0, IMMUTABLE_STAGE2_SEEDS),
        ("stale_run_id", full_2seed, 2.0, "different-run-id", 0, IMMUTABLE_STAGE2_SEEDS),
        ("fail_sci_gates_promoted_rc0", {**full_2seed, "overall_status": "FAIL_SCIENTIFIC_GATES"}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("refinalize_rc124_failed_with_rc0", d_124, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("crashed_run_rc_1", full_2seed, 2.0, "run-test-370", 1, IMMUTABLE_STAGE2_SEEDS),
        ("vram_leak_50", full_2seed, 50.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("tampered_slot_99999", {**full_2seed, "slot_seconds": 99999.0}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("preexisting_guarded_run_rc_124", {**full_2seed, "guarded_run_rc": 124}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("integer_finalized_1", {**full_2seed, "finalized": 1}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("missing_finalized_flag", {k: v for k, v in full_2seed.items() if k != "finalized"}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("contradictory_recorded_expected_seeds", {**full_2seed, "expected_seeds": ["370"]}, 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("missing_explicit_run_rc_none", full_2seed, 2.0, "run-test-370", None, IMMUTABLE_STAGE2_SEEDS),
        ("r5_seed370_recorded_fail_in_pending_pass", _with_seed370_kg(kg_fake_fail), 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("r5_seed370_missing_kill_gates_in_pending_pass", _with_seed370_kg(None), 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
        ("r5_seed370_inconsistent_pass_vs_false_gate", _with_seed370_kg(kg_inconsistent_pass), 2.0, "run-test-370", 0, IMMUTABLE_STAGE2_SEEDS),
    ]
    for label, payload, vram_v, rid, rrc, exp_s in r211_cases:
        d_f, rc_f = finalize_post_exit_vram_dict(payload, vram_v, expected_run_id=rid, run_rc=rrc, expected_seeds=exp_s)
        require(rc_f != 0 and d_f["overall_status"] != "PASS", f"R2-11 FAIL-OPEN on '{label}': rc={rc_f}, status={d_f['overall_status']}")
        if label.startswith("r5_seed370_"):
            require(
                rc_f == 1 and d_f["overall_status"] == "FAIL_CONTRADICTORY_SEED_VERDICT"
                and d_f["seeds"]["370"]["prior_kill_gates"] == payload["seeds"]["370"]["kill_gates"],
                f"R2-11 R5 mismatch on '{label}': rc={rc_f}, status={d_f['overall_status']}",
            )

    # R2-11 R4 Concurrency Regression Test: Two threads racing on _finalize_serialized_txn (rc=124 vs stale rc=0)
    # MUST serialize strictly so rc=0 NEVER overwrites FAIL_INCOMPLETE_OR_CRASHED with PASS!
    shared_store: dict[str, Any] = {"doc": copy.deepcopy(full_2seed)}
    t1_entered = threading.Event()
    rcs_conc: list[int] = [-1, -1]

    def _t1_fail() -> None:
        def _r1():
            t1_entered.set()
            time.sleep(0.03)
            return copy.deepcopy(shared_store["doc"])
        def _w1(obj):
            shared_store["doc"] = copy.deepcopy(obj)
        rcs_conc[0] = _finalize_serialized_txn(_r1, _w1, 2.0, expected_run_id="run-test-370", run_rc=124, expected_seeds=IMMUTABLE_STAGE2_SEEDS)

    def _t2_stale_pass() -> None:
        t1_entered.wait(timeout=2.0)
        rcs_conc[1] = _finalize_serialized_txn(
            lambda: copy.deepcopy(shared_store["doc"]),
            lambda obj: shared_store.__setitem__("doc", copy.deepcopy(obj)),
            2.0, expected_run_id="run-test-370", run_rc=0, expected_seeds=IMMUTABLE_STAGE2_SEEDS,
        )

    th1 = threading.Thread(target=_t1_fail)
    th2 = threading.Thread(target=_t2_stale_pass)
    th1.start(); th2.start()
    th1.join(timeout=5.0); th2.join(timeout=5.0)
    require(
        rcs_conc == [1, 1] and shared_store["doc"]["overall_status"] == "FAIL_INCOMPLETE_OR_CRASHED",
        f"R2-11 concurrent race FAIL-OPEN: rcs={rcs_conc}, final={shared_store['doc']['overall_status']}",
    )

    report["gate4_dry_run_r28_r210_r211"] = {
        "losses": {a: dry_arms[a]["losses"] for a in CORE_ARMS},
        "r28_r31_mutations_rejected": mut_count,
        "r210_nan_boundary_shutdown_and_monitor_verified": True,
        "r211_finalizer_cases_rejected": len(r211_cases),
        "r211_concurrent_serialization_verified": True,
        "pass": True,
    }
    print(
        f"[Gate 4 PASS] 5-arm dry-run OK | R2-8+R3-1 {mut_count}/{mut_count} PASS->FAIL mutations rejected "
        f"| R2-10 NaN+boundary+shutdown-race+50Hz monitor OK | R2-11 {len(r211_cases)}/{len(r211_cases)}+concurrent rejects OK | fc_net_v2={dry_arms['fc_net_v2']['losses'][0]:.3f}->{dry_arms['fc_net_v2']['losses'][1]:.3f}"
    )

    if out_json is not None:
        atomic_write_json(out_json, report)
    print("STAGE-2 POST-R5 R4 CPU SELFTEST PASS (ALL B1-B13 + R2-1..R2-11 + R3-1 REGRESSIONS DEFEATED!)")
    return report


# ---------------------------------------------------------------------------
# Scoped Single-Arm GPU Runner (R2-1..R2-11 Hardened!)
# ---------------------------------------------------------------------------


def _run_single_gpu_arm(
    arm: str,
    seed: int,
    raw_train: bytes,
    raw_val: bytes,
    device: torch.device,
    batch_size: int,
    seq_len: int,
    same_data_examples: int,
    target_flops: int,
    slot_seconds: float,
) -> dict[str, Any]:
    torch.manual_seed(seed)
    torch.cuda.manual_seed_all(seed)
    rng = random.Random(seed)
    model = build_arm_v2(arm).float().to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=1e-3, betas=(0.9, 0.95), weight_decay=0.1)

    alg_macs_ex = charged_train_macs_per_seq_v2(arm, seq_len, executed=False)
    exec_macs_ex = charged_train_macs_per_seq_v2(arm, seq_len, executed=True)
    target_eq_work_ex = compute_exact_eq_work_examples(arm, seq_len, target_flops)

    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(device)
    train_only_s = 0.0
    seen_examples = 0
    step = 0
    same_data_state: dict[str, torch.Tensor] | None = None
    eq_work_state: dict[str, torch.Tensor] | None = None
    eq_time_state: dict[str, torch.Tensor] | None = None
    eq_time_train_s = 0.0
    eq_work_examples_actual: int | None = None
    eq_time_examples_actual: int | None = None
    cum_alg_flops = 0
    cum_exec_flops = 0
    eq_work_alg_flops: int | None = None
    eq_work_exec_flops: int | None = None
    eq_time_alg_flops: int | None = None
    eq_time_exec_flops: int | None = None
    all_grads_finite = True
    dev_train_used_peak = 0.0
    vram_mon = _PhysicalVRAMMonitor(device, interval_s=0.02).start()
    try:
        # R2-9 Fix: Continue cleanly until ALL THREE checkpoints (same_data, eq_work, eq_time) exist!
        while True:
            if eq_work_state is None and (seen_examples + batch_size >= target_eq_work_ex):
                cur_bs = max(1, target_eq_work_ex - seen_examples)
            else:
                cur_bs = batch_size

            full_snap = capture_full_training_snapshot(model, opt, rng, device)
            pre_step_s, pre_step_ex = train_only_s, seen_examples
            pre_step_alg, pre_step_exec = cum_alg_flops, cum_exec_flops

            torch.cuda.synchronize()
            t0 = time.monotonic()
            x_b, y_b = make_mixed_batch(raw_train, rng, batch_size=cur_bs, length=seq_len, device=device)
            lr_scale = min(1.0, (step + 1) / 16.0)
            for pg in opt.param_groups:
                pg["lr"] = 1e-3 * lr_scale
            opt.zero_grad(set_to_none=True)
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                logits, aux = model(x_b, targets=y_b)
                loss = F.cross_entropy(logits.reshape(-1, 256).float(), y_b.reshape(-1), ignore_index=IGNORE_INDEX) + aux
            require(bool(torch.isfinite(loss).item()), f"NaN/Inf loss in {arm} seed={seed} step={step}")
            loss.backward()
            gnorm = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            if not bool(torch.isfinite(gnorm).item()):
                all_grads_finite = False
                restore_full_training_snapshot(model, opt, rng, device, full_snap)
                if eq_time_state is None:
                    eq_time_state = {k: v.clone() for k, v in full_snap["model"].items()}
                    eq_time_train_s = pre_step_s
                    eq_time_examples_actual = pre_step_ex
                    eq_time_alg_flops = pre_step_alg
                    eq_time_exec_flops = pre_step_exec
                del x_b, y_b, logits, aux, loss, full_snap
                break
            opt.step()
            torch.cuda.synchronize()
            step_dt = time.monotonic() - t0

            if step == 0 or (step % 8 == 0):
                _, _, du_now = _measure_device_vram_mib(device)
                dev_train_used_peak = _safe_vram_max(dev_train_used_peak, du_now, vram_mon.peak_mib())
                require(_finite_in_range(dev_train_used_peak, 0.0, VRAM_CAP_MIB), f"R2-10 live physical VRAM exceeded during train {arm}: {dev_train_used_peak:.1f} MiB")

            batch_alg = 6 * cur_bs * alg_macs_ex
            batch_exec = 6 * cur_bs * exec_macs_ex
            del x_b, y_b, logits, aux, loss

            if eq_time_state is None and (train_only_s + step_dt > slot_seconds):
                restore_full_training_snapshot(model, opt, rng, device, full_snap)
                eq_time_state = {k: v.clone() for k, v in full_snap["model"].items()}
                eq_time_train_s = pre_step_s
                eq_time_examples_actual = pre_step_ex
                eq_time_alg_flops = pre_step_alg
                eq_time_exec_flops = pre_step_exec
                del full_snap
                if eq_work_state is not None and same_data_state is not None:
                    break
                continue

            del full_snap
            train_only_s += step_dt
            step += 1
            seen_examples += cur_bs
            cum_alg_flops += batch_alg
            cum_exec_flops += batch_exec

            if same_data_state is None and seen_examples >= same_data_examples:
                same_data_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
            if eq_work_state is None and seen_examples >= target_eq_work_ex:
                eq_work_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
                eq_work_examples_actual = seen_examples
                eq_work_alg_flops = cum_alg_flops
                eq_work_exec_flops = cum_exec_flops
                if eq_time_state is not None and same_data_state is not None:
                    break

        require(eq_time_state is not None and eq_time_train_s <= slot_seconds, f"B6/B11/R2-8 violation: {eq_time_train_s:.6f} > {slot_seconds}")
        if all_grads_finite:
            require(eq_work_state is not None and same_data_state is not None, f"R2-9 incomplete checkpoints on {arm}")
        peak_train_alloc, peak_train_res, dev_train_end = _measure_device_vram_mib(device)
        dev_train_used = _safe_vram_max(dev_train_used_peak, dev_train_end, vram_mon.peak_mib())
        _enforce_phase_vram("train", arm, peak_train_alloc, peak_train_res, dev_train_used)
        del opt

        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)

        def _eval_snap(st_dict: dict[str, torch.Tensor] | None) -> dict[str, Any] | None:
            if st_dict is None:
                return None
            model.load_state_dict({k: v.to(device) for k, v in st_dict.items()})
            return evaluate_model(model, raw_val, seed, device, lengths=(256, 1024), n_lm_windows=64, n_task_examples=64, eval_batch_size=8)

        same_data_eval = _eval_snap(same_data_state)
        eq_work_eval = _eval_snap(eq_work_state)
        eq_time_eval = _eval_snap(eq_time_state)

        if eq_time_state is not None:
            model.load_state_dict({k: v.to(device) for k, v in eq_time_state.items()})
        integrity = verify_trained_arm_integrity(arm, model, raw_val, device)

        peak_eval_alloc, peak_eval_res, dev_eval_used_now = _measure_device_vram_mib(device)
        dev_eval_used = _safe_vram_max(dev_eval_used_now, vram_mon.peak_mib())
        _enforce_phase_vram("eval", arm, peak_eval_alloc, peak_eval_res, dev_eval_used)

        model_bf16 = copy.deepcopy(model).to(device=device, dtype=torch.bfloat16)
        dec_eager = benchmark_decode_eager_or_sparse(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=0.0)
        dec_graph = benchmark_decode_static_graph(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, vram_mon=vram_mon)
        dec_sparse = (
            benchmark_decode_eager_or_sparse(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=1e-3)
            if arm == "fc_net_v2"
            else None
        )
    finally:
        vram_mon.stop()
    # R2-10 Fix: Stop monitor EXACTLY ONCE in finally:, fail closed if worker thread hung, & aggregate final peak!
    require(not vram_mon.shutdown_timed_out, f"R2-10 physical VRAM monitor worker thread failed to terminate cleanly on {arm}")
    mon_final_peak = vram_mon.peak_mib()

    peak_decode_alloc = _safe_vram_max(
        float(dec_eager["peak_vram_mib"]),
        float(dec_graph["peak_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["peak_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    peak_reserved_all = _safe_vram_max(
        peak_train_res,
        peak_eval_res,
        float(dec_eager["peak_reserved_vram_mib"]),
        float(dec_graph["peak_reserved_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["peak_reserved_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    # R2-10 Fix: NaN-safe merge across ALL synchronous phase samples AND 50 Hz continuous physical VRAM monitor!
    device_used_peak = _safe_vram_max(
        dev_train_used,
        dev_eval_used,
        mon_final_peak,
        float(dec_eager["device_used_vram_mib"]),
        float(dec_graph["device_used_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["device_used_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    _enforce_phase_vram("decode", arm, peak_decode_alloc, peak_reserved_all, device_used_peak)

    del model, model_bf16, same_data_state, eq_work_state, eq_time_state
    return {
        "steps": step,
        "seen_examples": seen_examples,
        "train_only_s": train_only_s,
        "eq_time_train_s": eq_time_train_s,
        "eq_work_examples_actual": eq_work_examples_actual,
        "eq_time_examples_actual": eq_time_examples_actual,
        "peak_train_vram_mib": peak_train_alloc,
        "peak_eval_vram_mib": peak_eval_alloc,
        "peak_decode_vram_mib": peak_decode_alloc,
        "peak_reserved_vram_mib": peak_reserved_all,
        "device_used_peak_mib": device_used_peak,
        "physical_vram_monitor_backend": vram_mon.backend,
        "physical_vram_monitor_samples": vram_mon.sample_count,
        "algorithmic_flops_eq_work": eq_work_alg_flops,
        "executed_flops_eq_work": eq_work_exec_flops,
        "algorithmic_flops_eq_time": eq_time_alg_flops,
        "executed_flops_eq_time": eq_time_exec_flops,
        "same_data_eval": same_data_eval,
        "equal_work_eval": eq_work_eval,
        "equal_time_eval": eq_time_eval,
        "decode_4k_exact_eager": dec_eager,
        "decode_4k_exact_graph": dec_graph,
        "decode_4k_sparse_clustered": dec_sparse,
        "integrity": integrity,
        "train_integrity_ok": all_grads_finite,
    }


def run_gpu_stage2(args: argparse.Namespace) -> int:
    require(torch.cuda.is_available(), "CUDA required for --run-gpu")
    out_path = pathlib.Path(args.out_json)
    check_writable_output_path(out_path)

    device = torch.device(f"cuda:{torch.cuda.current_device()}")
    # R2-10 Fix: Reserve 512 MiB headroom below 6144 MiB for CUDA context/cuBLAS/cuDNN workspaces!
    total_bytes = int(torch.cuda.get_device_properties(device).total_memory)
    alloc_budget_bytes = max(1.0, (VRAM_CAP_MIB - VRAM_ALLOC_HEADROOM_MIB) * (1024 ** 2))
    frac = min(1.0, alloc_budget_bytes / float(max(1, total_bytes)))
    torch.cuda.set_per_process_memory_fraction(frac, device=device)
    torch.backends.cuda.matmul.allow_tf32 = True

    raw_train = load_wikitext_bytes("train", verify_hash=True)
    raw_val = load_wikitext_bytes("validation", verify_hash=True)

    arms = args.arms.split(",")
    seeds = [int(s) for s in args.seeds.split(",")]
    batch_size, seq_len = args.batch_size, args.seq_len
    target_flops = 6 * args.eq_work_llama_examples * charged_train_macs_per_seq_v2("llama", seq_len, executed=False)

    p_counts = {a: count_params(build_arm_v2(a)) for a in arms}
    ref_p = count_params(build_arm_v2("llama"))
    for a, c in p_counts.items():
        require(abs(c - ref_p) / float(ref_p) <= PARAM_PARITY_MAX_REL, f"N6 arm {a} failed <=0.05% param parity: {c} vs {ref_p}")

    proto = dict(DEFAULT_PROTOCOL)
    proto["slot_seconds"] = float(args.slot_seconds)
    proto["seq_len"] = int(seq_len)
    proto["batch_size"] = int(batch_size)

    out: dict[str, Any] = {
        "mode": "gpu_stage2_fcnet_v2_post_r5",
        "run_id": args.run_id or f"run-{os.getpid()}",
        "device": torch.cuda.get_device_name(device),
        "allocator_fraction_ceiling": frac,
        "allocator_headroom_mib": VRAM_ALLOC_HEADROOM_MIB,
        "allocator_ceiling_mib": VRAM_ALLOC_CEILING_MIB,
        "param_counts": p_counts,
        "target_algorithmic_flops": target_flops,
        "eq_work_flop_tol": EQ_WORK_FLOP_TOL,
        "slot_seconds": float(args.slot_seconds),
        "expected_seeds": [str(s) for s in seeds],
        "post_exit_vram_mib": None,
        "finalized": False,
        "overall_status": "PENDING_POST_EXIT_VRAM",
        "seeds": {},
    }
    atomic_write_json(out_path, out)

    for seed in seeds:
        seed_res: dict[str, Any] = {}
        out["seeds"][str(seed)] = {"arms": seed_res, "kill_gates": None}
        arm_order = list(arms) if seed % 2 == 0 else list(reversed(arms))
        for arm in arm_order:
            res = _run_single_gpu_arm(
                arm=arm, seed=seed, raw_train=raw_train, raw_val=raw_val, device=device,
                batch_size=batch_size, seq_len=seq_len, same_data_examples=args.same_data_examples,
                target_flops=target_flops, slot_seconds=args.slot_seconds,
            )
            gc.collect()
            torch.cuda.synchronize()
            torch.cuda.empty_cache()
            post_alloc = int(torch.cuda.memory_allocated(device))
            post_res_mib = torch.cuda.memory_reserved(device) / (1024 ** 2)
            require(post_alloc == 0, f"B10 VRAM leak after {arm}: {post_alloc} bytes still allocated")
            res["post_teardown_allocated_bytes"] = post_alloc
            res["post_teardown_reserved_mib"] = post_res_mib
            seed_res[arm] = res
            atomic_write_json(out_path, out)

        out["seeds"][str(seed)]["kill_gates"] = evaluate_kill_gates_v2(
            {"arms": seed_res}, target_algorithmic_flops=target_flops, require_cuda_graph=True, protocol=proto
        )
        atomic_write_json(out_path, out)

    all_seeds_pass = all(out["seeds"][str(s)]["kill_gates"]["status"] == "PASS" for s in seeds)
    out["overall_status"] = "PENDING_POST_EXIT_VRAM_PASS" if all_seeds_pass else "FAIL_SCIENTIFIC_GATES"
    atomic_write_json(out_path, out)
    print(f"Stage-2 GPU run complete ({out['overall_status']}) -> {out_path}")
    return 0 if all_seeds_pass else 2


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Stage-2 RTX 3080 Falsification Harness for FC-Net v2 (Post-R2)")
    p.add_argument("--cpu-selftest", action="store_true", help="Run all R4 CPU verification gates (ZERO GPU)")
    p.add_argument("--run-gpu", action="store_true", help="Execute Stage-2 RTX 3080 falsification protocol")
    p.add_argument("--finalize-post-exit-vram", type=float, default=None, help="Finalize JSON with physical post-exit VRAM MiB")
    p.add_argument("--run-id", default=None, help="Unique run identifier binding runner & post-exit finalizer (R2-11)")
    p.add_argument("--run-rc", type=int, default=None, help="Explicit guarded runner exit code required for finalizer (R2-11)")
    p.add_argument("--expected-seeds", default="370,371", help="Required seed list for finalizer completeness check")
    p.add_argument("--arms", default=",".join(CORE_ARMS))
    p.add_argument("--seeds", default="370,371")
    p.add_argument("--batch-size", type=int, default=16)
    p.add_argument("--seq-len", type=int, default=256)
    p.add_argument("--same-data-examples", type=int, default=2048)
    p.add_argument("--eq-work-llama-examples", type=int, default=6176)
    p.add_argument("--slot-seconds", type=float, default=140.0)
    p.add_argument("--out-json", default=None, help="Output JSON path (default None for --cpu-selftest so read-only FS works)")
    return p.parse_args()


if __name__ == "__main__":
    args = parse_args()
    if args.cpu_selftest:
        run_cpu_selftest(out_json=pathlib.Path(args.out_json) if args.out_json else None)
    elif args.finalize_post_exit_vram is not None:
        out_p = pathlib.Path(args.out_json) if args.out_json else (SCRIPT_DIR / "stage2_gpu_results.json")
        exp_seeds = tuple(s.strip() for s in args.expected_seeds.split(",") if s.strip())
        raise SystemExit(
            finalize_post_exit_vram(
                out_p,
                post_exit_vram_mib=args.finalize_post_exit_vram,
                expected_run_id=args.run_id,
                run_rc=args.run_rc,
                expected_seeds=exp_seeds,
            )
        )
    elif args.run_gpu:
        if args.out_json is None:
            args.out_json = str(SCRIPT_DIR / "stage2_gpu_results.json")
        raise SystemExit(run_gpu_stage2(args))
    else:
        raise SystemExit("Specify --cpu-selftest, --run-gpu, or --finalize-post-exit-vram")
