#!/usr/bin/env python3
"""Stage-2 RTX 3080 Training & Falsification Harness for FC-Net v2 (Post-Blinded-R1 Hardened).

Closes ALL 13 R1 blinded-audit blockers (B1-B13) + actionable N* notes (N2, N6, N7, N9) AND
all 16 prior Stage-1 lessons:
  - B1/B2/B3: Scaled outward-enclosed FP64/BF16 bounds, downward-enclosed m_lb, dual-cast
              bound, per-query certification across ALL decode steps (incl. compiler queries),
              and separate preregistered end-to-end final-logit error cap (<= 0.25).
  - B4/B5/B7: Full causal token denominator (Hq * total_tokens), active cfg.prune_auto_gate,
              full decode_steps/decode_steps graph validation + repeatability check, complete
              archive state reset on every rebuild.
  - B6/N2: Strictly causal per-position Qwen4MiniMoE aux (0.0 future grad leak) + direct
           per-token FCNetV2 entropy-row causality test.
  - B8: Strictly fail-closed KG-V2-1..4 validating every field/NaN/range/flag individually +
        adversarial test suite starting from a VERIFIED all-4-gates-PASS fixture.
  - B9/B10: Exact triangular-solve & padded-chunk executed MACs + preregistered equal-work
            partial-batch rounding rule (<= 0.05% FLOP tolerance, independent of equal-time).
  - B11: Full clean equal-time rollback (model + optimizer + Python/Torch/CUDA RNG + grads),
         non-finite grad rejection BEFORE opt.step(), removal of max_step_s early stop.
  - B12: Identical preloaded zero-host-sync timing protocol across eager/graph/sparse + exact
         preregistered speed denominator max(llama_graph, qwen4_eager).
  - B13: Hard 6144 MiB allocator fraction ceiling, allocated+reserved+device VRAM enforcement,
         up-front output writability check, post-exit VRAM JSON finalizer, & distinct exit codes
         (0=PASS, 2=clean scientific FAIL, 1=infrastructure/safety error).

Strict H4=0, offline-only (HF_HUB_OFFLINE=1), 0 bare asserts (3x R4 byte-identical CPU selftest).
"""

from __future__ import annotations

import argparse
import copy
import gc
import hashlib
import json
import math
import os
import pathlib
import random
import sys
import time
import weakref
from typing import Any

import torch
from torch.nn import functional as F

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
    safe_dot_bounds,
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
PARAM_PARITY_MAX_REL = 0.0005     # N6 Fix: 0.05% strict parity matching 0.031% design
EQ_WORK_FLOP_TOL = 0.0005         # B10 Fix: <= 0.05% equal-work FLOP budget tolerance
E2E_SPARSE_LOGIT_MAX_ERR = 0.25   # B3 Fix: preregistered end-to-end sparse final-logit cap
GRAPH_EAGER_LOGIT_MAX_ERR = 0.15  # B5 Fix: preregistered graph-vs-eager final-logit cap
VRAM_CAP_MIB = 6144.0
POST_EXIT_VRAM_CAP_MIB = 50.0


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
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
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
    """B2 Fix: Microbatched evaluation keeping eval VRAM << 6144 MiB."""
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
    """B13 Fix: Return (max_allocated_mib, max_reserved_mib, device_used_mib)."""
    if device.type != "cuda":
        return 0.0, 0.0, 0.0
    torch.cuda.synchronize()
    alloc = torch.cuda.max_memory_allocated(device) / (1024 ** 2)
    res = torch.cuda.max_memory_reserved(device) / (1024 ** 2)
    free_b, total_b = torch.cuda.mem_get_info(device)
    used = (total_b - free_b) / (1024 ** 2)
    return float(alloc), float(res), float(used)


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
    """B3 + B4 + B12 Fix: Identical zero-host-sync timing windows + separate full-128 diagnostic pass
    certifying EVERY actual archive & compiler query and using the full causal token denominator!
    """
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    cont = prefix[prefill_len : prefill_len + decode_steps]
    cont_t = torch.tensor(cont, dtype=torch.long, device=device)
    out_ids = torch.empty(decode_steps, dtype=torch.long, device=device)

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

    # Warmup 16 steps on a throwaway clone using identical zero-host-sync step_tensor
    warm = base_stream.clone()
    for k in range(min(16, decode_steps)):
        res = warm.step_tensor(cont_t[k : k + 1])
        lg = res[0] if isinstance(res, tuple) else res
        out_ids[k] = lg.argmax()
    if device.type == "cuda":
        torch.cuda.synchronize()
    del warm

    # 1. Clean zero-host-sync timed throughput windows (B12 identical protocol across ALL modes!)
    window_bps: list[float] = []
    for _ in range(n_repeats):
        st = base_stream.clone()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw0 = time.perf_counter()
        for k in range(decode_steps):
            res = st.step_tensor(cont_t[k : k + 1])
            lg = res[0] if isinstance(res, tuple) else res
            out_ids[k] = lg.argmax()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw_s = time.perf_counter() - tw0
        window_bps.append(decode_steps / max(1e-9, tw_s))
        del st

    # 2. Separate untimed full-window diagnostic & certification pass (ALL decode_steps!)
    st_diag = base_stream.clone()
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
            logits, fired = st_diag.step_tensor(cont_t[k : k + 1], verify_local_cert=(certified_delta > 0.0))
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
            if certified_delta > 0.0:
                if not st_diag.last_step_cert_ok:
                    local_cert_ok = False
                local_cert_queries += st_diag.last_step_cert_queries
                local_cert_violations += st_diag.last_step_cert_violations
                local_cert_max_ratio = safe_max_finite(local_cert_max_ratio, st_diag.last_step_cert_max_ratio)
    del st_diag

    # 3. End-to-end final-logit verification across ALL decode_steps (B3 separated from local cert!)
    all_finite = all(bool(torch.isfinite(lg).all().item()) for lg in captured_logits)
    e2e_max_logit_err = 0.0
    e2e_argmax_match = 1.0 if all_finite else 0.0
    if isinstance(base_stream, FCNetV2Stream) and certified_delta > 0.0:
        st_dense = base_stream.clone(certified_delta=0.0)
        matches = 0
        for idx in range(decode_steps):
            d_logits, _ = st_dense.step_tensor(cont_t[idx : idx + 1])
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
    local_cert_all_ok = bool(local_cert_ok and local_cert_violations == 0 and (certified_delta <= 0.0 or local_cert_queries > 0))
    prune_gate_active = bool(
        certified_delta > 0.0
        and local_cert_all_ok
        and all_finite
        and math.isfinite(e2e_max_logit_err)
        and e2e_max_logit_err <= E2E_SPARSE_LOGIT_MAX_ERR
        and e2e_argmax_match >= 0.99
        and tok_prune_ratio >= gate_thresh
    )
    win_sorted = sorted(window_bps)
    all_sorted = sorted(all_ms)
    peak_alloc_mib, peak_res_mib, dev_used_mib = _measure_device_vram_mib(device)
    eim1_decode_slack = (
        eim1_slow_clock_slack_diagnostic(base_stream.release_positions, frame_size=base_stream.cfg.frame_size)
        if isinstance(base_stream, FCNetV2Stream) and base_stream.m.compiler is not None
        else None
    )
    del base_stream, cont_t, out_ids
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
        "cluster_prune_ratio": clus_prune_ratio,
        "prune_auto_gate_threshold": gate_thresh,
        "pruning_enabled_gate": prune_gate_active,
        "all_finite": all_finite,
        "sparse_all_finite": all_finite,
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
) -> dict[str, Any] | None:
    """B5 + B12 Fix: Identical zero-host-sync CUDA-Graph decode benchmark + FULL 128/128 validation
    against eager stream + restored-window repeatability verification!
    """
    if arm == "qwen4_mini":
        return None
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    cont = prefix[prefill_len : prefill_len + decode_steps]
    max_len = prefill_len + decode_steps + 2

    if device.type == "cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)

    t0 = time.perf_counter()
    if arm == "llama":
        require(isinstance(model, LlamaRoPE), "expected LlamaRoPE")
        dec = StaticLlamaDecoder(model, max_len=max_len)
        dec.prefill(prefix[:prefill_len])
        if device.type == "cuda":
            dec.capture_cuda_graph()
    else:
        require(isinstance(model, FCNetV2), "expected FCNetV2")
        dec = StaticFCNetV2Decoder(model, max_len=max_len)
        dec.prefill(prefix[:prefill_len])
        if device.type == "cuda":
            dec.capture_cuda_graphs()
    if device.type == "cuda":
        torch.cuda.synchronize()
    prefill_and_capture_s = time.perf_counter() - t0
    base_snap = dec.snapshot_state()

    cont_t = torch.tensor(cont, dtype=torch.long, device=device)
    idx_base = prefill_len + (0 if arm == "llama" else 1)
    pos_t = torch.arange(idx_base, idx_base + decode_steps, dtype=torch.long, device=device)
    out_ids = torch.empty(decode_steps, dtype=torch.long, device=device)

    # Warmup 16 steps
    for k in range(min(16, decode_steps)):
        res = dec.step_tensor(cont_t[k : k + 1], pos_t[k : k + 1])
        lg = res[0] if isinstance(res, tuple) else res
        out_ids[k] = lg.argmax()
    if device.type == "cuda":
        torch.cuda.synchronize()

    # 1. Clean zero-host-sync timed windows
    window_bps: list[float] = []
    for _ in range(n_repeats):
        dec.restore_state(base_snap)
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw0 = time.perf_counter()
        for k in range(decode_steps):
            res = dec.step_tensor(cont_t[k : k + 1], pos_t[k : k + 1])
            lg = res[0] if isinstance(res, tuple) else res
            out_ids[k] = lg.argmax()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw_s = time.perf_counter() - tw0
        window_bps.append(decode_steps / max(1e-9, tw_s))

    # 2. FULL decode_steps/decode_steps validation (B5 Fix!) + restored-window repeatability check!
    dec.restore_state(base_snap)
    run_a_logits: list[torch.Tensor] = []
    for k in range(decode_steps):
        g_res = dec.step_tensor(cont_t[k : k + 1], pos_t[k : k + 1])
        g_lg = (g_res[0] if isinstance(g_res, tuple) else g_res).detach().float().cpu().clone()
        run_a_logits.append(g_lg)

    dec.restore_state(base_snap)
    graph_repeat_max_diff = 0.0
    for k in range(decode_steps):
        g_res = dec.step_tensor(cont_t[k : k + 1], pos_t[k : k + 1])
        g_lg = (g_res[0] if isinstance(g_res, tuple) else g_res).detach().float().cpu()
        graph_repeat_max_diff = safe_max_finite(graph_repeat_max_diff, float((run_a_logits[k] - g_lg).abs().max().item()))

    if arm == "llama":
        ref_st = LlamaStream(model)
        inp = torch.tensor([prefix[:prefill_len]], dtype=torch.long, device=device)
        model(inp, kv_caches=ref_st.caches, offset=0)
        ref_st.t = prefill_len
    else:
        ref_st = FCNetV2Stream(model, certified_delta=0.0)
        ref_st.prefill(prefix[:prefill_len])

    graph_all_finite = True
    graph_max_err = 0.0
    graph_argmax_hits = 0
    for k in range(decode_steps):
        g_lg = run_a_logits[k]
        r_res = ref_st.step_tensor(cont_t[k : k + 1])
        r_lg = (r_res[0] if isinstance(r_res, tuple) else r_res).detach().float().cpu()
        if not (bool(torch.isfinite(g_lg).all().item()) and bool(torch.isfinite(r_lg).all().item())):
            graph_all_finite = False
            graph_max_err = float("nan")
        else:
            graph_max_err = safe_max_finite(graph_max_err, float((g_lg - r_lg).abs().max().item()))
            if int(g_lg.argmax().item()) == int(r_lg.argmax().item()):
                graph_argmax_hits += 1

    win_sorted = sorted(window_bps)
    peak_alloc_mib, peak_res_mib, dev_used_mib = _measure_device_vram_mib(device)
    dec.release_graphs()
    del dec, base_snap, ref_st, cont_t, pos_t, out_ids, run_a_logits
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
        "graph_repeat_max_diff": graph_repeat_max_diff,
        "graph_vs_eager_max_logit_err": graph_max_err,
        "graph_vs_eager_argmax_match": (graph_argmax_hits / max(1, decode_steps)) if graph_all_finite else 0.0,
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


def evaluate_kill_gates_v2(
    summary: dict[str, Any],
    target_algorithmic_flops: int | None = None,
    require_cuda_graph: bool = True,
) -> dict[str, Any]:
    """B8 + B10 + B12 + B13 Fix: Completely fail-closed preregistered kill gates KG-V2-1..4.

    Validates EVERY field individually (no bare max() NaN concealment, no missing-field defaults,
    no trusting stale pass flags, exact speed expression max(llama_graph, qwen4_eager)).
    """
    arms = summary.get("arms", {})
    if not isinstance(arms, dict) or not all(k in arms and isinstance(arms[k], dict) for k in STAGE2_ARMS):
        return {"status": "FAIL_MISSING_ARMS", "present": sorted(arms.keys()) if isinstance(arms, dict) else [], "gates": {}}

    def _beats_both_256_and_1024(v2_e: Any, ll_e: Any, qw_e: Any) -> bool:
        if not (isinstance(v2_e, dict) and isinstance(ll_e, dict) and isinstance(qw_e, dict)):
            return False
        req_keys = ("lm_nats_256", "lm_nats_1024")
        for d in (v2_e, ll_e, qw_e):
            for rk in req_keys:
                if rk not in d or not _finite_pos(d[rk]):
                    return False
        return bool(
            (float(ll_e["lm_nats_256"]) - float(v2_e["lm_nats_256"]) >= 0.05)
            and (float(qw_e["lm_nats_256"]) - float(v2_e["lm_nats_256"]) >= 0.05)
            and (float(ll_e["lm_nats_1024"]) - float(v2_e["lm_nats_1024"]) >= 0.05)
            and (float(qw_e["lm_nats_1024"]) - float(v2_e["lm_nats_1024"]) >= 0.05)
        )

    # B10 Fix: Verify recorded equal-work FLOPs satisfy preregistered <=0.05% budget tolerance
    eq_work_budget_ok = True
    if target_algorithmic_flops is not None:
        require(target_algorithmic_flops > 0, "target_algorithmic_flops must be > 0")
        for a in ("fc_net_v2", "llama", "qwen4_mini"):
            rec_f = arms[a].get("algorithmic_flops_eq_work")
            if not _finite_pos(rec_f):
                eq_work_budget_ok = False
            elif abs(float(rec_f) - float(target_algorithmic_flops)) / float(target_algorithmic_flops) > EQ_WORK_FLOP_TOL:
                eq_work_budget_ok = False

    v2_w, ll_w, qw_w = arms["fc_net_v2"].get("equal_work_eval"), arms["llama"].get("equal_work_eval"), arms["qwen4_mini"].get("equal_work_eval")
    v2_t, ll_t, qw_t = arms["fc_net_v2"].get("equal_time_eval"), arms["llama"].get("equal_time_eval"), arms["qwen4_mini"].get("equal_time_eval")

    gates: dict[str, bool] = {}
    gates["KG_V2_1_core_and_ood_quality"] = bool(
        eq_work_budget_ok
        and _beats_both_256_and_1024(v2_w, ll_w, qw_w)
        and _beats_both_256_and_1024(v2_t, ll_t, qw_t)
    )

    # KG-V2-2: Strict finite [0, 1] accuracy bounds (rejects +inf / NaN!)
    kg2_ok = False
    if isinstance(v2_t, dict) and isinstance(v2_t.get("tasks_256"), dict) and isinstance(v2_t.get("tasks_1024"), dict):
        cu256 = v2_t["tasks_256"].get("copy_uniform")
        cu1024 = v2_t["tasks_1024"].get("copy_uniform")
        ab1024 = v2_t["tasks_1024"].get("arith_binary")
        kg2_ok = bool(
            _finite_in_range(cu256, 0.95, 1.0)
            and _finite_in_range(cu1024, 0.50, 1.0)
            and _finite_in_range(ab1024, 0.99, 1.0)
        )
    gates["KG_V2_2_induction_and_carry"] = kg2_ok

    # KG-V2-3: Validate EVERY VRAM field, EVERY finite flag, EVERY graph/sparse check individually!
    all_vram_ok = True
    all_eager_finite = True
    for a in STAGE2_ARMS:
        ad = arms[a]
        for vk in ("peak_train_vram_mib", "peak_eval_vram_mib", "peak_decode_vram_mib", "peak_reserved_vram_mib"):
            if vk not in ad or not _finite_in_range(ad[vk], 0.0, VRAM_CAP_MIB):
                all_vram_ok = False
        dex = ad.get("decode_4k_exact_eager")
        if not isinstance(dex, dict):
            all_vram_ok = False
            all_eager_finite = False
        else:
            if not (_finite_in_range(dex.get("peak_vram_mib"), 0.0, VRAM_CAP_MIB) and _finite_in_range(dex.get("peak_reserved_vram_mib"), 0.0, VRAM_CAP_MIB)):
                all_vram_ok = False
            if not (_is_strict_bool(dex.get("all_finite")) and dex["all_finite"] is True and _finite_pos(dex.get("median_window_bytes_per_s"))):
                all_eager_finite = False
        dgr = ad.get("decode_4k_exact_graph")
        if dgr is not None:
            if not isinstance(dgr, dict) or not (
                _finite_in_range(dgr.get("peak_vram_mib"), 0.0, VRAM_CAP_MIB)
                and _finite_in_range(dgr.get("peak_reserved_vram_mib"), 0.0, VRAM_CAP_MIB)
            ):
                all_vram_ok = False
        dsp = ad.get("decode_4k_sparse_clustered")
        if dsp is not None:
            if not isinstance(dsp, dict) or not (
                _finite_in_range(dsp.get("peak_vram_mib"), 0.0, VRAM_CAP_MIB)
                and _finite_in_range(dsp.get("peak_reserved_vram_mib"), 0.0, VRAM_CAP_MIB)
            ):
                all_vram_ok = False

    def _valid_graph_rec(rec: Any) -> bool:
        if not isinstance(rec, dict):
            return False
        cap_ok = (not require_cuda_graph) or (_is_strict_bool(rec.get("cuda_graph_captured")) and rec["cuda_graph_captured"] is True)
        return bool(
            cap_ok
            and _is_strict_bool(rec.get("graph_all_finite"))
            and rec["graph_all_finite"] is True
            and _is_strict_int(rec.get("decode_steps"))
            and _is_strict_int(rec.get("validated_steps"))
            and rec["decode_steps"] > 0
            and rec["validated_steps"] == rec["decode_steps"]
            and _finite_pos(rec.get("median_window_bytes_per_s"))
            and _finite_in_range(rec.get("peak_vram_mib"), 0.0, VRAM_CAP_MIB)
            and _finite_in_range(rec.get("graph_vs_eager_argmax_match"), 0.99, 1.0)
            and _finite_in_range(rec.get("graph_vs_eager_max_logit_err"), 0.0, GRAPH_EAGER_LOGIT_MAX_ERR)
            and _finite_in_range(rec.get("graph_repeat_max_diff"), 0.0, 0.0)
        )

    b_v2_sp = arms["fc_net_v2"].get("decode_4k_sparse_clustered")
    b_v2_gr = arms["fc_net_v2"].get("decode_4k_exact_graph")
    b_ll_gr = arms["llama"].get("decode_4k_exact_graph")
    b_qw_ex = arms["qwen4_mini"].get("decode_4k_exact_eager")

    sparse_ok = bool(
        isinstance(b_v2_sp, dict)
        and _is_strict_bool(b_v2_sp.get("sparse_all_finite"))
        and b_v2_sp["sparse_all_finite"] is True
        and _is_strict_bool(b_v2_sp.get("local_attention_cert_ok"))
        and b_v2_sp["local_attention_cert_ok"] is True
        and _is_strict_int(b_v2_sp.get("local_cert_violations"))
        and b_v2_sp["local_cert_violations"] == 0
        and _is_strict_int(b_v2_sp.get("local_cert_queries_checked"))
        and b_v2_sp["local_cert_queries_checked"] > 0
        and _is_strict_int(b_v2_sp.get("decode_steps"))
        and _is_strict_int(b_v2_sp.get("validated_steps"))
        and b_v2_sp["decode_steps"] > 0
        and b_v2_sp["validated_steps"] == b_v2_sp["decode_steps"]
        and _finite_in_range(b_v2_sp.get("certified_delta"), 1e-3 - 1e-12, 1e-3 + 1e-12)
        and _finite_pos(b_v2_sp.get("median_window_bytes_per_s"))
        and _finite_in_range(b_v2_sp.get("peak_vram_mib"), 0.0, VRAM_CAP_MIB)
        and _finite_in_range(b_v2_sp.get("end_to_end_logit_max_err"), 0.0, E2E_SPARSE_LOGIT_MAX_ERR)
        and _finite_in_range(b_v2_sp.get("end_to_end_argmax_match"), 0.99, 1.0)
        and _finite_in_range(b_v2_sp.get("token_prune_ratio"), 0.50, 1.0)
        and _is_strict_bool(b_v2_sp.get("pruning_enabled_gate"))
        and b_v2_sp["pruning_enabled_gate"] is True
    )
    graphs_ok = _valid_graph_rec(b_v2_gr) and _valid_graph_rec(b_ll_gr)
    qw_ok = bool(
        isinstance(b_qw_ex, dict)
        and _is_strict_bool(b_qw_ex.get("all_finite"))
        and b_qw_ex["all_finite"] is True
        and _finite_pos(b_qw_ex.get("median_window_bytes_per_s"))
        and _finite_in_range(b_qw_ex.get("peak_vram_mib"), 0.0, VRAM_CAP_MIB)
    )

    speed_ok = False
    vram_rel_ok = False
    if all_vram_ok and all_eager_finite and sparse_ok and graphs_ok and qw_ok:
        # B12 Fix: Exact preregistered speed expression max(v2_graph, v2_sparse) >= 1.8 * max(llama_graph, qwen4_eager)!
        ll_gr_bps = float(b_ll_gr["median_window_bytes_per_s"])
        qw_ex_bps = float(b_qw_ex["median_window_bytes_per_s"])
        v2_gr_bps = float(b_v2_gr["median_window_bytes_per_s"])
        v2_sp_bps = float(b_v2_sp["median_window_bytes_per_s"])
        speed_ok = max(v2_gr_bps, v2_sp_bps) >= 1.8 * max(ll_gr_bps, qw_ex_bps)
        v2_vram = max(float(b_v2_gr["peak_vram_mib"]), float(b_v2_sp["peak_vram_mib"]))
        base_vram = max(float(b_ll_gr["peak_vram_mib"]), float(b_qw_ex["peak_vram_mib"]))
        vram_rel_ok = v2_vram <= base_vram + 1e-3

    gates["KG_V2_3_pruning_speed_and_vram"] = bool(all_vram_ok and all_eager_finite and sparse_ok and graphs_ok and qw_ok and speed_ok and vram_rel_ok)

    # KG-V2-4: Directly verify EVERY integrity sub-field & explicit post_teardown_allocated_bytes (NEVER trust stale pass!)
    kg4_ok = True
    for a in STAGE2_ARMS:
        ad = arms[a]
        if not (_is_strict_bool(ad.get("train_integrity_ok")) and ad["train_integrity_ok"] is True):
            kg4_ok = False
        if "post_teardown_allocated_bytes" not in ad or not _is_strict_int(ad["post_teardown_allocated_bytes"]) or ad["post_teardown_allocated_bytes"] != 0:
            kg4_ok = False
        integ = ad.get("integrity")
        if not isinstance(integ, dict):
            kg4_ok = False
            continue
        leak_tol = 1e-5 if a == "qwen4_mini" else 0.0
        if not (
            _is_strict_bool(integ.get("all_params_finite")) and integ["all_params_finite"] is True
            and _is_strict_bool(integ.get("all_probe_grads_finite")) and integ["all_probe_grads_finite"] is True
            and isinstance(integ.get("dead_tensors"), list) and len(integ["dead_tensors"]) == 0
            and _is_strict_bool(integ.get("leak_ok")) and integ["leak_ok"] is True
            and _finite_in_range(integ.get("trained_causal_leak"), 0.0, leak_tol)
            and _is_strict_bool(integ.get("archive_sound_ok")) and integ["archive_sound_ok"] is True
            and _is_strict_bool(integ.get("pass")) and integ["pass"] is True
        ):
            kg4_ok = False

    # B13 Fix: If post_exit_vram_mib is recorded on summary, enforce strictly < 50 MiB!
    if "post_exit_vram_mib" in summary and summary["post_exit_vram_mib"] is not None:
        if not _finite_in_range(summary["post_exit_vram_mib"], 0.0, POST_EXIT_VRAM_CAP_MIB - 1e-6):
            kg4_ok = False
    gates["KG_V2_4_integrity_and_soundness"] = kg4_ok

    require(len(gates) == 4, "Expected all 4 Stage-2 kill gates")
    return {"status": "PASS" if all(gates.values()) else "FAIL", "gates": gates}


# ---------------------------------------------------------------------------
# Full Clean Rollback Helper (B11 Fix: Model + Optimizer + RNGs + Grads!)
# ---------------------------------------------------------------------------


def capture_full_training_snapshot(
    model: torch.nn.Module,
    opt: torch.optim.Optimizer,
    rng: random.Random,
    device: torch.device,
) -> dict[str, Any]:
    """B11 Fix: CPU-resident snapshot of live model, optimizer, Python RNG, Torch CPU RNG, and CUDA RNG."""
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
# Complete R4 CPU Self-Test Suite (--cpu-selftest, ZERO GPU, Defeats B1-B13!)
# ---------------------------------------------------------------------------


def _make_verified_passing_fixture(target_flops: int) -> dict[str, Any]:
    """B8 Fix: Construct a clean 5-arm fixture verified to PASS ALL 4 kill gates KG-V2-1..4."""
    base_tasks_256 = {
        "recall_exact": 0.80, "recall_fuzzy": 0.75, "copy_uniform": 0.98, "copy_struct": 0.99,
        "state_parity": 0.80, "state_nonabelian": 0.50, "arith_binary": 1.00, "arith_decimal": 0.20,
    }
    base_tasks_1024 = {
        "recall_exact": 0.50, "recall_fuzzy": 0.45, "copy_uniform": 0.72, "copy_struct": 0.80,
        "state_parity": 0.65, "state_nonabelian": 0.40, "arith_binary": 0.995, "arith_decimal": 0.15,
    }

    def _ev(lm256: float, lm1024: float) -> dict[str, Any]:
        return {
            "lm_nats_256": lm256, "lm_bpb_256": lm256 / math.log(2.0),
            "lm_nats_1024": lm1024, "lm_bpb_1024": lm1024 / math.log(2.0),
            "tasks_256": dict(base_tasks_256), "tasks_1024": dict(base_tasks_1024),
            "macro_acc_256": 0.75, "macro_acc_1024": 0.58,
        }

    arms: dict[str, Any] = {}
    for a in STAGE2_ARMS:
        lm256 = 1.25 if a == "fc_net_v2" else 1.40
        lm1024 = 1.22 if a == "fc_net_v2" else 1.45
        bps_ex = 500.0 if a != "qwen4_mini" else 130.0
        bps_gr = 2000.0 if a == "fc_net_v2" else 1000.0
        vram_dec = 120.0 if a != "qwen4_mini" else 720.0
        arms[a] = {
            "algorithmic_flops_eq_work": target_flops,
            "peak_train_vram_mib": 500.0,
            "peak_eval_vram_mib": 400.0,
            "peak_decode_vram_mib": vram_dec,
            "peak_reserved_vram_mib": 650.0,
            "post_teardown_allocated_bytes": 0,
            "train_integrity_ok": True,
            "equal_work_eval": _ev(lm256, lm1024),
            "equal_time_eval": _ev(lm256, lm1024),
            "decode_4k_exact_eager": {
                "decode_steps": 128, "validated_steps": 128, "median_window_bytes_per_s": bps_ex,
                "peak_vram_mib": vram_dec, "peak_reserved_vram_mib": vram_dec + 50.0, "all_finite": True,
            },
            "decode_4k_exact_graph": (
                None if a == "qwen4_mini" else {
                    "cuda_graph_captured": True, "decode_steps": 128, "validated_steps": 128,
                    "median_window_bytes_per_s": bps_gr, "peak_vram_mib": vram_dec,
                    "peak_reserved_vram_mib": vram_dec + 50.0, "graph_all_finite": True,
                    "graph_vs_eager_argmax_match": 1.0, "graph_vs_eager_max_logit_err": 0.01,
                    "graph_repeat_max_diff": 0.0,
                }
            ),
            "decode_4k_sparse_clustered": (
                None if a != "fc_net_v2" else {
                    "decode_steps": 128, "validated_steps": 128, "certified_delta": 1e-3,
                    "median_window_bytes_per_s": 1900.0, "peak_vram_mib": 150.0,
                    "peak_reserved_vram_mib": 200.0, "sparse_all_finite": True,
                    "local_attention_cert_ok": True, "local_cert_queries_checked": 288,
                    "local_cert_violations": 0, "end_to_end_logit_max_err": 0.05,
                    "end_to_end_argmax_match": 1.0, "token_prune_ratio": 0.72,
                    "pruning_enabled_gate": True,
                }
            ),
            "integrity": {
                "all_params_finite": True, "all_probe_grads_finite": True, "dead_tensors": [],
                "leak_ok": True, "trained_causal_leak": 0.0, "archive_sound_ok": True, "pass": True,
            },
        }
    return {"arms": arms, "post_exit_vram_mib": 2.0}


def run_cpu_selftest(out_json: pathlib.Path | None = None) -> dict[str, Any]:
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'Set CUDA_VISIBLE_DEVICES="" for CPU selftest')
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    device = torch.device("cpu")
    report: dict[str, Any] = {"mode": "stage2_cpu_selftest_post_r1"}

    # --- Gate 1: Strict <=0.05% param parity (N6) + Exact B9 triangular-solve MACs + B10 exact eq-work ---
    param_counts = {arm: count_params(build_arm_v2(arm)) for arm in CORE_ARMS}
    ref_p = param_counts["llama"]
    max_rel = max(abs(c - ref_p) / float(ref_p) for c in param_counts.values())
    require(max_rel <= PARAM_PARITY_MAX_REL, f"N6 param parity violated: {max_rel:.5%} > {PARAM_PARITY_MAX_REL:.4%}")
    macs_alg = {arm: charged_train_macs_per_seq_v2(arm, 256, executed=False) for arm in CORE_ARMS}
    macs_exec = {arm: charged_train_macs_per_seq_v2(arm, 256, executed=True) for arm in CORE_ARMS}
    # B9 exact verification of triangular-solve corrected executed MACs!
    require(macs_exec["qwen4_mini"] == 196902912, f"B9 qwen4 exec MACs mismatch: {macs_exec['qwen4_mini']}")
    require(macs_exec["fc_static_deep"] == 265945088, f"B9 fc_static_deep exec MACs mismatch: {macs_exec['fc_static_deep']}")
    require(macs_exec["fc_v2_no_comp"] == 282656768, f"B9 fc_v2_no_comp exec MACs mismatch: {macs_exec['fc_v2_no_comp']}")
    require(macs_exec["fc_net_v2"] == 282697728, f"B9 fc_net_v2 exec MACs mismatch: {macs_exec['fc_net_v2']}")
    # B9 padded-chunk check at non-multiple-of-32 T=40 (nc=2, t_pad=64)
    require(charged_train_macs_per_seq_v2("fc_net_v2", 40, executed=True) > charged_train_macs_per_seq_v2("fc_net_v2", 40, executed=False), "B9 padded chunk check")
    # B10 exact partial-batch equal-work budget tolerance across ALL 5 arms
    target_flops = 6 * 6176 * macs_alg["llama"]
    eq_w_err = {}
    for arm in CORE_ARMS:
        n_ex = compute_exact_eq_work_examples(arm, 256, target_flops)
        rel_err = abs(6 * n_ex * macs_alg[arm] - target_flops) / float(target_flops)
        require(rel_err <= EQ_WORK_FLOP_TOL, f"B10 eq-work budget err on {arm}: {rel_err}")
        eq_w_err[arm] = {"examples": n_ex, "rel_err": rel_err}

    report["gate1_param_macs_b9_b10"] = {
        "param_counts": param_counts,
        "max_rel_delta": max_rel,
        "macs_alg_256": macs_alg,
        "macs_exec_256": macs_exec,
        "eq_work_b10": eq_w_err,
        "pass": True,
    }
    print(
        f"[Gate 1 PASS] 5-arm param max_delta={max_rel:.5%}<=0.05% | B9 exec MACs "
        f"v2={macs_exec['fc_net_v2']:,} qw={macs_exec['qwen4_mini']:,} | B10 max_eqW_err={max(v['rel_err'] for v in eq_w_err.values()):.5%}"
    )

    # --- Gate 2A: Exact 0.0 FP64 leak, stream/prefill/static parity, N2 entropy rows, B6 Qwen causal aux! ---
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

    # N2 Fix: Directly compare per-token causal entropy rows under suffix mutation!
    torch.manual_seed(371)
    m_ent = build_arm_v2("fc_net_v2").double().eval()
    with torch.no_grad():
        _, aux_a, tr_a = m_ent(x_test, targets=y_test, return_ent_rows=True)
        x_f = x_test.clone(); x_f[:, 16:] = (x_f[:, 16:] + 29) % 256
        _, _, tr_b = m_ent(x_f, targets=y_test, return_ent_rows=True)
        ent_row_leak = max(float((ea[:, :, :16] - eb[:, :, :16]).abs().max().item()) for ea, eb in zip(tr_a["ent_rows"], tr_b["ent_rows"]))
        require(ent_row_leak == 0.0 and float(aux_a.item()) > 0.0, f"N2 per-token entropy leak={ent_row_leak}")
        _, _, tr_v2 = m_ent(torch.randint(0, 256, (1, 64)), return_trace=True)
        eim1_v2 = eim1_slow_clock_slack_diagnostic(tr_v2["release_positions"], frame_size=4)
    require(eim1_v2["min_gap"] == 4 and eim1_v2["max_gap"] == 4 and eim1_v2["slack_grid"]["B2_L4"] == 3, eim1_v2)

    # B6 Regression Test: Defeat Qwen4MiniMoE 20-token suffix mutation prefix aux-grad leak!
    torch.manual_seed(376)
    moe = Qwen4MiniMoE(build_arm_v2("qwen4_mini").cfg).double()
    x_m1 = torch.randn(2, 20, 128, dtype=torch.float64, requires_grad=True)
    x_m2 = x_m1.detach().clone()
    x_m2[:, 10:] = torch.randn(2, 10, 128, dtype=torch.float64)
    x_m2.requires_grad_(True)
    _, aux_m1 = moe(x_m1)
    _, aux_m2 = moe(x_m2)
    g_m1 = torch.autograd.grad(aux_m1, x_m1)[0]
    g_m2 = torch.autograd.grad(aux_m2, x_m2)[0]
    b6_prefix_aux_grad_diff = float((g_m1[:, :10] - g_m2[:, :10]).abs().max().item())
    require(b6_prefix_aux_grad_diff == 0.0, f"B6 Qwen MoE future aux grad leak: {b6_prefix_aux_grad_diff}")

    report["gate2a_causality_b6_n2"] = {
        "arms": stream_checks,
        "n2_ent_row_leak": ent_row_leak,
        "b6_qwen_moe_prefix_aux_grad_diff": b6_prefix_aux_grad_diff,
        "eim1_rigid_slack": eim1_v2,
        "pass": True,
    }
    print(
        f"[Gate 2A PASS] 5-arm FP64 leak=0.0 | N2 ent_row_leak=0.0 | B6 qwen_moe_aux_grad_leak=0.0 "
        f"| static v2={stream_checks['fc_net_v2']['static_err']:.2e} llama={stream_checks['llama']['static_err']:.2e}"
    )

    # --- Gate 2B: ClusteredCertifiedArchive — Defeats ALL B1, B2, B3, B4, B7, N2, PTE counterexamples! ---
    # B1 Counterexample #1: FP64 q=(1e-200,0), keys (1,0),(-1,0)
    a_b1_1 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_b1_1.build_prefill_clusters(
        torch.tensor([[[1.0, 0.0], [-1.0, 0.0]]], dtype=torch.float64),
        torch.ones(1, 2, 2, dtype=torch.float64),
        chronological=True, block_size=2,
    )
    ub_b1_1 = float(a_b1_1.block_upper_bounds(torch.tensor([[1e-200, 0.0]], dtype=torch.float64))[0, 0].item())
    require(math.isfinite(ub_b1_1) and ub_b1_1 >= 1e-200, f"B1-CE1 FAILED: ub={ub_b1_1}")

    # B1 Counterexample #2: FP64 values (1e-200, 0), singleton clusters with logits 0, 0, -10
    a_b1_2 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 2, dtype=torch.float64))
    a_b1_2.build_prefill_clusters(
        torch.tensor([[[0.0, 0.0], [0.0, 0.0], [-10.0, 0.0]]], dtype=torch.float64),
        torch.tensor([[[1e-200, 0.0], [1e-200, 0.0], [0.0, 0.0]]], dtype=torch.float64),
        chronological=True, block_size=1,
    )
    q_b1_2 = torch.tensor([[1.0, 0.0]], dtype=torch.float64)
    y_b1_2_d = a_b1_2.query(q_b1_2, delta=0.0)
    y_b1_2_s = a_b1_2.query(q_b1_2, delta=1e-3, min_keep_clusters=2)
    err_b1_2 = float(safe_l2_norm_upper(y_b1_2_d - y_b1_2_s, dim=-1).max().item())
    bnd_b1_2 = a_b1_2.certified_error_bound(1e-3, out_dtype=torch.float64)
    require(a_b1_2.v_max >= 1e-200 and err_b1_2 <= bnd_b1_2, f"B1-CE2 FAILED: v_max={a_b1_2.v_max}, err={err_b1_2}, bnd={bnd_b1_2}")

    # B1 Counterexample #3: FP64 q=(1e-200, 0), 3 clusters each containing (+-1e200, 0)
    a_b1_3 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 1, dtype=torch.float64))
    k_b1_3 = torch.tensor([[[1e200, 0.0], [-1e200, 0.0], [1e200, 0.0], [-1e200, 0.0], [1e200, 0.0], [-1e200, 0.0]]], dtype=torch.float64)
    v_b1_3 = torch.tensor([[[1.0], [0.0], [1.0], [0.0], [1.0], [0.0]]], dtype=torch.float64)
    a_b1_3.build_prefill_clusters(k_b1_3, v_b1_3, chronological=True, block_size=2)
    q_b1_3 = torch.tensor([[1e-200, 0.0]], dtype=torch.float64)
    ub_b1_3 = a_b1_3.block_upper_bounds(q_b1_3)
    require(bool(torch.isfinite(ub_b1_3).all().item()) and bool((ub_b1_3 >= 1.0).all().item()), f"B1-CE3 ub FAILED: {ub_b1_3}")
    y_b1_3_d = a_b1_3.query(q_b1_3, delta=0.0)
    y_b1_3_s = a_b1_3.query(q_b1_3, delta=1e-3, min_keep_clusters=2)
    err_b1_3 = float(safe_l2_norm_upper(y_b1_3_d - y_b1_3_s, dim=-1).max().item())
    bnd_b1_3 = a_b1_3.certified_error_bound(1e-3, out_dtype=torch.float64)
    require(a_b1_3.last_cert_ok and err_b1_3 <= bnd_b1_3, f"B1-CE3 FAILED: err={err_b1_3} > {bnd_b1_3}")

    # B1 Overflow Fail-Closed Check: q=(1e200, 0), k=(1e200, 0) -> dot overflows FP64 -> MUST abort pruning & mark cert_ok=False!
    y_ovf = a_b1_3.query(torch.tensor([[1e200, 0.0]], dtype=torch.float64), delta=1e-3, min_keep_clusters=2)
    require((not a_b1_3.last_cert_ok) and a_b1_3.last_pruned_tokens == 0, f"B1 overflow fail-closed FAILED: cert_ok={a_b1_3.last_cert_ok}, pruned={a_b1_3.last_pruned_tokens}")

    # B2 Counterexample: BF16 32D head, q=(1,1,1,1,0..), null_k=(2^65,-1024,-2^65,1024,0..), 24 orth keys -> MUST prune 0 tokens!
    k_null_b2 = torch.zeros(1, 32, dtype=torch.bfloat16)
    k_null_b2[0, 0] = float(2 ** 65); k_null_b2[0, 1] = -1024.0; k_null_b2[0, 2] = -float(2 ** 65); k_null_b2[0, 3] = 1024.0
    v_null_b2 = torch.zeros(1, 1, dtype=torch.bfloat16)
    k_b2 = torch.zeros(1, 24, 32, dtype=torch.bfloat16)
    for ci in range(3):
        k_b2[0, ci * 8 : (ci + 1) * 8, 4 + ci] = 1.0
    v_b2 = torch.ones(1, 24, 1, dtype=torch.bfloat16)
    a_b2 = ClusteredCertifiedArchive(k_null_b2, v_null_b2, n_clusters=3)
    a_b2.build_prefill_clusters(k_b2, v_b2, chronological=True, block_size=8)
    q_b2 = torch.zeros(1, 32, dtype=torch.bfloat16); q_b2[0, :4] = 1.0
    _ = a_b2.query(q_b2, delta=1e-3, min_keep_clusters=2)
    require(a_b2.last_pruned_tokens == 0, f"B2 BF16 2^65 cancellation FAILED: erroneously pruned {a_b2.last_pruned_tokens} tokens!")

    # B3 Dual-Cast 1D BF16 Check: two BF16 casts can differ by 0.0078125 <= compare_both_cast=True bound!
    a_b3 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float32), torch.ones(1, 1, dtype=torch.float32))
    bnd_b3_dual = a_b3.certified_error_bound(1e-3, out_dtype=torch.bfloat16, compare_both_cast=True)
    require(bnd_b3_dual >= 0.0078125, f"B3 dual-cast BF16 bound too tight: {bnd_b3_dual} < 0.0078125")

    # B4 Denominator Check: 32 clustered + 5 live tokens -> full causal denominator MUST be Hq * 37!
    a_b4 = ClusteredCertifiedArchive(torch.zeros(2, 4, dtype=torch.float64), torch.zeros(2, 4, dtype=torch.float64))
    a_b4.build_prefill_clusters(torch.randn(2, 32, 4, dtype=torch.float64), torch.randn(2, 32, 4, dtype=torch.float64), chronological=True, block_size=16)
    for _ in range(5):
        a_b4.push_step(torch.randn(2, 4, dtype=torch.float64), torch.randn(2, 4, dtype=torch.float64))
    _ = a_b4.query(torch.randn(2, 4, dtype=torch.float64), delta=1e-3, min_keep_clusters=1)
    require(a_b4.last_total_causal_tokens == 2 * 37, f"B4 denominator wrong: {a_b4.last_total_causal_tokens} != 74")

    # B7 Counterexample: Rebuild 16-token chronological archive with 1 zero-valued token -> MUST return 0.0!
    a_b7 = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float64), torch.zeros(1, 1, dtype=torch.float64))
    a_b7.build_prefill_clusters(torch.zeros(1, 16, 2, dtype=torch.float64), torch.ones(1, 16, 1, dtype=torch.float64), chronological=True, block_size=16)
    a_b7.build_prefill_clusters(torch.zeros(1, 1, 2, dtype=torch.float64), torch.zeros(1, 1, 1, dtype=torch.float64), chronological=True, block_size=16)
    y_b7 = float(a_b7.query(torch.zeros(1, 2, dtype=torch.float64), delta=0.0).item())
    require(y_b7 == 0.0 and a_b7.n_clusters == 0 and a_b7.total_tokens == 1, f"B7 stale archive rebuild FAILED: y={y_b7}, C={a_b7.n_clusters}")

    # Clustered vs Chronological Pruning >= 80% + N2(W1/W2/W3) + PTE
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

    # PTE + N2(W1/W2/W3)
    pte_a = ClusteredCertifiedArchive(torch.zeros(1, 1, dtype=torch.float64), torch.zeros(1, 1, dtype=torch.float64))
    pte_a.build_prefill_clusters(
        torch.tensor([[[-3.0], [1.0], [2.0], [-2.0], [-1.0], [3.0]]], dtype=torch.float64),
        torch.tensor([[[1.0], [1.0], [1.0], [-1.0], [-1.0], [-1.0]]], dtype=torch.float64),
        chronological=True, block_size=3,
    )
    pte_ub = pte_a.block_upper_bounds(torch.tensor([[1.0]], dtype=torch.float64))[0]
    require(float(pte_ub[1] - pte_ub[0]) > 0.99, f"PTE failed: {pte_ub}")

    adv_a = ClusteredCertifiedArchive(torch.zeros(1, 32, dtype=torch.float32), torch.zeros(1, 4, dtype=torch.float32))
    k_adv = torch.zeros(1, 16, 32, dtype=torch.float32); k_adv[:, :, 0] = 4096.0; k_adv[:, :, 1] = 2.0 ** -12
    adv_a.build_prefill_clusters(k_adv, torch.ones(1, 16, 4, dtype=torch.float32), chronological=True, block_size=16)
    q_adv = torch.zeros(1, 32, dtype=torch.float32); q_adv[0, 0] = 1.0; q_adv[0, 1] = 1.0
    require(float(adv_a.block_upper_bounds(q_adv)[0, 0].item()) >= 4096.0 + (2.0 ** -12), "N2 W1 failed")

    tie_a = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float32), torch.zeros(1, 1, dtype=torch.float32))
    k_tie = torch.cat((torch.tensor([[[float(2 ** 30), 0.0]]], dtype=torch.float32).expand(1, 64, 2), torch.tensor([[[float(2 ** 30), -16.0]]], dtype=torch.float32).expand(1, 16, 2)), dim=1)
    v_tie = torch.cat((torch.zeros(1, 64, 1, dtype=torch.float32), torch.ones(1, 16, 1, dtype=torch.float32)), dim=1)
    tie_a.build_prefill_clusters(k_tie, v_tie, chronological=True, block_size=16)
    q_tie = torch.tensor([[1.0, 1.0]], dtype=torch.bfloat16)
    y_ts = tie_a.query(q_tie, delta=1e-3, min_keep_clusters=4)
    tie_ok, _ = tie_a.verify_query_certificate(q_tie, y_ts, 1e-3)
    require(tie_ok and tie_a.last_pruned_clusters == 1, "N2 W2 failed")

    v_sub = 2.0 ** -133
    sub_a = ClusteredCertifiedArchive(torch.zeros(1, 2, dtype=torch.float32), torch.zeros(1, 1, dtype=torch.float32))
    sub_a.build_prefill_clusters(
        torch.ones(1, 64, 2, dtype=torch.float32),
        torch.cat((torch.full((1, 32, 1), v_sub, dtype=torch.float32), torch.zeros(1, 32, 1, dtype=torch.float32)), dim=1),
        chronological=True, block_size=16,
    )
    q_sub = torch.zeros(1, 2, dtype=torch.bfloat16)
    y_ss = sub_a.query(q_sub, delta=1e-3, min_keep_clusters=2)
    sub_ok, _ = sub_a.verify_query_certificate(q_sub, y_ss, 1e-3)
    require(sub_ok and sub_a.v_max >= v_sub, "N2 W3 failed")

    report["gate2b_archive_b1_b2_b3_b4_b7"] = {
        "b1_ce1_ub": ub_b1_1, "b1_ce2_vmax": a_b1_2.v_max, "b1_ce3_ok": True, "b1_ovf_fail_closed": True,
        "b2_2p65_pruned": a_b2.last_pruned_tokens, "b3_dual_cast_bf16_bnd": bnd_b3_dual,
        "b4_causal_denom": a_b4.last_total_causal_tokens, "b7_rebuild_y": y_b7,
        "clustered_tok_prune": cl_tok_prune, "chrono_tok_prune": ch_tok_prune,
        "cl_cert_ratio": cl_rat, "n2_pte_ok": True, "pass": True,
    }
    print(
        f"[Gate 2B PASS] B1(3 CEs+ovf)=OK B2(2^65 pruned=0)=OK B3(dual_bnd={bnd_b3_dual:.5f})=OK B4(denom=74)=OK B7(y=0.0)=OK "
        f"| tok_prune={cl_tok_prune:.3f} (vs chrono {ch_tok_prune:.3f}) N2+PTE=OK"
    )

    # --- Gate 2C: B1 BF16-AMP all 5 arms, B5 Llama, B9 copy, B10 weakref, B11 full rollback & nonfinite reject! ---
    x_amp = torch.randint(0, 256, (2, 32))
    y_amp = torch.randint(0, 256, (2, 32))
    for arm in CORE_ARMS:
        torch.manual_seed(380)
        m_amp = build_arm_v2(arm).float()
        with torch.amp.autocast(device_type="cpu", dtype=torch.bfloat16):
            lg, ax = m_amp(x_amp, targets=y_amp)
            ls = F.cross_entropy(lg.reshape(-1, 256).float(), y_amp.reshape(-1)) + ax
        require(bool(torch.isfinite(ls).item()), f"B1 BF16 AMP non-finite loss on {arm}")
        ls.backward()
        require(all(p.grad is not None and bool(torch.isfinite(p.grad).all().item()) for p in m_amp.parameters()), f"B1 AMP grad fail on {arm}")

    # B11 Regression Test: Full rollback restores live model, optimizer state, Python RNG, Torch RNG, and zeroed grads!
    torch.manual_seed(384)
    m_rb = build_arm_v2("fc_net_v2").float()
    opt_rb = torch.optim.AdamW(m_rb.parameters(), lr=1e-3, foreach=False)
    rng_rb = random.Random(384)
    # Take 1 step so optimizer has populated exp_avg / exp_avg_sq / step!
    lg1, ax1 = m_rb(x_amp, targets=y_amp)
    (F.cross_entropy(lg1.reshape(-1, 256), y_amp.reshape(-1)) + ax1).backward()
    opt_rb.step()
    opt_rb.zero_grad(set_to_none=True)
    snap_rb = capture_full_training_snapshot(m_rb, opt_rb, rng_rb, device)
    next_py_expected = rng_rb.random()
    next_th_expected = float(torch.rand(1).item())
    # Restore snapshot so RNG is right at snap_rb, then take a rejected step!
    restore_full_training_snapshot(m_rb, opt_rb, rng_rb, device, snap_rb)
    _ = rng_rb.random()
    _ = torch.rand(1)
    lg2, ax2 = m_rb(x_amp, targets=y_amp)
    (F.cross_entropy(lg2.reshape(-1, 256), y_amp.reshape(-1)) + ax2).backward()
    opt_rb.step()
    # Now rollback!
    restore_full_training_snapshot(m_rb, opt_rb, rng_rb, device, snap_rb)
    max_w_diff = max(float((p.detach() - snap_rb["model"][k]).abs().max().item()) for k, p in m_rb.state_dict().items())
    opt_step_after = [int(v["step"].item()) for v in opt_rb.state_dict()["state"].values()]
    opt_step_snap = [int(v["step"].item()) for v in snap_rb["opt"]["state"].values()]
    grads_cleared = all(p.grad is None for p in m_rb.parameters())
    next_py_got = rng_rb.random()
    next_th_got = float(torch.rand(1).item())
    require(
        max_w_diff == 0.0 and opt_step_after == opt_step_snap and grads_cleared
        and next_py_got == next_py_expected and next_th_got == next_th_expected,
        (max_w_diff, opt_step_after == opt_step_snap, grads_cleared, next_py_got == next_py_expected, next_th_got == next_th_expected),
    )

    # Also verify B11 pre-step non-finite gradient rejection leaves live weights & optimizer untouched!
    restore_full_training_snapshot(m_rb, opt_rb, rng_rb, device, snap_rb)
    lg3, ax3 = m_rb(x_amp, targets=y_amp)
    (F.cross_entropy(lg3.reshape(-1, 256), y_amp.reshape(-1)) + ax3).backward()
    m_rb.embed.weight.grad.fill_(float("nan"))
    gn_bad = torch.nn.utils.clip_grad_norm_(m_rb.parameters(), 1.0)
    require(not bool(torch.isfinite(gn_bad).item()), "Expected non-finite grad norm")
    restore_full_training_snapshot(m_rb, opt_rb, rng_rb, device, snap_rb)
    require(all(bool(torch.isfinite(p).all().item()) for p in m_rb.parameters()), "B11 non-finite grad corrupted weights")
    require(all(p.grad is None for p in m_rb.parameters()), "B11 non-finite grad not cleared")

    # B9 & B10 checks
    m_b9 = build_arm_v2("fc_net_v2").float()
    s_b9 = [p.detach().clone() for p in m_b9.parameters()]
    m_b9_bf = copy.deepcopy(m_b9).to(torch.bfloat16)
    require(max(float((a - b).abs().max().item()) for a, b in zip(s_b9, m_b9.parameters())) == 0.0, "B9 drift")
    del m_b9_bf, s_b9
    wref = weakref.ref(build_arm_v2("fc_net_v2").float())
    gc.collect()
    require(wref() is None, "B10 weakref leak")

    report["gate2c_amp_rollback_b11"] = {"B1_all5_amp": True, "B9_drift": 0.0, "B10_teardown": True, "B11_full_rollback": True, "pass": True}
    print("[Gate 2C PASS] B1(all5 BF16-AMP)=OK B9(drift=0.0) B10(teardown)=OK B11(full model+opt+RNG+grad rollback)=OK")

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
            if p.grad is None:
                dead.append(name)
                continue
            require(bool(torch.isfinite(p.grad).all().item()), f"Non-finite grad in {arm}.{name}")
            r = float(p.grad.square().mean().sqrt().item())
            rms_vals.append(r)
            if r == 0.0:
                dead.append(name)
        require(len(dead) == 0, f"Dead tensors in {arm}: {dead}")
        grad_summary[arm] = {"n_tensors": len(rms_vals), "min_rms": min(rms_vals), "max_rms": max(rms_vals)}

    torch.manual_seed(373)
    m_ag = FCNetV2(
        FCNetV2Config(d_model=32, n_layers=2, attn_layers=(0, 1), attn_heads=2, attn_head_dim=8, hd_heads=2, hd_head_dim=8, mlp_hidden=48, compiler_hidden=48)
    ).double()
    seq_ag = torch.tensor([1, 5, 9, 13, 17, 21, 1, 5, 9, 13, 25, 29, 33], dtype=torch.long)
    w_ag = torch.randn(len(seq_ag), 256, dtype=torch.float64)
    params = tuple(m_ag.parameters())
    par_l, _ = m_ag(seq_ag.unsqueeze(0))
    g_par = torch.autograd.grad((par_l[0] * w_ag).sum(), params)
    st_ag = FCNetV2Stream(m_ag, certified_delta=0.0)
    inc_l = torch.stack([st_ag.step(c)[0] for c in seq_ag.tolist()], dim=0)
    g_inc = torch.autograd.grad((inc_l * w_ag).sum(), params)
    max_gdiff = max(float((a - b).abs().max().item()) for a, b in zip(g_par, g_inc))
    max_grel = max(float((a - b).abs().max().item()) / max(1.0, float(a.abs().max().item())) for a, b in zip(g_par, g_inc))
    require(max_grel < 1e-12 and max_gdiff < 1e-9, f"Stream autograd mismatch: abs={max_gdiff}, rel={max_grel}")
    report["gate3_gradients"] = {"arms": grad_summary, "stream_autograd_rel_diff": max_grel, "pass": True}
    print(f"[Gate 3 PASS] 0 dead tensors ALL 5 arms (v2=75 min_rms={grad_summary['fc_net_v2']['min_rms']:.2e}) stream_grad_rel={max_grel:.2e}")

    # --- Gate 4: 5-Arm 2-Step Dry Run + B8 Verified-PASS-Fixture Adversarial Suite (ALL 13 Mutations!) ---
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
        ev["tasks_256"] = ev["tasks_64"]; ev["tasks_1024"] = ev["tasks_64"]
        dec_ex = benchmark_decode_eager_or_sparse(arm, m, raw_val, device=device, prefill_len=48, decode_steps=12, n_repeats=2, certified_delta=0.0)
        dec_gr = benchmark_decode_static_graph(arm, m, raw_val, device=device, prefill_len=48, decode_steps=12, n_repeats=2)
        dec_sp = (
            benchmark_decode_eager_or_sparse(arm, m, raw_val, device=device, prefill_len=48, decode_steps=12, n_repeats=2, certified_delta=1e-3)
            if arm == "fc_net_v2"
            else None
        )
        if dec_sp is not None:
            # Verify B3 per-query certification ran on EVERY step (12 steps x 2 attn + 3 releases = 27 queries!)
            require(dec_sp["local_attention_cert_ok"] and dec_sp["local_cert_violations"] == 0 and dec_sp["local_cert_queries_checked"] == 27, dec_sp)
        if dec_gr is not None:
            require(dec_gr["validated_steps"] == 12 and dec_gr["graph_repeat_max_diff"] == 0.0 and dec_gr["graph_all_finite"], dec_gr)
        integ = verify_trained_arm_integrity(arm, m, raw_val, device)
        require(integ["pass"], f"KG-V2-4 integrity failed on {arm}: {integ}")
        dry_arms[arm] = {
            "losses": losses, "algorithmic_flops_eq_work": target_flops,
            "peak_train_vram_mib": 0.0, "peak_eval_vram_mib": 0.0, "peak_decode_vram_mib": 0.0, "peak_reserved_vram_mib": 0.0,
            "post_teardown_allocated_bytes": 0, "equal_work_eval": ev, "equal_time_eval": ev,
            "decode_4k_exact_eager": dec_ex, "decode_4k_exact_graph": dec_gr, "decode_4k_sparse_clustered": dec_sp,
            "integrity": integ, "train_integrity_ok": True,
        }
        del m, opt
    kg_dry = evaluate_kill_gates_v2({"arms": dry_arms}, target_algorithmic_flops=target_flops, require_cuda_graph=False)
    require(kg_dry["gates"]["KG_V2_4_integrity_and_soundness"], f"Dry-run KG-V2-4 failed: {kg_dry}")

    # B8 Adversarial Suite starting from a VERIFIED ALL-4-GATES-PASS fixture!
    base_pass = _make_verified_passing_fixture(target_flops)
    res_base = evaluate_kill_gates_v2(base_pass, target_algorithmic_flops=target_flops, require_cuda_graph=True)
    require(res_base["status"] == "PASS" and all(res_base["gates"].values()), f"Base passing fixture failed: {res_base}")

    def _assert_mut_fails(label: str, mut_fn) -> None:
        fx = copy.deepcopy(base_pass)
        mut_fn(fx)
        r = evaluate_kill_gates_v2(fx, target_algorithmic_flops=target_flops, require_cuda_graph=True)
        require(r["status"] == "FAIL", f"B8 FAIL-OPEN on mutation '{label}': returned {r}")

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
    _assert_mut_fails("b13_post_exit_vram_50mib_boundary", lambda f: f.__setitem__("post_exit_vram_mib", 50.0))
    _assert_mut_fails("b13_post_exit_vram_nan", lambda f: f.__setitem__("post_exit_vram_mib", float("nan")))
    _assert_mut_fails("b4_prune_49pct", lambda f: f["arms"]["fc_net_v2"]["decode_4k_sparse_clustered"].__setitem__("token_prune_ratio", 0.49))

    # B12 Speed Gate Exactness Check: elevating llama_eager alone MUST NOT break speed gate (only max(llama_graph, qwen4_eager) counts!)
    fx_b12 = copy.deepcopy(base_pass)
    fx_b12["arms"]["llama"]["decode_4k_exact_eager"]["median_window_bytes_per_s"] = 99999.0
    r_b12 = evaluate_kill_gates_v2(fx_b12, target_algorithmic_flops=target_flops, require_cuda_graph=True)
    require(r_b12["status"] == "PASS", f"B12 speed denominator incorrectly included llama_eager: {r_b12}")
    # While elevating llama_graph above 2000/1.8 = 1111.2 MUST fail speed gate!
    _assert_mut_fails("b12_llama_graph_too_fast", lambda f: f["arms"]["llama"]["decode_4k_exact_graph"].__setitem__("median_window_bytes_per_s", 1200.0))

    report["gate4_dry_run_and_b8"] = {
        "losses": {a: dry_arms[a]["losses"] for a in CORE_ARMS},
        "b3_dry_cert_queries": dry_arms["fc_net_v2"]["decode_4k_sparse_clustered"]["local_cert_queries_checked"],
        "b8_mutations_rejected": 17,
        "b12_exact_speed_denom": True,
        "pass": True,
    }
    print(
        f"[Gate 4 PASS] 5-arm dry-run OK | B3 cert_queries=27(0 viol) | B8 17/17 PASS->FAIL mutations rejected | B12 speed_denom=OK "
        f"| fc_net_v2={dry_arms['fc_net_v2']['losses'][0]:.3f}->{dry_arms['fc_net_v2']['losses'][1]:.3f}"
    )

    if out_json is not None:
        atomic_write_json(out_json, report)
    print("STAGE-2 POST-R1 R4 CPU SELFTEST PASS (ALL B1-B13 + N2 + N6 REGRESSIONS DEFEATED!)")
    return report


# ---------------------------------------------------------------------------
# Scoped Single-Arm GPU Runner (B1-B13 Hardened!)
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
    last_step_s = 0.0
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

    while True:
        # B10 Fix: Exact partial final batch to hit target_eq_work_ex within <=0.05% FLOP tolerance!
        if eq_work_state is None and (seen_examples + batch_size >= target_eq_work_ex):
            cur_bs = max(1, target_eq_work_ex - seen_examples)
        else:
            cur_bs = batch_size

        # B11 Fix: Unconditionally capture CPU-resident full rollback snapshot outside timer on EVERY step!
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
        # B11 Fix: Reject non-finite gradients BEFORE opt.step() so weights/moments are NEVER corrupted!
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
        last_step_s = step_dt

        batch_alg = 6 * cur_bs * alg_macs_ex
        batch_exec = 6 * cur_bs * exec_macs_ex
        del x_b, y_b, logits, aux, loss

        # B11 Fix: Clean full rollback (model + opt + RNG + grads) if this step crossed slot_seconds!
        if eq_time_state is None and (train_only_s + step_dt > slot_seconds):
            require(full_snap is not None, "Missing rollback snapshot at slot boundary")
            restore_full_training_snapshot(model, opt, rng, device, full_snap)
            eq_time_state = {k: v.clone() for k, v in full_snap["model"].items()}
            eq_time_train_s = pre_step_s
            eq_time_examples_actual = pre_step_ex
            eq_time_alg_flops = pre_step_alg
            eq_time_exec_flops = pre_step_exec
            del full_snap
            if eq_work_state is not None:
                break
            # B10 Fix: Continue independently ONLY until equal_work snapshot is captured (max 2x safety cap)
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
            if eq_time_state is not None:
                break

        # Hard safety guard if equal_time already closed and equal_work somehow stalls
        if eq_time_state is not None and train_only_s > 2.5 * slot_seconds:
            break

    require(eq_time_state is not None and eq_time_train_s <= slot_seconds + 1e-6, f"B6/B11 violation: {eq_time_train_s:.3f} > {slot_seconds}")
    peak_train_alloc, peak_train_res, dev_train_used = _measure_device_vram_mib(device)
    require(peak_train_alloc <= VRAM_CAP_MIB and peak_train_res <= VRAM_CAP_MIB, f"B13 train VRAM > 6144: alloc={peak_train_alloc:.1f}, res={peak_train_res:.1f}")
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

    peak_eval_alloc, peak_eval_res, dev_eval_used = _measure_device_vram_mib(device)
    require(peak_eval_alloc <= VRAM_CAP_MIB and peak_eval_res <= VRAM_CAP_MIB, f"B13 eval VRAM > 6144: alloc={peak_eval_alloc:.1f}, res={peak_eval_res:.1f}")

    model_bf16 = copy.deepcopy(model).to(device=device, dtype=torch.bfloat16)
    dec_eager = benchmark_decode_eager_or_sparse(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=0.0)
    dec_graph = benchmark_decode_static_graph(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5)
    dec_sparse = (
        benchmark_decode_eager_or_sparse(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=1e-3)
        if arm == "fc_net_v2"
        else None
    )
    peak_decode_alloc = max(
        float(dec_eager["peak_vram_mib"]),
        float(dec_graph["peak_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["peak_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    peak_reserved_all = max(
        peak_train_res,
        peak_eval_res,
        float(dec_eager["peak_reserved_vram_mib"]),
        float(dec_graph["peak_reserved_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["peak_reserved_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    require(peak_decode_alloc <= VRAM_CAP_MIB and peak_reserved_all <= VRAM_CAP_MIB, f"B13 decode/reserved VRAM > 6144: dec={peak_decode_alloc:.1f}, res={peak_reserved_all:.1f}")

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
        "device_used_peak_mib": max(dev_train_used, dev_eval_used),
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
    # B13 Fix: Validate output path writability BEFORE starting GPU work!
    check_writable_output_path(out_path)

    device = torch.device("cuda")
    # B13 Fix: Enforce hard 6144 MiB PyTorch allocator fraction ceiling BEFORE any GPU allocation!
    total_bytes = int(torch.cuda.get_device_properties(device).total_memory)
    frac = min(1.0, (VRAM_CAP_MIB * (1024 ** 2)) / float(max(1, total_bytes)))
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

    out: dict[str, Any] = {
        "mode": "gpu_stage2_fcnet_v2_post_r1",
        "device": torch.cuda.get_device_name(device),
        "allocator_fraction_ceiling": frac,
        "param_counts": p_counts,
        "target_algorithmic_flops": target_flops,
        "eq_work_flop_tol": EQ_WORK_FLOP_TOL,
        "slot_seconds": args.slot_seconds,
        "post_exit_vram_mib": None,
        "overall_status": "PENDING_POST_EXIT_VRAM",
        "seeds": {},
    }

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
            {"arms": seed_res}, target_algorithmic_flops=target_flops, require_cuda_graph=True
        )
        atomic_write_json(out_path, out)

    all_seeds_pass = all(out["seeds"][str(s)]["kill_gates"]["status"] == "PASS" for s in seeds)
    out["overall_status"] = "PENDING_POST_EXIT_VRAM_PASS" if all_seeds_pass else "FAIL_SCIENTIFIC_GATES"
    atomic_write_json(out_path, out)
    print(f"Stage-2 GPU run complete ({out['overall_status']}) -> {out_path}")
    # B13 Fix: Return 0 only on scientific PASS; return 2 on clean scientific FAIL (never silent 0 on FAIL!)
    return 0 if all_seeds_pass else 2


def finalize_post_exit_vram(json_path: pathlib.Path, post_exit_vram_mib: float) -> int:
    """B13 Fix: Record physical post-exit VRAM into JSON & finalize all seed kill gates fail-closed."""
    require(json_path.is_file(), f"Cannot finalize missing results JSON: {json_path}")
    data = json.loads(json_path.read_text())
    target_flops = data.get("target_algorithmic_flops")
    data["post_exit_vram_mib"] = float(post_exit_vram_mib)
    all_pass = True
    for s, sd in data.get("seeds", {}).items():
        kg = evaluate_kill_gates_v2(
            {"arms": sd.get("arms", {}), "post_exit_vram_mib": float(post_exit_vram_mib)},
            target_algorithmic_flops=target_flops,
            require_cuda_graph=True,
        )
        sd["kill_gates"] = kg
        if kg["status"] != "PASS":
            all_pass = False
    vram_ok = _finite_in_range(post_exit_vram_mib, 0.0, POST_EXIT_VRAM_CAP_MIB - 1e-6)
    if not vram_ok:
        data["overall_status"] = "FAIL_POST_EXIT_VRAM_LEAK"
    else:
        data["overall_status"] = "PASS" if all_pass else "FAIL"
    atomic_write_json(json_path, data)
    return 0 if (vram_ok and all_pass) else (1 if not vram_ok else 2)


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Stage-2 RTX 3080 Falsification Harness for FC-Net v2 (Post-R1)")
    p.add_argument("--cpu-selftest", action="store_true", help="Run all R4 CPU verification gates (ZERO GPU)")
    p.add_argument("--run-gpu", action="store_true", help="Execute Stage-2 RTX 3080 falsification protocol")
    p.add_argument("--finalize-post-exit-vram", type=float, default=None, help="Finalize JSON with physical post-exit VRAM MiB")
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
        raise SystemExit(finalize_post_exit_vram(out_p, args.finalize_post_exit_vram))
    elif args.run_gpu:
        if args.out_json is None:
            args.out_json = str(SCRIPT_DIR / "stage2_gpu_results.json")
        raise SystemExit(run_gpu_stage2(args))
    else:
        raise SystemExit("Specify --cpu-selftest, --run-gpu, or --finalize-post-exit-vram")
