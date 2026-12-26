#!/usr/bin/env python3
"""Stage-1 RTX 3080 Training & Falsification Harness for FC-Net v1 (LPI-370 Post-Audit).

Resolves ALL 12 pre-GPU blockers (B1–B12) + non-blocking hardening:
  - B1: Explicit BF16 autocast CPU unit test + FP32 UT recurrence autocast-disabled.
  - B2: Microbatched evaluation (eval_batch_size=8) keeping eval VRAM < 1 GiB (<= 6 GiB cap).
  - B3: Explicit BCE-only gradient test proving nonzero clock gradients independent of anchor CE.
  - B4: Strictly causal valid-only running EMA surprise supervision + explicit causality unit test.
  - B5: Explicit Llama cached-prefill (fresh & chunked) 0.0 future-leak unit test.
  - B6: Separate synchronized train-only timer excluding eval; exact 140s snapshot; no silent fallback.
  - B7: Dual algorithmic + executed FLOP ledgers distinguishing K=1 vs K=4 and Qwen4 dense scores.
  - B8: Complete KG-V1-1 (equal-work AND equal-time) & KG-V1-6 (integrity + trained contraction/leak);
        rejects any missing gate or checkpoint.
  - B9: Evaluates K=8 on untouched FP32 checkpoint BEFORE non-destructive deepcopy BF16 benchmark.
  - B10: Scoped per-arm runner, zero allocated VRAM assertion, atomic JSON persistence after every arm.
  - B11: Vectorized O(1)-sync CertifiedBlockArchive + vectorized FCNetStream.prefill() + 2400s guard.
  - B12: Repeated complete 128-byte decode-window throughput medians + sparse-vs-dense quality check.
  - Extras: EIM-1 slow-clock slack diagnostic JSON, PTE {-3,1,2} vs {-2,-1,3} enclosure separation test,
        Qwen4Mini T=80 (>budget=64) prefix/tie check, and genuinely extrapolating state/arithmetic strata.

Strict H4, offline-only (HF_HUB_OFFLINE=1), zero bare asserts (R4-safe under -O & -W error).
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

from architecture import (  # noqa: E402
    CertifiedBlockArchive,
    FCNet,
    FCNetConfig,
    FCNetStream,
    LlamaRoPE,
    LlamaStream,
    Qwen4Mini,
    Qwen4MiniStream,
    _NoTF32,
    apply_householder,
    build_arm,
    causal_valid_surprise_targets,
    charged_train_macs_per_seq,
    count_params,
    eim1_slow_clock_slack_diagnostic,
    require,
)

WIKITEXT_DIR = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/"
    "snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1"
)
WIKITEXT_TRAIN_SHA = "e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7"
WIKITEXT_VAL_SHA = "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
CORE_ARMS = ["llama", "qwen4_mini", "fc_net", "fc_rigid", "fc_k1", "fc_static"]
IGNORE_INDEX = -100


def safe_max_finite(a: float, b: float) -> float:
    """NaN-safe max: NEVER conceals NaN/Inf via Python max(prev, NaN) == prev!"""
    if not (math.isfinite(a) and math.isfinite(b)):
        return float("nan")
    return a if a >= b else b


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def atomic_write_json(path: pathlib.Path, obj: dict[str, Any]) -> None:
    """B10 Fix: Atomic write (tmp -> fsync/replace) after every completed arm."""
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
# Anti-Cheat & Truly Extrapolating Synthetic Suite (1x=256 -> 4x=1024)
# ---------------------------------------------------------------------------


def _pad_and_mask(seq: list[int], mask_pos: set[int], length: int) -> tuple[list[int], list[int]]:
    require(len(seq) <= length + 1, f"seq too long: {len(seq)} > {length + 1}")
    padded = seq + [255] * (length + 1 - len(seq))
    inp = padded[:length]
    tgt = [padded[t + 1] if (t in mask_pos and t + 1 < len(seq)) else IGNORE_INDEX for t in range(length)]
    return inp, tgt


def gen_semantic_recall(rng: random.Random, length: int, fuzzy: bool) -> tuple[list[int], list[int]]:
    """Exact & 1-byte-fuzzy associative recall (fuzzy breaks exact byte-hash cheats!)."""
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
    """Non-blocking audit hardening: NO intermediate teacher-forced state resets!
    Emits final cumulative state only after an unbroken stream of (length - 2) bits,
    genuinely scaling difficulty 4x from length=256 to length=1024!
    """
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
    """Non-blocking audit hardening: Uncapped operand widths growing linearly with length (1x -> 4x!)."""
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
    inps, tgts = [], []
    n_lm = batch_size // 2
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
    """B2 Fix: Microbatched evaluation (eval_batch_size=8) yielding bit-identical metrics at <1 GiB VRAM!"""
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
            if isinstance(model, FCNet) and not model.cfg.static_compiler and s == 0 and eim1_slack is None:
                logits, _, tr = model(x, return_trace=True)
                rel_pos = torch.nonzero(tr["release"][0], as_tuple=False).squeeze(-1).tolist()
                eim1_slack = eim1_slow_clock_slack_diagnostic(rel_pos)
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


@torch.no_grad()
def benchmark_decode_b1(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
    prefill_len: int = 4096,
    decode_steps: int = 128,
    n_repeats: int = 5,
    certified_delta: float = 0.0,
) -> dict[str, Any]:
    """B11 + B12 Fix: Vectorized prefill + 5 repeated complete 128-byte decode windows from
    identical restored states (unbiased median window throughput incl. EVERY slow compiler release),
    split fast/release p99, plus sparse-vs-dense logit agreement validation!
    """
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    cont = prefix[prefill_len : prefill_len + decode_steps]
    if device.type == "cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)

    # 1. Fast vectorized prefill
    t0 = time.perf_counter()
    if arm.startswith("fc_"):
        require(isinstance(model, FCNet), "expected FCNet")
        base_stream = FCNetStream(model, certified_delta=certified_delta)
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

    # Warmup 16 steps on a throwaway clone
    warm = base_stream.clone()
    for tok in cont[: min(16, len(cont))]:
        warm.step(tok)
    if device.type == "cuda":
        torch.cuda.synchronize()
    del warm

    # 2. Time n_repeats complete decode_steps windows from identical restored state (B12 unbiased!)
    window_bps: list[float] = []
    fast_ms: list[float] = []
    rel_ms: list[float] = []
    all_ms: list[float] = []
    pruned_sum, total_blk_sum = 0, 0
    captured_logits: list[torch.Tensor] = []

    for rep in range(n_repeats):
        st = base_stream.clone()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw0 = time.perf_counter()
        for idx, tok in enumerate(cont):
            ts = time.perf_counter() if rep == 0 else 0.0
            out = st.step(tok)
            if isinstance(out, tuple):
                logits, fired = out
            else:
                logits, fired = out, False
            _ = int(logits.argmax().item())
            if rep == 0:
                if device.type == "cuda":
                    torch.cuda.synchronize()
                dt_ms = (time.perf_counter() - ts) * 1000.0
                all_ms.append(dt_ms)
                (rel_ms if fired else fast_ms).append(dt_ms)
                captured_logits.append(logits.detach().float().cpu())
                if isinstance(st, FCNetStream):
                    pruned_sum += st.archive.last_pruned_blocks
                    total_blk_sum += st.archive.last_total_blocks
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw_s = time.perf_counter() - tw0
        window_bps.append(len(cont) / max(1e-9, tw_s))
        del st

    # 3. Validate certified-sparse output quality against dense decode (B12 + NaN-safe guard!)
    sparse_max_logit_err = 0.0
    sparse_argmax_match = 1.0
    sparse_all_finite = all(bool(torch.isfinite(lg).all().item()) for lg in captured_logits)
    if isinstance(base_stream, FCNetStream) and certified_delta > 0.0:
        st_dense = base_stream.clone(certified_delta=0.0)
        matches = 0
        for idx, tok in enumerate(cont):
            d_logits, _ = st_dense.step(tok)
            d_f = d_logits.detach().float().cpu()
            c_f = captured_logits[idx]
            if not (bool(torch.isfinite(d_f).all().item()) and bool(torch.isfinite(c_f).all().item())):
                sparse_all_finite = False
                sparse_max_logit_err = float("nan")
            else:
                step_err = float((d_f - c_f).abs().max().item())
                sparse_max_logit_err = safe_max_finite(sparse_max_logit_err, step_err)
                if int(d_f.argmax().item()) == int(c_f.argmax().item()):
                    matches += 1
        sparse_argmax_match = (matches / max(1, len(cont))) if sparse_all_finite else 0.0
        del st_dense

    win_sorted = sorted(window_bps)
    all_sorted = sorted(all_ms)
    peak_mib = (torch.cuda.max_memory_allocated(device) / (1024 ** 2)) if device.type == "cuda" else 0.0
    eim1_decode_slack = (
        eim1_slow_clock_slack_diagnostic(base_stream.release_positions)
        if isinstance(base_stream, FCNetStream) and not base_stream.cfg.static_compiler
        else None
    )
    del base_stream
    return {
        "prefill_len": prefill_len,
        "prefill_s": prefill_s,
        "decode_steps": decode_steps,
        "n_repeats": n_repeats,
        "median_window_bytes_per_s": win_sorted[len(win_sorted) // 2],
        "window_bytes_per_s_all": window_bps,
        "step_p50_ms": all_sorted[len(all_sorted) // 2],
        "step_p99_ms": all_sorted[min(len(all_sorted) - 1, int(0.99 * len(all_sorted)))],
        "fast_step_p50_ms": (sorted(fast_ms)[len(fast_ms) // 2] if fast_ms else 0.0),
        "release_step_p50_ms": (sorted(rel_ms)[len(rel_ms) // 2] if rel_ms else 0.0),
        "peak_vram_mib": peak_mib,
        "certified_delta": certified_delta,
        "block_prune_ratio": pruned_sum / max(1, total_blk_sum),
        "sparse_vs_dense_max_logit_err": sparse_max_logit_err,
        "sparse_vs_dense_argmax_match": sparse_argmax_match,
        "sparse_all_finite": sparse_all_finite,
        "eim1_prefill_slack": eim1_decode_slack,
    }


def verify_trained_arm_integrity(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
) -> dict[str, Any]:
    """B8 + N1 Fix: Unified post-training KG-V1-6 integrity check across ALL 6 arms.

    Enforces:
      (1) 100% finite trained parameters across every tensor in the arm.
      (2) 0 dead parameter tensors & 100% finite gradients on a post-training validation probe.
      (3) Post-training causal leak check (exact 0.0 on fc_net/llama/static; <=1e-5 grouped FP32 on qwen4_mini).
      (4) For non-static FCNet: exact IEEE FP32 (TF32 disabled, N1!) W_orth orthogonality, q < 0.75,
          and empirical contraction ||Phi(Z)-Phi(Z')||_F <= 0.75 ||Z-Z'||_F + slack.
    """
    m_f = model.float()
    all_params_finite = all(bool(torch.isfinite(p).all().item()) for p in m_f.parameters())

    # (2) Post-training tensor-activity gradient probe (restores zero_grad cleanly!)
    m_f.train()
    m_f.zero_grad(set_to_none=True)
    probe_seq = list(raw_val[:65])
    # Repeat a slice to ensure retrieval + clock + all experts are exercised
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

    # (3) & (4) Strict IEEE FP32 (TF32 disabled, N1!) causal leak & FCNet contraction checks
    with torch.no_grad(), _NoTF32():
        gen = torch.Generator(device=device).manual_seed(370)
        x_c = torch.randint(0, 256, (2, 24), generator=gen, device=device)
        la, _ = m_f(x_c)
        x_mut = x_c.clone()
        x_mut[:, 11:] = (x_mut[:, 11:] + 17) % 256
        lb, _ = m_f(x_mut)
        leak = float((la[:, :11] - lb[:, :11]).abs().max().item())
        leak_tol = 1e-5 if arm == "qwen4_mini" else 0.0
        leak_ok = leak <= leak_tol

        contraction_ok = True
        orth_err = 0.0
        q_bound = 0.0
        lhs, rhs = 0.0, 0.0
        if isinstance(m_f, FCNet) and not m_f.cfg.static_compiler:
            D = m_f.cfg.d_model
            I_d = torch.eye(D, dtype=torch.float32, device=device)
            u1_f, u2_f = m_f.u1.detach().float(), m_f.u2.detach().float()
            W_orth = apply_householder(apply_householder(I_d, u1_f), u2_f)
            orth_err = float((W_orth.T @ W_orth - I_d).abs().max().item())
            q_bound = float((0.75 * torch.sigmoid(m_f.g.detach().float())).max().item())
            a = torch.randn(4, m_f.cfg.n_views, D, generator=gen, device=device, dtype=torch.float32)
            z1 = torch.randn(4, m_f.cfg.n_views, D, generator=gen, device=device, dtype=torch.float32)
            z2 = torch.randn(4, m_f.cfg.n_views, D, generator=gen, device=device, dtype=torch.float32)
            p1 = m_f.equilibrium_update(a, z1)
            p2 = m_f.equilibrium_update(a, z2)
            lhs = float((p1 - p2).norm().item())
            rhs = 0.75 * float((z1 - z2).norm().item()) + 1e-5 * max(1.0, float(z1.norm().item()), float(z2.norm().item()))
            contraction_ok = (lhs <= rhs) and (q_bound < 0.75) and (orth_err < 1e-5)

    passed = all_params_finite and all_grads_finite and (len(dead_tensors) == 0) and leak_ok and contraction_ok
    return {
        "arm": arm,
        "all_params_finite": all_params_finite,
        "all_probe_grads_finite": all_grads_finite,
        "dead_tensors": dead_tensors,
        "trained_causal_leak": leak,
        "leak_ok": leak_ok,
        "orth_err_fp32": orth_err,
        "q_bound": q_bound,
        "lip_lhs": lhs,
        "lip_rhs": rhs,
        "contraction_ok": contraction_ok,
        "pass": passed,
    }


def evaluate_kill_gates(summary: dict[str, Any]) -> dict[str, Any]:
    """B8 + B12 Fix: Complete, fail-closed preregistered kill gates KG-V1-1..6 (rejects any missing gate!)."""
    arms = summary.get("arms", {})
    required_arms = ("fc_net", "llama", "qwen4_mini", "fc_rigid", "fc_k1", "fc_static")
    if not all(k in arms for k in required_arms):
        return {"status": "FAIL_MISSING_ARMS", "present": sorted(arms.keys()), "gates": {}}

    def _pair_win(fc_e: dict | None, ll_e: dict | None, qw_e: dict | None) -> bool:
        if fc_e is None or ll_e is None or qw_e is None:
            return False
        lm_ll = ll_e["lm_nats_256"] - fc_e["lm_nats_256"]
        lm_qw = qw_e["lm_nats_256"] - fc_e["lm_nats_256"]
        mc_ll = fc_e["macro_acc_1024"] - ll_e["macro_acc_1024"]
        mc_qw = fc_e["macro_acc_1024"] - qw_e["macro_acc_1024"]
        return bool(
            ((lm_ll >= 0.05 and lm_qw >= 0.05) and (mc_ll >= -0.02 and mc_qw >= -0.02))
            or ((mc_ll >= 0.10 and mc_qw >= 0.10) and (lm_ll >= -0.02 and lm_qw >= -0.02))
        )

    fc_w, ll_w, qw_w = arms["fc_net"].get("equal_work_eval"), arms["llama"].get("equal_work_eval"), arms["qwen4_mini"].get("equal_work_eval")
    fc_t, ll_t, qw_t = arms["fc_net"].get("equal_time_eval"), arms["llama"].get("equal_time_eval"), arms["qwen4_mini"].get("equal_time_eval")

    gates: dict[str, bool] = {}
    # KG-V1-1: MUST win at BOTH equal-work AND equal-time (B8 fix)!
    gates["KG_V1_1_core_quality"] = _pair_win(fc_w, ll_w, qw_w) and _pair_win(fc_t, ll_t, qw_t)

    fr_w = arms["fc_rigid"].get("equal_work_eval")
    gates["KG_V1_2_learned_clock"] = bool(
        fc_w is not None and fr_w is not None and (
            (fr_w["lm_nats_256"] - fc_w["lm_nats_256"] >= 0.015) or (fc_w["macro_acc_1024"] - fr_w["macro_acc_1024"] >= 0.02)
        )
    )

    fk_w = arms["fc_k1"].get("equal_work_eval")
    k8 = arms["fc_net"].get("k8_eval")
    gates["KG_V1_3_equilibrium_loop"] = bool(
        fc_w is not None and fk_w is not None and k8 is not None
        and ((fk_w["lm_nats_256"] - fc_w["lm_nats_256"] >= 0.01) or (fc_w["macro_acc_1024"] - fk_w["macro_acc_1024"] >= 0.02))
        and math.isfinite(k8["lm_nats_256"]) and math.isfinite(k8["macro_acc_1024"])
        and (k8["lm_nats_256"] <= fc_w["lm_nats_256"] + 0.01)
        and (k8["macro_acc_1024"] >= fc_w["macro_acc_1024"] - 0.02)
    )

    fs_w = arms["fc_static"].get("equal_work_eval")
    gates["KG_V1_4_dynamic_compiler"] = bool(
        fc_w is not None and fs_w is not None and (
            (fs_w["lm_nats_256"] - fc_w["lm_nats_256"] >= 0.02) or (fc_w["macro_acc_1024"] - fs_w["macro_acc_1024"] >= 0.05)
        )
    )

    # KG-V1-5 (B12 + N3 + N4 + All-6-arm VRAM Fix): 100% fail-closed across ALL 6 arms!
    b_fc_sp = arms["fc_net"].get("decode_4k_sparse")
    b_fc_ex = arms["fc_net"].get("decode_4k_exact")
    b_ll = arms["llama"].get("decode_4k_exact")
    b_qw = arms["qwen4_mini"].get("decode_4k_exact")
    all_arms_vram_ok = all(
        max(
            float(arms[a].get("peak_train_vram_mib", float("inf"))),
            float(arms[a].get("peak_eval_vram_mib", float("inf"))),
            float(arms[a].get("peak_decode_vram_mib", float("inf"))),
            float((arms[a].get("decode_4k_exact") or {}).get("peak_vram_mib", float("inf"))),
            float((arms[a].get("decode_4k_sparse") or {"peak_vram_mib": 0.0}).get("peak_vram_mib", float("inf"))),
        ) <= 6144.0
        for a in required_arms
    )
    sparse_fields_ok = (
        isinstance(b_fc_sp, dict)
        and isinstance(b_fc_ex, dict)
        and bool(b_fc_sp.get("sparse_all_finite", False))
        and "sparse_vs_dense_argmax_match" in b_fc_sp
        and "sparse_vs_dense_max_logit_err" in b_fc_sp
        and math.isfinite(float(b_fc_sp["sparse_vs_dense_max_logit_err"]))
        and math.isfinite(float(b_fc_sp["sparse_vs_dense_argmax_match"]))
        and float(b_fc_sp["sparse_vs_dense_argmax_match"]) >= 0.99
    )
    gates["KG_V1_5_speed_and_vram"] = bool(
        sparse_fields_ok
        and all_arms_vram_ok
        and isinstance(b_ll, dict)
        and isinstance(b_qw, dict)
        and (b_fc_sp["median_window_bytes_per_s"] >= 1.8 * max(b_ll["median_window_bytes_per_s"], b_qw["median_window_bytes_per_s"]))
        and (b_fc_sp["peak_vram_mib"] <= max(b_ll["peak_vram_mib"], b_qw["peak_vram_mib"]) + 1e-3)
    )

    # KG-V1-6 (B8 Fix): Explicit trained parameter-integrity, tensor activity, contraction & leak across ALL 6 arms!
    all_integrity_ok = all(
        bool(arms[a].get("train_integrity_ok", False))
        and bool((arms[a].get("integrity") or {}).get("pass", False))
        for a in required_arms
    )
    gates["KG_V1_6_integrity_and_contraction"] = all_integrity_ok

    require(len(gates) == 6, "Expected all 6 kill gates")
    return {"status": "PASS" if all(gates.values()) else "FAIL", "gates": gates}


# ---------------------------------------------------------------------------
# Complete Post-Audit R4 CPU Self-Test Suite (--cpu-selftest, ZERO GPU!)
# ---------------------------------------------------------------------------


def run_cpu_selftest(out_json: pathlib.Path | None = None) -> dict[str, Any]:
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'Set CUDA_VISIBLE_DEVICES="" for CPU selftest')
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    device = torch.device("cpu")
    report: dict[str, Any] = {"mode": "cpu_selftest_post_audit"}

    # --- Gate 1: Parameter parity (<=1% delta) + Dual FLOP ledger check (B7) ---
    param_counts = {arm: count_params(build_arm(arm)) for arm in CORE_ARMS + ["fc_random"]}
    ref_p = param_counts["llama"]
    max_pct_delta = max(abs(c - ref_p) / ref_p for c in param_counts.values())
    require(max_pct_delta <= 0.01, f"Parameter parity violated: {max_pct_delta:.4%}")
    macs_fc4_alg = charged_train_macs_per_seq("fc_net", 256, executed=False)
    macs_fc4_exec = charged_train_macs_per_seq("fc_net", 256, executed=True)
    macs_fc1 = charged_train_macs_per_seq("fc_k1", 256, executed=False)
    macs_fc4_early = charged_train_macs_per_seq("fc_net", 256, actual_releases=64, release_prefix_sum=sum(4 * m + 2 for m in range(64)), executed=False)
    macs_qw_alg = charged_train_macs_per_seq("qwen4_mini", 256, executed=False)
    macs_qw_exec = charged_train_macs_per_seq("qwen4_mini", 256, executed=True)
    # Exact B7 checks: FC dense fast attn (6,316,032 vs 3,158,016), HD chunk matmuls (+1,572,864),
    # Qwen GDN 3*8*16^2=6,144/tok/layer (fixing 4,718,592 excess) & Qwen idx (1,572,864 vs 780,288)
    require(256 * 257 * 96 == 6316032 and (256 * 257 // 2) * 96 == 3158016, "B7 FC fast attn constants")
    require(3 * 8 * 4 * 32 * 32 * 16 == 1572864, "B7 HD chunk matmul constant")
    require(3 * 8 * 16 * 16 == 6144 and 3 * 256 * (12288 - 6144) == 4718592, "B7 Qwen GDN state constant")
    require(96 * 256 * (256 // 4) == 1572864 and 96 * sum(i // 4 for i in range(1, 257)) == 780288, "B7 Qwen indexer constants")
    require(macs_fc4_exec > macs_fc4_alg > macs_fc1 and macs_fc4_alg > macs_fc4_early and macs_qw_exec > macs_qw_alg, "B7 dual FLOP ledger check failed")
    report["gate1_param_and_flops"] = {
        "counts": param_counts,
        "max_rel_delta": max_pct_delta,
        "macs_fc_net_alg": macs_fc4_alg,
        "macs_fc_net_exec": macs_fc4_exec,
        "macs_fc_net_early_rel": macs_fc4_early,
        "macs_fc_k1_alg": macs_fc1,
        "macs_qwen4_alg": macs_qw_alg,
        "macs_qwen4_exec": macs_qw_exec,
        "fc_fast_attn_alg_256": 3158016,
        "fc_fast_attn_exec_256": 6316032,
        "fc_hd_chunk_exec_256": 1572864,
        "qwen4_idx_alg_256": 780288,
        "qwen4_idx_exec_256": 1572864,
        "pass": True,
    }
    print(f"[Gate 1 PASS] Param parity max_rel_delta={max_pct_delta:.5%} | B7 MACs: fc_exec={macs_fc4_exec:,}>fc_alg={macs_fc4_alg:,}>fc1={macs_fc1:,}, qw_exec={macs_qw_exec:,}")

    # --- Gate 2: Exact 0.0 FP64 causal leak, prefix trunc, stream parity, FCNetStream.prefill(), Qwen4 T=80 ---
    seq_bytes = list(b"The quick brown fox jumps over 123 lazy dogs!\n\t\x00\xff")
    x_test = torch.tensor([seq_bytes[:27], seq_bytes[::-1][:27]], dtype=torch.long)
    stream_checks: dict[str, Any] = {}
    for arm, scls in [
        ("fc_net", FCNetStream),
        ("fc_rigid", FCNetStream),
        ("fc_k1", FCNetStream),
        ("fc_static", FCNetStream),
        ("llama", LlamaStream),
        ("qwen4_mini", Qwen4MiniStream),
    ]:
        torch.manual_seed(370)
        m = build_arm(arm).double().eval()
        with torch.no_grad():
            par_logits, _ = m(x_test)
            max_leak = 0.0
            for cut in (1, 3, 4, 7, 11, 16, 23):
                alt = x_test.clone()
                alt[:, cut:] = (alt[:, cut:] + 13) % 256
                alt_logits, _ = m(alt)
                max_leak = max(max_leak, float((par_logits[:, :cut] - alt_logits[:, :cut]).abs().max().item()))
            max_trunc = 0.0
            for cut in (1, 2, 3, 4, 5, 11, 17, 26):
                tr_logits, _ = m(x_test[:, :cut])
                max_trunc = max(max_trunc, float((par_logits[:, :cut] - tr_logits).abs().max().item()))
            max_stream = 0.0
            for bi in range(x_test.shape[0]):
                st = scls(m)
                inc = []
                for tok in x_test[bi].tolist():
                    out = st.step(tok)
                    inc.append(out[0] if isinstance(out, tuple) else out)
                max_stream = max(max_stream, float((par_logits[bi] - torch.stack(inc, dim=0)).abs().max().item()))
            prefill_err = 0.0
            if arm == "fc_net":
                # Verify vectorized FCNetStream.prefill() + continuation step() matches exact parallel!
                st_pf = FCNetStream(m, certified_delta=0.0)
                pf_last = st_pf.prefill(x_test[0, :19].tolist())
                prefill_err = max(prefill_err, float((pf_last - par_logits[0, 18]).abs().max().item()))
                for pos in range(19, 27):
                    l_pos, _ = st_pf.step(int(x_test[0, pos].item()))
                    prefill_err = max(prefill_err, float((l_pos - par_logits[0, pos]).abs().max().item()))
                require(prefill_err < 1e-11, f"FCNetStream.prefill mismatch: {prefill_err}")
        require(max_leak == 0.0, f"{arm} causal leak={max_leak}")
        require(max_trunc < 1e-11, f"{arm} prefix truncation error={max_trunc}")
        require(max_stream < 1e-11, f"{arm} parallel-vs-stream error={max_stream}")
        stream_checks[arm] = {"leak": max_leak, "trunc": max_trunc, "stream": max_stream, "prefill_err": prefill_err}

    # Test Qwen4Mini deterministic top-k tie-breaking beyond budget=64 (T=80)
    torch.manual_seed(379)
    m_q80 = build_arm("qwen4_mini").double().eval()
    x_q80 = torch.randint(0, 256, (1, 80))
    with torch.no_grad():
        lq_full, _ = m_q80(x_q80)
        lq_tr, _ = m_q80(x_q80[:, :70])
        q80_trunc = float((lq_full[:, :70] - lq_tr).abs().max().item())
    require(q80_trunc < 1e-11, f"Qwen4Mini T=80 (>budget=64) prefix drift: {q80_trunc}")
    report["gate2_causality_and_stream"] = {"arms": stream_checks, "qwen4_t80_trunc": q80_trunc, "pass": True}
    print(
        f"[Gate 2 PASS] FP64 fc_net leak=0.0 trunc={stream_checks['fc_net']['trunc']:.3e} "
        f"stream={stream_checks['fc_net']['stream']:.3e} prefill={stream_checks['fc_net']['prefill_err']:.3e} "
        f"| qwen4_T80={q80_trunc:.3e}"
    )

    # --- Gate 2B: CertifiedBlockArchive (vectorized B11) + PTE {-3,1,2} vs {-2,-1,3} separation test! ---
    torch.manual_seed(371)
    dk, dv, n_toks, bsz = 32, 64, 256, 16
    k_null = F.normalize(torch.randn(dk, dtype=torch.float64), dim=-1)
    v_null = torch.randn(dv, dtype=torch.float64)
    arch = CertifiedBlockArchive(k_null, v_null, block_size=bsz)
    keys_list = []
    for _ in range(n_toks // bsz):
        center = F.normalize(torch.randn(dk, dtype=torch.float64), dim=-1)
        for _ in range(bsz):
            k_i = F.normalize(center + 0.04 * torch.randn(dk, dtype=torch.float64), dim=-1)
            v_i = torch.randn(dv, dtype=torch.float64) * 0.5
            arch.push(k_i, v_i)
            keys_list.append(k_i)
    q_cert = F.normalize(torch.stack([keys_list[17], keys_list[140], keys_list[233], torch.randn(dk, dtype=torch.float64)]), dim=-1) * 16.0
    ub = arch.block_upper_bounds(q_cert)
    violations = 0
    for j, kb in enumerate(arch.k_blocks):
        exact_max = (q_cert @ kb.T).amax(dim=-1)
        if bool((ub[:, j] < exact_max).any().item()):
            violations += 1
    require(violations == 0, f"CertifiedBlockArchive upper-bound violations: {violations}")
    y_dense = arch.query(q_cert, delta=0.0)
    delta_tol = 1e-3
    y_keep = arch.query(q_cert, delta=delta_tol, min_keep_blocks=2)
    err_keep = float((y_dense - y_keep).norm(dim=-1).max().item())
    cert_bound = arch.certified_error_bound(delta_tol, out_dtype=torch.float64)
    require(err_keep <= cert_bound and arch.last_pruned_blocks > 0, (err_keep, cert_bound, arch.last_pruned_blocks))

    # N2 Check: Verify outward-rounded BF16 output certificate holds on FP32 archive -> BF16 output!
    arch_f32 = CertifiedBlockArchive(k_null.float(), v_null.float(), block_size=bsz)
    arch_f32.push_batch(torch.cat(arch.k_blocks, dim=0).float(), torch.cat(arch.v_blocks, dim=0).float())
    q_bf16 = q_cert.to(torch.bfloat16)
    y_dense_f32 = arch_f32.query(q_bf16.float(), delta=0.0)
    y_keep_bf16 = arch_f32.query(q_bf16, delta=delta_tol, min_keep_blocks=2)
    err_bf16 = float((y_dense_f32 - y_keep_bf16.float()).norm(dim=-1).max().item())
    cert_bound_bf16 = arch_f32.certified_error_bound(delta_tol, out_dtype=torch.bfloat16)
    require(err_bf16 <= cert_bound_bf16, f"N2 BF16 certificate violated: {err_bf16} > {cert_bound_bf16}")

    # PTE {-3, 1, 2} vs {-2, -1, 3} enclosure separation unit test (coherence-llm T4 x EIM-1 R2 convergence!)
    pte_a = torch.tensor([-3.0, 1.0, 2.0], dtype=torch.float64)
    pte_b = torch.tensor([-2.0, -1.0, 3.0], dtype=torch.float64)
    require(
        float(pte_a.sum()) == float(pte_b.sum()) == 0.0
        and float((pte_a ** 2).sum()) == float((pte_b ** 2).sum()) == 14.0
        and float((pte_a ** 3).sum()) == -18.0 and float((pte_b ** 3).sum()) == 18.0,
        "PTE moment invariant check failed",
    )
    pte_arch = CertifiedBlockArchive(torch.zeros(1, dtype=torch.float64), torch.zeros(1, dtype=torch.float64), block_size=3)
    for kv_val in pte_a.tolist():
        pte_arch.push(torch.tensor([kv_val], dtype=torch.float64), torch.tensor([1.0], dtype=torch.float64))
    for kv_val in pte_b.tolist():
        pte_arch.push(torch.tensor([kv_val], dtype=torch.float64), torch.tensor([-1.0], dtype=torch.float64))
    q_pos1 = torch.tensor([[1.0]], dtype=torch.float64)
    pte_ub = pte_arch.block_upper_bounds(q_pos1)[0]  # (2,)
    # Exact box upper bounds separate the two moment-identical PTE blocks: max(pte_a)=2 < max(pte_b)=3!
    require(float(pte_ub[1] - pte_ub[0]) > 0.99, f"PTE enclosure separation failed: {pte_ub.tolist()}")
    pte_y_dense = pte_arch.query(torch.tensor([[8.0]], dtype=torch.float64), delta=0.0)
    pte_y_sparse = pte_arch.query(torch.tensor([[8.0]], dtype=torch.float64), delta=1e-2, min_keep_blocks=1)
    pte_err = float((pte_y_dense - pte_y_sparse).abs().max().item())
    require(pte_err <= 2.0 * pte_arch.v_max * 1e-2 + 1e-12 and pte_arch.last_pruned_blocks == 1, (pte_err, pte_arch.last_pruned_blocks))
    # N2 Adversarial Witness #1 (FP32 absorption): dk=32, q=(1,1,0..), k=(4096, 2^-12, 0..)!
    adv_arch = CertifiedBlockArchive(torch.zeros(32, dtype=torch.float32), torch.zeros(4, dtype=torch.float32), block_size=16)
    k_adv = torch.zeros(32, dtype=torch.float32); k_adv[0] = 4096.0; k_adv[1] = 2.0 ** -12
    v_adv = torch.ones(4, dtype=torch.float32)
    for _ in range(16):
        adv_arch.push(k_adv, v_adv)
    q_adv = torch.zeros(1, 32, dtype=torch.float32); q_adv[0, 0] = 1.0; q_adv[0, 1] = 1.0
    ub_adv = float(adv_arch.block_upper_bounds(q_adv)[0, 0].item())
    exact_real_dot = 4096.0 + (2.0 ** -12)
    require(ub_adv >= exact_real_dot, f"N2 FP32 absorption witness FAILED: ub={ub_adv!r} < exact={exact_real_dot!r}")

    # N2 Adversarial Witness #2 (2^30 vs 2^30-16 FP32 score-tie counterexample!):
    # 4 retained 16-tok blocks with k=(2^30, 0), v=0 + 1 dropped block with k=(2^30, -16), v=1, q=(1, 1), null=(0,0)
    tie_arch = CertifiedBlockArchive(torch.zeros(2, dtype=torch.float32), torch.zeros(1, dtype=torch.float32), block_size=16)
    k_hi = torch.tensor([float(2 ** 30), 0.0], dtype=torch.float32)
    k_lo = torch.tensor([float(2 ** 30), -16.0], dtype=torch.float32)
    v_zero = torch.zeros(1, dtype=torch.float32)
    v_one = torch.ones(1, dtype=torch.float32)
    for _ in range(4 * 16):
        tie_arch.push(k_hi, v_zero)
    for _ in range(16):
        tie_arch.push(k_lo, v_one)
    q_tie_bf16 = torch.tensor([[1.0, 1.0]], dtype=torch.bfloat16)
    y_tie_dense = tie_arch.query(q_tie_bf16.float(), delta=0.0)
    y_tie_sparse_bf16 = tie_arch.query(q_tie_bf16, delta=1e-3, min_keep_blocks=4)
    tie_err = float((y_tie_dense - y_tie_sparse_bf16.float()).norm(dim=-1).max().item())
    tie_bound = tie_arch.certified_error_bound(1e-3, out_dtype=torch.bfloat16)
    require(tie_err <= tie_bound and tie_arch.last_pruned_blocks == 1, f"N2 2^30 score-tie witness FAILED: err={tie_err} > {tie_bound}")

    # N2 Adversarial Witness #3 (BF16 subnormal underflow V = 2^-133!):
    # 32 tokens of v=V and 33 tokens of v=0 -> dense FP32 is (32/65)*V, BF16 rounds to 0 -> error > 0.39*V!
    v_sub = 2.0 ** -133
    sub_arch = CertifiedBlockArchive(torch.zeros(2, dtype=torch.float32), torch.zeros(1, dtype=torch.float32), block_size=16)
    k_same = torch.tensor([1.0, 0.0], dtype=torch.float32)
    for _ in range(32):
        sub_arch.push(k_same, torch.tensor([v_sub], dtype=torch.float32))
    for _ in range(32):
        sub_arch.push(k_same, torch.zeros(1, dtype=torch.float32))
    q_sub_bf16 = torch.tensor([[0.0, 0.0]], dtype=torch.bfloat16)
    y_sub_dense = sub_arch.query(q_sub_bf16.float(), delta=0.0)
    y_sub_bf16 = sub_arch.query(q_sub_bf16, delta=1e-3, min_keep_blocks=2)
    sub_err = float((y_sub_dense.double() - y_sub_bf16.double()).norm(dim=-1).max().item())
    sub_bound = sub_arch.certified_error_bound(1e-3, out_dtype=torch.bfloat16)
    require(sub_arch.v_max == v_sub and sub_err <= sub_bound, f"N2 BF16 subnormal witness FAILED: v_max={sub_arch.v_max}, err={sub_err} > {sub_bound}")

    report["gate2b_certified_and_pte"] = {
        "violations": violations,
        "err_keep": err_keep,
        "cert_bound": cert_bound,
        "err_bf16": err_bf16,
        "cert_bound_bf16": cert_bound_bf16,
        "adv_n2_ub": ub_adv,
        "adv_n2_exact": exact_real_dot,
        "adv_n2_tie2p30_err": tie_err,
        "adv_n2_tie2p30_bound": tie_bound,
        "adv_n2_subnormal_err": sub_err,
        "adv_n2_subnormal_bound": sub_bound,
        "pruned_blocks": arch.last_pruned_blocks,
        "total_blocks": arch.last_total_blocks,
        "pte_ub_block0": float(pte_ub[0]),
        "pte_ub_block1": float(pte_ub[1]),
        "pte_pruned": pte_arch.last_pruned_blocks,
        "pte_err": pte_err,
        "pass": True,
    }
    print(
        f"[Gate 2B PASS] CertifiedArchive violations=0 fp64={err_keep:.3e}<={cert_bound:.3e} bf16={err_bf16:.3e}<={cert_bound_bf16:.3e} "
        f"N2_adv={ub_adv:.10f}>={exact_real_dot:.10f} N2_2p30={tie_err:.3e}<={tie_bound:.3e} N2_sub={sub_err:.3e}<={sub_bound:.3e} | PTE ub=[{float(pte_ub[0]):.2f},{float(pte_ub[1]):.2f}]"
    )

    # --- Gate 2C: Explicit Blocker Verification Tests (B1, B3, B4, B5, B9, B10) ---
    # B1: BF16 autocast forward + backward across fc_net, llama, qwen4_mini (zero dtype error!)
    x_amp = torch.randint(0, 256, (2, 32))
    y_amp = torch.randint(0, 256, (2, 32))
    for arm in ("fc_net", "llama", "qwen4_mini"):
        torch.manual_seed(380)
        m_amp = build_arm(arm).float()
        with torch.amp.autocast(device_type="cpu", dtype=torch.bfloat16):
            lg, ax = m_amp(x_amp, targets=y_amp)
            ls = F.cross_entropy(lg.reshape(-1, 256).float(), y_amp.reshape(-1)) + ax
        require(bool(torch.isfinite(ls).item()), f"B1 BF16 autocast non-finite loss on {arm}")
        ls.backward()
        require(all(p.grad is not None and bool(torch.isfinite(p.grad).all().item()) for p in m_amp.parameters()), f"B1 autocast grad fail on {arm}")

    # B3: Nonzero clock BCE-ONLY gradient (completely independent of main CE / anchor path!)
    torch.manual_seed(381)
    m_b3 = build_arm("fc_net").double()
    x_b3 = torch.randint(0, 256, (2, 24))
    y_b3 = torch.randint(0, 256, (2, 24))
    _, aux_b3 = m_b3(x_b3, targets=y_b3)
    aux_b3.backward()
    g_clk_w = float(m_b3.clk_weight.grad.norm().item())
    g_clk_b = float(m_b3.clk_bias.grad.abs().item())
    require(g_clk_w > 1e-6 and g_clk_b > 1e-6, f"B3 disconnected clock BCE grad: w={g_clk_w}, b={g_clk_b}")

    # B4: Strictly causal valid-only surprise targets (0.0 future leak & 0.0 ignored-target contamination!)
    ce_a = torch.tensor([[1.0, 2.0, 0.5, 4.0, 3.0, 6.0, 0.2, 5.0]], dtype=torch.float64)
    va = torch.tensor([[True, False, True, True, True, False, True, True]])
    st_a = causal_valid_surprise_targets(ce_a, va, vocab_size=256)
    ce_fut = ce_a.clone(); ce_fut[:, 4:] = 99.0
    st_fut = causal_valid_surprise_targets(ce_fut, va, vocab_size=256)
    require(torch.equal(st_a[:, :4], st_fut[:, :4]), "B4 future contamination in surprise target")
    ce_ign = ce_a.clone(); ce_ign[0, 1] = 1e6  # ignored slot must have ZERO effect!
    st_ign = causal_valid_surprise_targets(ce_ign, va, vocab_size=256)
    require(torch.equal(st_a[:, 2:], st_ign[:, 2:]), "B4 ignored-target contamination in surprise target")

    # B5: Llama cached prefill 0.0 future-token leak (fresh cached prefill + chunked continuation!)
    torch.manual_seed(382)
    m_ll = build_arm("llama").double().eval()
    x_ll = torch.randint(0, 256, (1, 24))
    x_ll_mut = x_ll.clone(); x_ll_mut[:, 12:] = (x_ll_mut[:, 12:] + 11) % 256
    with torch.no_grad():
        c1 = [[None, None] for _ in range(m_ll.cfg.n_layers)]
        c2 = [[None, None] for _ in range(m_ll.cfg.n_layers)]
        l_pf1, _ = m_ll(x_ll, kv_caches=c1, offset=0)
        l_pf2, _ = m_ll(x_ll_mut, kv_caches=c2, offset=0)
        ll_pf_leak = float((l_pf1[:, :12] - l_pf2[:, :12]).abs().max().item())
        # Chunked continuation (12 + 12) must match uncached 24!
        c3 = [[None, None] for _ in range(m_ll.cfg.n_layers)]
        l_c1, _ = m_ll(x_ll[:, :12], kv_caches=c3, offset=0)
        l_c2, _ = m_ll(x_ll[:, 12:], kv_caches=c3, offset=12)
        l_unc, _ = m_ll(x_ll)
        ll_chunk_err = float((torch.cat((l_c1, l_c2), dim=1) - l_unc).abs().max().item())
    require(ll_pf_leak == 0.0 and ll_chunk_err < 1e-13, f"B5 Llama cached prefill leak={ll_pf_leak}, chunk_err={ll_chunk_err}")

    # B9: Non-destructive BF16 copy leaves FP32 checkpoint bit-for-bit intact
    torch.manual_seed(383)
    m_b9 = build_arm("fc_net").float()
    snap_before = [p.detach().clone() for p in m_b9.parameters()]
    m_b9_bf16 = copy.deepcopy(m_b9).to(torch.bfloat16)
    max_b9_drift = max(float((a - b).abs().max().item()) for a, b in zip(snap_before, m_b9.parameters()))
    require(max_b9_drift == 0.0 and m_b9_bf16.embed.weight.dtype == torch.bfloat16, f"B9 FP32 drift={max_b9_drift}")
    del m_b9_bf16, snap_before

    # B10: Scoped teardown releases weakref cleanly
    def _make_and_drop() -> weakref.ref:
        tmp_m = build_arm("fc_net").float()
        return weakref.ref(tmp_m)
    wref = _make_and_drop()
    gc.collect()
    require(wref() is None, "B10 teardown failed to release model reference")

    report["gate2c_blocker_unit_tests"] = {
        "B1_bf16_autocast": True,
        "B3_clock_bce_grad_w": g_clk_w,
        "B3_clock_bce_grad_b": g_clk_b,
        "B4_causal_valid_only_surprise": True,
        "B5_llama_cached_prefill_leak": ll_pf_leak,
        "B5_llama_chunked_err": ll_chunk_err,
        "B9_nondestructive_bf16_drift": max_b9_drift,
        "B10_clean_weakref_teardown": True,
        "pass": True,
    }
    print(
        f"[Gate 2C PASS] B1(BF16-AMP)=OK B3(clk_bce_w={g_clk_w:.3e},b={g_clk_b:.3e}) B4(causal_ema)=OK "
        f"B5(llama_pf_leak=0.0,chunk={ll_chunk_err:.2e}) B9(fp32_drift=0.0) B10(teardown)=OK"
    )

    # --- Gate 3: Healthy gradient flow through ALL parameters + streaming autograd parity ---
    grad_summary: dict[str, Any] = {}
    for arm in ("fc_net", "llama", "qwen4_mini"):
        torch.manual_seed(372)
        m = build_arm(arm).double()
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
        require(len(dead) == 0, f"Dead parameter tensors in {arm}: {dead}")
        grad_summary[arm] = {"n_tensors": len(rms_vals), "min_rms": min(rms_vals), "max_rms": max(rms_vals), "dead": dead}

    torch.manual_seed(373)
    m_ag = FCNet(FCNetConfig(d_model=32, n_fast_rows=16, n_views=8, compiler_hidden=48, hd_heads=2, hd_head_dim=8, ep_k_dim=8, ep_v_dim=16)).double()
    seq_ag = torch.tensor([1, 5, 9, 13, 17, 21, 1, 5, 9, 13, 25, 29, 33], dtype=torch.long)
    w_ag = torch.randn(len(seq_ag), 256, dtype=torch.float64)
    params = tuple(m_ag.parameters())
    par_l, _ = m_ag(seq_ag.unsqueeze(0))
    g_par = torch.autograd.grad((par_l[0] * w_ag).sum(), params)
    st_ag = FCNetStream(m_ag, certified_delta=0.0)
    inc_l = torch.stack([st_ag.step(c)[0] for c in seq_ag.tolist()], dim=0)
    g_inc = torch.autograd.grad((inc_l * w_ag).sum(), params)
    max_gdiff = max(float((a - b).abs().max().item()) for a, b in zip(g_par, g_inc))
    require(max_gdiff < 1e-11, f"FCNet streaming autograd mismatch: {max_gdiff}")
    report["gate3_gradients"] = {"arms": grad_summary, "fc_net_stream_grad_diff": max_gdiff, "pass": True}
    print(f"[Gate 3 PASS] Zero dead tensors (FCNet {grad_summary['fc_net']['n_tensors']}, Llama {grad_summary['llama']['n_tensors']}, Qwen4Mini {grad_summary['qwen4_mini']['n_tensors']}) stream_grad_diff={max_gdiff:.3e}")

    # --- Gate 4: Certified contraction + long-range 144-tok semantic sensitivity + EIM-1 slack ---
    torch.manual_seed(374)
    m_sp = FCNet(FCNetConfig(d_model=32, n_fast_rows=16, n_views=6, compiler_hidden=48, hd_heads=2, hd_head_dim=8, ep_k_dim=8, ep_v_dim=16)).double()
    I_d = torch.eye(32, dtype=torch.float64)
    W_orth = apply_householder(apply_householder(I_d, m_sp.u1), m_sp.u2)
    orth_err = float((W_orth.T @ W_orth - I_d).abs().max().item())
    require(orth_err < 1e-14, f"W_orth not orthogonal: {orth_err}")
    anchor = torch.randn(6, 32, dtype=torch.float64)
    z_cur = m_sp.P.detach().clone()
    deltas = []
    for _ in range(16):
        z_nxt = m_sp.equilibrium_update(anchor, z_cur).detach()
        deltas.append(float((z_nxt - z_cur).norm().item()))
        z_cur = z_nxt
    J_eq = torch.autograd.functional.jacobian(lambda z: m_sp.equilibrium_update(anchor, z), z_cur, vectorize=True)
    J_eq = J_eq.reshape(z_cur.numel(), z_cur.numel())
    jac_norm = float(torch.linalg.svdvals(J_eq).max().item())
    spec_rad = float(torch.linalg.eigvals(J_eq).abs().max().item())
    q_bound = float((0.75 * torch.sigmoid(m_sp.g)).max().item())
    lyap_est = math.log(deltas[-1] / deltas[0]) / (len(deltas) - 1)
    require(jac_norm <= q_bound + 1e-12 and q_bound < 0.75 and lyap_est < 0.0, (jac_norm, q_bound, lyap_est))

    torch.manual_seed(375)
    m_lr = build_arm("fc_net").double().eval()
    gap_seq_a = torch.tensor([[42, 77, 19, 88] + [11] * 140 + [42, 77, 19, 88]], dtype=torch.long)
    gap_seq_b = gap_seq_a.clone(); gap_seq_b[0, 3] = 200
    with torch.no_grad():
        la, _, tr_lr = m_lr(gap_seq_a, return_trace=True)
        lb, _ = m_lr(gap_seq_b)
        lr_delta = float((la[0, -1] - lb[0, -1]).abs().max().item())
        eim1_lr = eim1_slow_clock_slack_diagnostic(torch.nonzero(tr_lr["release"][0], as_tuple=False).squeeze(-1).tolist())
    require(lr_delta > 1e-6, f"Zero long-range retrieval sensitivity: {lr_delta}")
    # Verify worst-case learned offset bound B=2,L=4 => slack >= 4*2-3-4-1 = 0!
    require(eim1_lr["slack_grid"]["B2_L4"] is not None and eim1_lr["slack_grid"]["B2_L4"] >= 0, eim1_lr)
    report["gate4_contraction_retrieval_eim1"] = {
        "orth_err": orth_err,
        "jac_norm": jac_norm,
        "spec_rad": spec_rad,
        "q_bound": q_bound,
        "lyap_est": lyap_est,
        "long_range_144_delta": lr_delta,
        "eim1_slow_clock_slack": eim1_lr,
        "pass": True,
    }
    print(
        f"[Gate 4 PASS] W_orth_err={orth_err:.2e} jac_norm={jac_norm:.6f}<=q={q_bound:.6f}<0.75 "
        f"lambda_L={lyap_est:.4f} lr144={lr_delta:.4e} EIM1_B2L4_slack={eim1_lr['slack_grid']['B2_L4']}"
    )

    # --- Gate 5: 2-step CPU dry-run (all 6 arms, microbatched eval, B12 2-repeat window bench, KG-V1-1..6) ---
    raw_train = load_wikitext_bytes("train", verify_hash=True)
    raw_val = load_wikitext_bytes("validation", verify_hash=True)
    dry_arms: dict[str, Any] = {}
    for arm in CORE_ARMS:
        torch.manual_seed(370)
        rng = random.Random(370)
        m = build_arm(arm).float().to(device)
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
        ev["lm_nats_256"] = ev["lm_nats_64"]
        ev["macro_acc_1024"] = ev["macro_acc_64"]
        dec = benchmark_decode_b1(
            arm, m, raw_val, device=device, prefill_len=48, decode_steps=16, n_repeats=2,
            certified_delta=(1e-3 if arm == "fc_net" else 0.0),
        )
        integ = verify_trained_arm_integrity(arm, m, raw_val, device)
        require(integ["pass"], f"B8 trained integrity failed on {arm}: {integ}")
        dry_arms[arm] = {
            "losses": losses,
            "peak_train_vram_mib": 0.0,
            "peak_eval_vram_mib": 0.0,
            "peak_decode_vram_mib": dec["peak_vram_mib"],
            "equal_work_eval": ev,
            "equal_time_eval": ev,
            "k8_eval": ev if arm == "fc_net" else None,
            "decode_4k_exact": dec,
            "decode_4k_sparse": dec if arm == "fc_net" else None,
            "integrity": integ,
            "train_integrity_ok": True,
        }
        del m, opt
    kg_dry = evaluate_kill_gates({"arms": dry_arms})
    require(len(kg_dry["gates"]) == 6 and kg_dry["gates"]["KG_V1_6_integrity_and_contraction"], f"KG-V1-6 failed in dry run: {kg_dry}")
    # NaN-concealment & fail-closed checks: safe_max_finite(0.0, NaN) MUST stay NaN and fail KG_V1_5!
    require(math.isnan(safe_max_finite(0.0, float("nan"))) and math.isnan(safe_max_finite(float("nan"), 0.0)), "NaN concealment bug!")
    dry_arms_nan = copy.deepcopy(dry_arms)
    dry_arms_nan["fc_net"]["decode_4k_sparse"]["sparse_vs_dense_max_logit_err"] = float("nan")
    require(not evaluate_kill_gates({"arms": dry_arms_nan})["gates"]["KG_V1_5_speed_and_vram"], "NaN logit err passed KG_V1_5!")
    dry_arms_no_sp = copy.deepcopy(dry_arms)
    dry_arms_no_sp["fc_net"]["decode_4k_sparse"] = None
    require(not evaluate_kill_gates({"arms": dry_arms_no_sp})["gates"]["KG_V1_5_speed_and_vram"], "N4 fail-open: missing sparse passed!")
    dry_arms_oom = copy.deepcopy(dry_arms)
    dry_arms_oom["llama"]["peak_decode_vram_mib"] = 7000.0
    require(not evaluate_kill_gates({"arms": dry_arms_oom})["gates"]["KG_V1_5_speed_and_vram"], "Residual VRAM gap: Llama decode >6144 passed!")
    report["gate5_dry_run"] = {"arms": dry_arms, "kill_gate_logger": kg_dry, "n4_all6_nan_fail_closed": True, "pass": True}
    print(
        f"[Gate 5 PASS] 6-arm 2-step dry-run OK | KG-V1-6=True (all 6 arms) | N4+All6VRAM+NaN_fail_closed=OK "
        f"| fc_net={dry_arms['fc_net']['losses'][0]:.3f}->{dry_arms['fc_net']['losses'][1]:.3f}"
    )

    if out_json is not None:
        atomic_write_json(out_json, report)
    print("R4 CPU SELFTEST PASS (ALL 6 GATES + B1-B12 + PTE + EIM1 VERIFIED)")
    return report


# ---------------------------------------------------------------------------
# Scoped Single-Arm GPU Runner (B2, B6, B7, B8, B9, B10, B11, B12 Hardened!)
# ---------------------------------------------------------------------------


def _run_single_gpu_arm(
    arm: str,
    seed: int,
    raw_train: bytes,
    raw_val: bytes,
    device: torch.device,
    batch_size: int,
    seq_len: int,
    base_examples: int,
    target_flops: int,
    slot_seconds: float,
) -> dict[str, Any]:
    """Scoped helper so ALL model/optimizer/tensor locals die deterministically on return (B10)."""
    torch.manual_seed(seed)
    torch.cuda.manual_seed_all(seed)
    rng = random.Random(seed)
    model = build_arm(arm).float().to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=1e-3, betas=(0.9, 0.95), weight_decay=0.1)

    alg_macs_ex = charged_train_macs_per_seq(arm, seq_len, executed=False)
    exec_macs_ex = charged_train_macs_per_seq(arm, seq_len, executed=True)
    eq_work_examples = max(batch_size, round(target_flops / (6 * alg_macs_ex)))

    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(device)
    train_only_s = 0.0
    last_step_s = 0.0
    seen_examples = 0
    step = 0
    same_data_state: dict[str, torch.Tensor] | None = None
    eq_work_state: dict[str, torch.Tensor] | None = None
    eq_time_state: dict[str, torch.Tensor] | None = None
    eq_time_train_s: float = 0.0
    eq_work_examples_actual: int | None = None
    eq_time_examples_actual: int | None = None
    cum_alg_flops = 0
    cum_exec_flops = 0
    eq_work_alg_flops: int | None = None
    eq_work_exec_flops: int | None = None
    eq_time_alg_flops: int | None = None
    eq_time_exec_flops: int | None = None
    all_grads_finite = True

    # B6 Fix: Unconditional pre-step snapshot on EVERY step (only 3.85 MB CPU RAM -> <0.1 ms) +
    # conservative pre-step guard (max_step_s) so actual training stops cleanly and eq_time_train_s <= slot_seconds ALWAYS!
    max_step_s = 0.0
    while True:
        if step > 0 and (train_only_s + max_step_s > slot_seconds):
            eq_time_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
            eq_time_train_s = train_only_s
            eq_time_examples_actual = seen_examples
            eq_time_alg_flops = cum_alg_flops
            eq_time_exec_flops = cum_exec_flops
            break

        pre_step_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
        pre_step_s, pre_step_ex = train_only_s, seen_examples
        pre_step_alg, pre_step_exec = cum_alg_flops, cum_exec_flops

        torch.cuda.synchronize()
        t0 = time.monotonic()
        x_b, y_b = make_mixed_batch(raw_train, rng, batch_size=batch_size, length=seq_len, device=device)
        lr_scale = min(1.0, (step + 1) / 16.0)
        for pg in opt.param_groups:
            pg["lr"] = 1e-3 * lr_scale
        opt.zero_grad(set_to_none=True)
        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
            if isinstance(model, FCNet) and not model.cfg.static_compiler:
                logits, aux, tr_step = model(x_b, targets=y_b, return_trace=True)
            else:
                logits, aux = model(x_b, targets=y_b)
                tr_step = None
            loss = F.cross_entropy(logits.reshape(-1, 256).float(), y_b.reshape(-1), ignore_index=IGNORE_INDEX) + aux
        require(bool(torch.isfinite(loss).item()), f"NaN/Inf loss in {arm} seed={seed} step={step}")
        loss.backward()
        gnorm = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        if not bool(torch.isfinite(gnorm).item()):
            all_grads_finite = False
        opt.step()
        torch.cuda.synchronize()
        step_dt = time.monotonic() - t0
        last_step_s = step_dt
        if step_dt > max_step_s:
            max_step_s = step_dt

        # B7 Fix: Charge exact observed release density & prefix sums for FCNet on every training batch!
        if tr_step is not None:
            rel_b_mask = tr_step["release"]
            batch_alg, batch_exec = 0, 0
            for bi in range(batch_size):
                rpos = torch.nonzero(rel_b_mask[bi], as_tuple=False).squeeze(-1)
                n_r = int(rpos.numel())
                p_sum = int((rpos + 2).sum().item()) if n_r > 0 else 0
                batch_alg += 6 * charged_train_macs_per_seq(arm, seq_len, actual_releases=n_r, release_prefix_sum=p_sum, executed=False)
                batch_exec += 6 * charged_train_macs_per_seq(arm, seq_len, actual_releases=n_r, release_prefix_sum=p_sum, executed=True)
            del tr_step
        else:
            batch_alg = 6 * batch_size * alg_macs_ex
            batch_exec = 6 * batch_size * exec_macs_ex

        del x_b, y_b, logits, aux, loss

        # Unconditional B6 rollback: if this step crossed slot_seconds (e.g. 134s + 7s = 141s),
        # ALWAYS restore pre_step_state (guaranteed <= slot_seconds!) and stop immediately!
        if train_only_s + step_dt > slot_seconds:
            eq_time_state = pre_step_state
            eq_time_train_s = pre_step_s
            eq_time_examples_actual = pre_step_ex
            eq_time_alg_flops = pre_step_alg
            eq_time_exec_flops = pre_step_exec
            break

        train_only_s += step_dt
        step += 1
        seen_examples += batch_size
        cum_alg_flops += batch_alg
        cum_exec_flops += batch_exec
        del pre_step_state

        if same_data_state is None and seen_examples >= base_examples:
            same_data_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
        if eq_work_state is None and cum_alg_flops >= target_flops:
            eq_work_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
            eq_work_examples_actual = seen_examples
            eq_work_alg_flops = cum_alg_flops
            eq_work_exec_flops = cum_exec_flops

    require(eq_time_state is not None and eq_time_train_s <= slot_seconds + 1e-6, f"B6 violation: {eq_time_train_s:.3f} > {slot_seconds}")
    peak_train_mib = torch.cuda.max_memory_allocated(device) / (1024 ** 2)
    require(peak_train_mib <= 6144.0, f"VRAM cap exceeded during training on {arm}: {peak_train_mib:.1f} MiB > 6144 MiB")
    del opt

    # N3 Fix: Reset & measure peak_eval_mib BEFORE decode resets peak stats, enforcing <= 6144 MiB!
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

    # B8 + B9 + N1 Fix: Unified trained integrity + FP32 K=8 eval on untouched equal_work checkpoint BEFORE BF16 copy!
    k8_eval = None
    if eq_work_state is not None:
        model.load_state_dict({k: v.to(device) for k, v in eq_work_state.items()})
    elif eq_time_state is not None:
        model.load_state_dict({k: v.to(device) for k, v in eq_time_state.items()})

    integrity = verify_trained_arm_integrity(arm, model, raw_val, device)
    if arm == "fc_net" and isinstance(model, FCNet):
        model.cfg.k_loops = 8
        k8_eval = evaluate_model(model, raw_val, seed, device, lengths=(256, 1024), n_lm_windows=64, n_task_examples=64, eval_batch_size=8)
        model.cfg.k_loops = 4

    torch.cuda.synchronize()
    peak_eval_mib = torch.cuda.max_memory_allocated(device) / (1024 ** 2)
    require(peak_eval_mib <= 6144.0, f"N3 VRAM cap exceeded during eval on {arm}: {peak_eval_mib:.1f} MiB > 6144 MiB")

    # Non-destructive BF16 copy for B=1 4K decode benchmark (B9 + B12 + All-6-arm Decode VRAM Enforcement)!
    model_bf16 = copy.deepcopy(model).to(device=device, dtype=torch.bfloat16)
    dec_exact = benchmark_decode_b1(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=0.0)
    dec_sparse = (
        benchmark_decode_b1(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=1e-3)
        if arm == "fc_net"
        else None
    )
    peak_decode_mib = max(
        float(dec_exact["peak_vram_mib"]),
        float(dec_sparse["peak_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    require(peak_decode_mib <= 6144.0, f"VRAM cap exceeded during decode on {arm}: {peak_decode_mib:.1f} MiB > 6144 MiB")
    del model, model_bf16, same_data_state, eq_work_state, eq_time_state
    return {
        "steps": step,
        "seen_examples": seen_examples,
        "train_only_s": train_only_s,
        "eq_time_train_s": eq_time_train_s,
        "eq_work_examples_actual": eq_work_examples_actual,
        "eq_time_examples_actual": eq_time_examples_actual,
        "peak_train_vram_mib": peak_train_mib,
        "peak_eval_vram_mib": peak_eval_mib,
        "peak_decode_vram_mib": peak_decode_mib,
        "algorithmic_flops_eq_work": eq_work_alg_flops,
        "executed_flops_eq_work": eq_work_exec_flops,
        "algorithmic_flops_eq_time": eq_time_alg_flops,
        "executed_flops_eq_time": eq_time_exec_flops,
        "same_data_eval": same_data_eval,
        "equal_work_eval": eq_work_eval,
        "equal_time_eval": eq_time_eval,
        "k8_eval": k8_eval,
        "decode_4k_exact": dec_exact,
        "decode_4k_sparse": dec_sparse,
        "integrity": integrity,
        "train_integrity_ok": all_grads_finite,
    }


def run_gpu_stage1(args: argparse.Namespace) -> dict[str, Any]:
    require(torch.cuda.is_available(), "CUDA required for --run-gpu")
    device = torch.device("cuda")
    torch.backends.cuda.matmul.allow_tf32 = True
    raw_train = load_wikitext_bytes("train", verify_hash=True)
    raw_val = load_wikitext_bytes("validation", verify_hash=True)

    arms = args.arms.split(",")
    seeds = [int(s) for s in args.seeds.split(",")]
    batch_size, seq_len, base_examples = args.batch_size, args.seq_len, args.base_examples
    target_flops = 6 * base_examples * charged_train_macs_per_seq("fc_net", seq_len, executed=False)

    p_counts = {a: count_params(build_arm(a)) for a in arms}
    ref_p = count_params(build_arm("llama"))
    for a, c in p_counts.items():
        require(abs(c - ref_p) / ref_p <= 0.01, f"Arm {a} failed <=1% param parity: {c} vs {ref_p}")

    out_path = pathlib.Path(args.out_json)
    out: dict[str, Any] = {
        "mode": "gpu_stage1_post_audit",
        "device": torch.cuda.get_device_name(device),
        "param_counts": p_counts,
        "target_algorithmic_flops": target_flops,
        "slot_seconds": args.slot_seconds,
        "seeds": {},
    }

    for seed in seeds:
        seed_res: dict[str, Any] = {}
        out["seeds"][str(seed)] = {"arms": seed_res, "kill_gates": None}
        arm_order = list(arms) if seed % 2 == 0 else list(reversed(arms))
        for arm in arm_order:
            res = _run_single_gpu_arm(
                arm=arm,
                seed=seed,
                raw_train=raw_train,
                raw_val=raw_val,
                device=device,
                batch_size=batch_size,
                seq_len=seq_len,
                base_examples=base_examples,
                target_flops=target_flops,
                slot_seconds=args.slot_seconds,
            )
            # B10 Fix: Hard zero-allocation teardown check + atomic JSON persistence after EVERY arm!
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

        out["seeds"][str(seed)]["kill_gates"] = evaluate_kill_gates({"arms": seed_res})
        atomic_write_json(out_path, out)

    print(f"Stage-1 GPU run complete -> {out_path}")
    return out


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Stage-1 RTX 3080 Falsification Harness for FC-Net v1 (Post-Audit)")
    p.add_argument("--cpu-selftest", action="store_true", help="Run all R4 CPU verification gates + B1-B12 tests (ZERO GPU)")
    p.add_argument("--run-gpu", action="store_true", help="Execute Stage-1 RTX 3080 falsification protocol")
    p.add_argument("--arms", default=",".join(CORE_ARMS))
    p.add_argument("--seeds", default="370,371")
    p.add_argument("--batch-size", type=int, default=16)
    p.add_argument("--seq-len", type=int, default=256)
    p.add_argument("--base-examples", type=int, default=2048)
    p.add_argument("--slot-seconds", type=float, default=140.0)
    p.add_argument("--out-json", default=str(SCRIPT_DIR / "stage1_results.json"))
    return p.parse_args()


if __name__ == "__main__":
    args = parse_args()
    if args.cpu_selftest:
        run_cpu_selftest(out_json=pathlib.Path(args.out_json) if args.out_json else None)
    elif args.run_gpu:
        run_gpu_stage1(args)
    else:
        raise SystemExit("Specify --cpu-selftest or --run-gpu")
