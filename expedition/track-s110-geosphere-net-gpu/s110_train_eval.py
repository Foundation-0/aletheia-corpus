#!/usr/bin/env python3
"""PREREG-S110 + Amendment 1 ("Geosphere-Net"): Training, LOSO Holm-Bonferroni Eval, & CUDA Microbench Harness.

Supports:
  - --microbench: <2 min sm_86 wall-clock latency kill gate (> 15% overhead over BF16 GEMM/baseline => PRUNE).
  - --stage H10a | H10b | all: Stage-1 single-shell isolation & Stage-2 coupled Geosphere-Net + LOSO ablation.
  - Strictly offline-ready (HF_HUB_OFFLINE=1), exact UTF-8 byte BPB (fp32 log-softmax, BOS excluded, EOS scored),
    synthetic multi-timescale algorithmic tasks (Darcy retrieval + loop depth extrapolation + Bingham mixing),
    Holm-Bonferroni step-down correction, paired bootstrap 95% CIs, 3-valued verdicts (CONFIRMED/FALSIFIED/INCONCLUSIVE),
    pre-normalization (pre-N) counterfactual h^(r) state-patching faithfulness, Portal-3 Beltrami Rayleigh tracking,
    and WEIGHTS=0 (JSON metrics receipts only; zero checkpoints written to disk).

Zero bare asserts; all randomness explicitly seeded.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

_THIS_DIR = str(Path(__file__).resolve().parent)
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from s110_geosphere_models import (
    BOS_ID,
    EOS_ID,
    PAD_ID,
    PREREG_S110_AMEND1_SHA256,
    PREREG_S110_SHA256,
    VOCAB_SIZE_BYTE,
    CayleyBlock2x2SO,
    DiagonalDarcyEMA,
    FastSurfaceMTPDraft,
    GeosphereNetLM,
    GeothermalACTController,
    S110ConfigError,
    S110ModelConfig,
    VectorProximalPoloidalBingham,
    analytical_forward_flops_per_token,
    build_s110_arm_configs,
    count_parameters,
    require_ok,
    run_beltrami_helicity_diagnostic,
)

DEFAULT_SEEDS = (42, 137, 2026)
KILL_GATE_OVERHEAD_LIMIT = 0.15  # Amendment 1 Discovery 4: > 15% overhead over matched BF16 GEMM => PRUNE


# ---------------------------------------------------------------------------
# Exact UTF-8 Byte Encoding & BPB Evaluation
# ---------------------------------------------------------------------------


def encode_utf8_bytes(text: str, add_bos: bool = True, add_eos: bool = True) -> List[int]:
    raw = list(text.encode("utf-8"))
    out: List[int] = []
    if add_bos:
        out.append(BOS_ID)
    out.extend(raw)
    if add_eos:
        out.append(EOS_ID)
    return out


def decode_utf8_bytes(ids: Sequence[int]) -> str:
    raw = bytes(i for i in ids if 0 <= i < 256)
    return raw.decode("utf-8", errors="strict")


def load_offline_byte_chunks(
    seq_len: int,
    n_train: int,
    n_eval: int,
    seed: int = 42,
    corpus_path: Optional[str] = None,
) -> Tuple[List[torch.Tensor], List[torch.Tensor], str]:
    """Load offline byte chunks from local parquet/txt corpus, or deterministic synthetic multi-timescale corpus."""
    if corpus_path:
        p = Path(corpus_path)
        require_ok(p.exists() and p.is_file(), f"Corpus file not found: {corpus_path}")
        if p.suffix == ".parquet":
            try:
                import pyarrow.parquet as pq  # type: ignore[import-not-found]
            except ImportError as exc:
                raise S110ConfigError("pyarrow required to read parquet corpus") from exc
            table = pq.read_table(p)
            col = "text" if "text" in table.column_names else table.column_names[0]
            text = "\n".join(str(x) for x in table[col].to_pylist() if x)
        else:
            text = p.read_text(encoding="utf-8")
        raw = [BOS_ID] + list(text.encode("utf-8")) + [EOS_ID]
        step = seq_len + 1
        chunks = [torch.tensor(raw[i : i + step], dtype=torch.long) for i in range(0, len(raw) - step, step)]
        require_ok(len(chunks) >= n_eval + 2, f"Corpus too short for seq_len={seq_len}")
        train_chunks = chunks[: min(n_train, len(chunks) - n_eval)]
        eval_chunks = chunks[len(train_chunks) : len(train_chunks) + n_eval]
        return train_chunks, eval_chunks, f"offline_file:{p.name}"

    # Deterministic synthetic multi-timescale corpus:
    # Combines (a) long-range key-value memory recall (Darcy EMA axis),
    # (b) nested modular parity/composition chains (Cayley/ACT loop axis),
    # and (c) structured surface templates (MTP-8 surface draft axis).
    rng = random.Random(seed)
    total = n_train + n_eval
    all_chunks: List[torch.Tensor] = []
    for idx in range(total):
        key_a = chr(ord("A") + (idx % 16))
        val_a = rng.randint(10, 99)
        key_b = chr(ord("a") + ((idx * 7) % 16))
        val_b = rng.randint(10, 99)
        ops = [rng.choice(("+", "-")) for _ in range(4)]
        nums = [rng.randint(1, 9) for _ in range(5)]
        acc = nums[0]
        expr_parts = [str(nums[0])]
        for op, num in zip(ops, nums[1:]):
            acc = (acc + num) if op == "+" else (acc - num)
            expr_parts.append(f"{op}{num}")
        expr = "".join(expr_parts)
        filler = " ".join(f"t{k}={((idx + k * 13) % 97):02d}" for k in range(18))
        line = f"MEM {key_a}:{val_a} {key_b}:{val_b} | {filler} | CALC {expr}={acc} | RECALL {key_a}:{val_a} {key_b}:{val_b}\n"
        ids = encode_utf8_bytes(line, add_bos=True, add_eos=True)
        while len(ids) < seq_len + 1:
            ids.extend(encode_utf8_bytes(line, add_bos=False, add_eos=True))
        all_chunks.append(torch.tensor(ids[: seq_len + 1], dtype=torch.long))
    return all_chunks[:n_train], all_chunks[n_train:], "synthetic_multitimescale_v1"


@torch.no_grad()
def evaluate_exact_bpb(
    model: GeosphereNetLM,
    token_chunks: Sequence[torch.Tensor],
    device: torch.device,
    r_loops_override: Optional[int] = None,
) -> Dict[str, Any]:
    """Exact UTF-8 Bits-Per-Byte (fp32 log-softmax, BOS excluded, EOS scored)."""
    model.eval()
    total_nll_nats = 0.0
    total_scored = 0
    total_bytes = 0
    mean_r_list: List[float] = []
    plug_list: List[float] = []
    draft_top1_hits = 0
    draft_total = 0

    for chunk in token_chunks:
        require_ok(chunk.ndim == 1 and chunk.numel() >= 2, "Chunk must be 1D with len >= 2")
        inp = chunk[:-1].unsqueeze(0).to(device)
        tgt = chunk[1:].to(device)
        logits, info = model(
            inp,
            r_loops_override=r_loops_override,
            return_trace=False,
            return_draft=(model.mtp_draft is not None),
        )
        log_probs = F.log_softmax(logits[0].float(), dim=-1)
        nll = F.nll_loss(log_probs, tgt, ignore_index=PAD_ID, reduction="none")
        valid = (tgt != PAD_ID) & (tgt != BOS_ID)
        total_nll_nats += float(nll[valid].sum().item())
        n_val = int(valid.sum().item())
        total_scored += n_val
        raw_bytes = int(((tgt >= 0) & (tgt < 256) & valid).sum().item())
        total_bytes += max(raw_bytes, n_val)
        mean_r_list.append(float(info["act_stats"].get("mean_int_r", 1.0)))
        plug_list.append(float(info.get("mean_bingham_plug_fraction", 0.0)))

        d_logits = info.get("draft_logits")
        if d_logits is not None:
            seq_len = tgt.numel()
            for k_idx, dl in enumerate(d_logits):
                offset = k_idx + 1
                if seq_len > offset:
                    pred = dl[0, : seq_len - offset].argmax(dim=-1)
                    truth = tgt[offset:]
                    draft_top1_hits += int((pred == truth).sum().item())
                    draft_total += int(truth.numel())

    require_ok(total_bytes > 0 and total_scored > 0, "No valid tokens scored")
    bpb = total_nll_nats / (math.log(2.0) * float(total_bytes))
    return {
        "bpb": round(bpb, 6),
        "mean_nll_nats": round(total_nll_nats / float(total_scored), 6),
        "scored_tokens": total_scored,
        "utf8_bytes": total_bytes,
        "mean_int_r": round(sum(mean_r_list) / max(1, len(mean_r_list)), 4),
        "mean_bingham_plug_fraction": round(sum(plug_list) / max(1, len(plug_list)), 4),
        "mtp_draft_top1_acc": round(draft_top1_hits / float(draft_total), 6) if draft_total > 0 else None,
    }


# ---------------------------------------------------------------------------
# Pre-Normalization (pre-N) Counterfactual State-Patching Faithfulness Audit
# ---------------------------------------------------------------------------


@torch.no_grad()
def evaluate_pre_norm_counterfactual_patching(
    model: GeosphereNetLM,
    token_chunks: Sequence[torch.Tensor],
    device: torch.device,
    patch_pass_idx: int = 1,
) -> Dict[str, Any]:
    """Measure pre-normalization h^(r) counterfactual state-patching faithfulness (Amendment 1).

    For paired inputs (A, B), captures A's and B's pre-norm core states at pass `patch_pass_idx`,
    then patches B's pre-norm core state into A's forward pass. Measures:
      - Fraction of positions where patched logits move closer to B's logits than A's logits
        (cosine similarity / KL direction faithfulness),
      - Exact self-patch identity error (patching A's own state reproduces A's logits to < 1e-5).
    """
    model.eval()
    require_ok(len(token_chunks) >= 2, "Need at least 2 chunks for paired counterfactual patching")
    n_pairs = len(token_chunks) // 2
    closer_hits = 0
    distinct_pos = 0
    total_pos = 0
    max_self_err = 0.0
    max_patch_to_b_err = 0.0
    mean_shift_l2_vals: List[float] = []

    for i in range(n_pairs):
        a_in = token_chunks[2 * i][:-1].unsqueeze(0).to(device)
        b_in = token_chunks[2 * i + 1][:-1].unsqueeze(0).to(device)
        logits_a, tr_a = model(a_in, r_loops_override=patch_pass_idx, return_trace=True)
        logits_b, tr_b = model(b_in, r_loops_override=patch_pass_idx, return_trace=True)

        h_a = tr_a["pass_states_pre_norm"][patch_pass_idx - 1]
        h_b = tr_b["pass_states_pre_norm"][patch_pass_idx - 1]

        # Self-patch identity check
        logits_a_self, _ = model(
            a_in,
            r_loops_override=patch_pass_idx,
            patch_pre_norm_state=(patch_pass_idx, h_a),
        )
        max_self_err = max(max_self_err, float((logits_a_self.float() - logits_a.float()).abs().max().item()))

        # Counterfactual patch B -> A
        logits_ab, _ = model(
            a_in,
            r_loops_override=patch_pass_idx,
            patch_pre_norm_state=(patch_pass_idx, h_b),
        )
        max_patch_to_b_err = max(max_patch_to_b_err, float((logits_ab.float() - logits_b.float()).abs().max().item()))
        orig_gap = torch.linalg.vector_norm(logits_b.float() - logits_a.float(), dim=-1)
        distinct_mask = orig_gap > 1e-4
        dist_to_b = torch.linalg.vector_norm(logits_ab.float() - logits_b.float(), dim=-1)
        dist_to_a = torch.linalg.vector_norm(logits_ab.float() - logits_a.float(), dim=-1)
        closer = (dist_to_b < dist_to_a) & distinct_mask
        closer_hits += int(closer.sum().item())
        distinct_pos += int(distinct_mask.sum().item())
        total_pos += int(orig_gap.numel())
        if int(distinct_mask.sum().item()) > 0:
            mean_shift_l2_vals.append(float(dist_to_a[distinct_mask].mean().item()))

    faithfulness = closer_hits / float(max(1, distinct_pos))
    return {
        "patch_pass_idx": patch_pass_idx,
        "n_pairs": n_pairs,
        "total_positions": total_pos,
        "distinct_counterfactual_positions": distinct_pos,
        "pre_norm_faithfulness_rate": round(faithfulness, 6),
        "self_patch_max_abs_err": max_self_err,
        "patched_to_b_max_abs_err": max_patch_to_b_err,
        "mean_logit_shift_l2": round(sum(mean_shift_l2_vals) / max(1, len(mean_shift_l2_vals)), 6),
    }


# ---------------------------------------------------------------------------
# Holm-Bonferroni Step-Down Correction & 3-Valued Statistical Verdict Engine
# ---------------------------------------------------------------------------


def holm_bonferroni_adjust(p_values: Sequence[float], alpha: float = 0.05) -> Dict[str, Any]:
    """Exact Holm-Bonferroni step-down family-wise error control (Amendment 1 Discovery 4)."""
    m = len(p_values)
    require_ok(m >= 1, "Need at least 1 p-value for Holm-Bonferroni")
    require_ok(0.0 < alpha < 1.0, "alpha must be in (0, 1)")
    for p in p_values:
        require_ok(0.0 <= p <= 1.0, f"Invalid p-value: {p}")

    indexed = sorted(enumerate(p_values), key=lambda kv: kv[1])
    adj = [0.0] * m
    rejected = [False] * m
    running_max = 0.0
    still_rejecting = True
    for rank, (orig_idx, p_val) in enumerate(indexed):
        factor = float(m - rank)
        p_adj = min(1.0, max(running_max, p_val * factor))
        running_max = p_adj
        adj[orig_idx] = p_adj
        if still_rejecting and p_adj <= alpha:
            rejected[orig_idx] = True
        else:
            still_rejecting = False
            rejected[orig_idx] = False

    return {
        "alpha": alpha,
        "n_hypotheses": m,
        "raw_p_values": [float(x) for x in p_values],
        "adjusted_p_values": [round(x, 8) for x in adj],
        "rejected": rejected,
    }


def paired_bootstrap_verdict(
    deltas_by_seed: Sequence[float],
    min_effect: float,
    higher_is_better: bool = True,
    n_boot: int = 2000,
    seed: int = 42,
) -> Dict[str, Any]:
    """Paired bootstrap 95% CI, z-score / normal-approx p-value, and 3-valued verdict."""
    xs = [float(x) if higher_is_better else -float(x) for x in deltas_by_seed]
    n = len(xs)
    require_ok(n >= 2, "Need at least 2 seeds for paired verdict")
    mean_val = sum(xs) / float(n)
    var = sum((x - mean_val) ** 2 for x in xs) / float(max(1, n - 1))
    se = math.sqrt(var / float(n)) if var > 0.0 else 0.0
    z_score = (mean_val / se) if se > 1e-12 else (10.0 if mean_val > 0 else (-10.0 if mean_val < 0 else 0.0))
    # One-sided normal p-value (positive improvement)
    p_one_sided = 0.5 * math.erfc(z_score / math.sqrt(2.0))

    rng = random.Random(seed)
    boots: List[float] = []
    for _ in range(n_boot):
        s = sum(xs[rng.randrange(n)] for _ in range(n)) / float(n)
        boots.append(s)
    boots.sort()
    ci_lo = boots[int(0.025 * n_boot)]
    ci_hi = boots[int(0.975 * n_boot)]

    if ci_lo >= min_effect and z_score >= 2.0:
        verdict = "CONFIRMED"
    elif ci_hi <= 0.0 or (ci_hi < min_effect and mean_val <= 0.0):
        verdict = "FALSIFIED"
    else:
        verdict = "INCONCLUSIVE"
    return {
        "n_seeds": n,
        "mean_gain": round(mean_val, 6),
        "se": round(se, 6),
        "z_score": round(z_score, 4),
        "p_one_sided": round(min(1.0, max(0.0, p_one_sided)), 8),
        "ci95": [round(ci_lo, 6), round(ci_hi, 6)],
        "min_effect": min_effect,
        "verdict": verdict,
    }


def evaluate_loso_matrix(
    arm_seed_bpb: Dict[str, Sequence[float]],
    alpha: float = 0.05,
    min_bpb_gain: float = 0.01,
) -> Dict[str, Any]:
    """Evaluate Holm-Bonferroni corrected Leave-One-Shell-Out (LOSO) degradation matrix."""
    require_ok("H10b_Geosphere_Full" in arm_seed_bpb, "Missing H10b_Geosphere_Full scores")
    full_scores = list(arm_seed_bpb["H10b_Geosphere_Full"])
    loso_arms = [
        "H10b_LOSO_NoCayley",
        "H10b_LOSO_NoBingham",
        "H10b_LOSO_NoDarcyEMA",
        "H10b_LOSO_NoACTDraft",
    ]
    per_shell: Dict[str, Any] = {}
    p_list: List[float] = []
    present_arms: List[str] = []
    for arm in loso_arms:
        if arm not in arm_seed_bpb:
            continue
        abl_scores = list(arm_seed_bpb[arm])
        require_ok(len(abl_scores) == len(full_scores), f"Seed count mismatch for {arm}")
        # Positive delta means removing the shell HURT (increased BPB) -> shell contributed positively.
        deltas = [abl - full for abl, full in zip(abl_scores, full_scores)]
        stat = paired_bootstrap_verdict(deltas, min_effect=min_bpb_gain, higher_is_better=True)
        per_shell[arm] = stat
        p_list.append(stat["p_one_sided"])
        present_arms.append(arm)

    hb = holm_bonferroni_adjust(p_list, alpha=alpha)
    for idx, arm in enumerate(present_arms):
        per_shell[arm]["holm_adjusted_p"] = hb["adjusted_p_values"][idx]
        per_shell[arm]["holm_significant"] = hb["rejected"][idx]
    return {"per_shell": per_shell, "holm_bonferroni": hb}


# ---------------------------------------------------------------------------
# <2 Min sm_86 Wall-Clock Microbenchmark Pre-Gate (Amendment 1 Discovery 4)
# ---------------------------------------------------------------------------


def run_operator_microbench(
    device: torch.device,
    amp_bf16: bool = False,
    d_model: int = 384,
    seq_len: int = 512,
    batch_size: int = 8,
    iters: int = 20,
    warmup: int = 5,
    seed: int = 42,
) -> Dict[str, Any]:
    """Benchmark each of the 4 pruned operators vs matched baseline BF16 GEMM block.

    Hard kill gate (Amendment 1 Discovery 4):
      Any candidate operator adding > 15% wall-clock overhead over the baseline fused GEMM
      block at matched shape is flagged PRUNE_OVERHEAD_GT_15PCT before multi-seed training.
    """
    dtype = torch.bfloat16 if (amp_bf16 and device.type == "cuda") else torch.float32
    torch.manual_seed(seed)
    g = torch.Generator(device="cpu")
    g.manual_seed(int(seed) & 0x7FFFFFFF)
    x = torch.randn((batch_size, seq_len, d_model), generator=g, dtype=torch.float32).to(device=device, dtype=dtype)
    base_gemm = nn.Sequential(
        nn.Linear(d_model, d_model * 3, bias=False),
        nn.SiLU(),
        nn.Linear(d_model * 3, d_model, bias=False),
    ).to(device=device, dtype=dtype)
    from s110_geosphere_models import GeosphereBlock

    base_block = GeosphereBlock(
        d_model=d_model,
        n_heads=6 if d_model % 6 == 0 else 4,
        d_ff=d_model * 3,
        seed=seed + 5,
    ).to(device=device, dtype=dtype)
    cayley = CayleyBlock2x2SO(d_model, bottleneck_rank=16, seed=seed + 1).to(device=device, dtype=dtype)
    bingham = VectorProximalPoloidalBingham(d_model, k_poloidal=d_model // 2, tau_y=1.0).to(device=device)
    darcy = DiagonalDarcyEMA(d_model, seed=seed + 2).to(device=device, dtype=dtype)
    act_ctrl = GeothermalACTController(d_model, r_max=4, target_mean_r=2.0, seed=seed + 3).to(device=device, dtype=dtype)
    mtp = FastSurfaceMTPDraft(d_model, k_draft=8, d_draft=48, seed=seed + 4).to(device=device, dtype=dtype)
    lm_w = torch.randn((VOCAB_SIZE_BYTE, d_model), generator=g, dtype=torch.float32).to(device=device, dtype=dtype)

    def _sync() -> None:
        if device.type == "cuda":
            torch.cuda.synchronize(device)

    @torch.no_grad()
    def _time_fn(fn: Any) -> float:
        for _ in range(warmup):
            _ = fn()
        _sync()
        t0 = time.perf_counter()
        for _ in range(iters):
            _ = fn()
        _sync()
        return (time.perf_counter() - t0) * 1000.0 / float(iters)

    base_gemm_ms = _time_fn(lambda: base_gemm(x))
    base_block_ms = _time_fn(lambda: base_block(x)[0])
    # Per-block operators compare against 1 GeosphereBlock; per-forward-pass ops (ACT, MTP-8) compare against 12 eff blocks.
    op_specs = [
        ("op1_cayley_2x2_so", lambda: cayley(x), base_block_ms, "per_core_block"),
        ("op2_bingham_vector_prox", lambda: bingham(x)[0], base_block_ms, "per_core_block"),
        ("op3_darcy_diagonal_ema", lambda: darcy(x), base_block_ms, "per_core_block"),
        (
            "op4a_act_controller",
            lambda: act_ctrl.allocate_integer_loops(act_ctrl.compute_buoyancy_score(x, x * 1.01)),
            base_block_ms * 12.0,
            "per_forward_12eff",
        ),
        ("op4b_mtp8_surface_draft", lambda: mtp(x, lm_w), base_block_ms * 12.0, "per_forward_12eff"),
    ]

    results: Dict[str, Any] = {}
    any_pruned = False
    for name, fn, ref_ms, scope in op_specs:
        op_ms = _time_fn(fn)
        overhead_ratio = op_ms / max(1e-9, ref_ms)
        gemm_ratio = op_ms / max(1e-9, base_gemm_ms)
        passed = overhead_ratio <= KILL_GATE_OVERHEAD_LIMIT
        if not passed:
            any_pruned = True
        results[name] = {
            "scope": scope,
            "op_ms": round(op_ms, 4),
            "ref_block_ms": round(ref_ms, 4),
            "baseline_gemm_ms": round(base_gemm_ms, 4),
            "overhead_ratio": round(overhead_ratio, 4),
            "overhead_pct": round(overhead_ratio * 100.0, 2),
            "overhead_vs_gemm_pct": round(gemm_ratio * 100.0, 2),
            "kill_gate_limit_pct": KILL_GATE_OVERHEAD_LIMIT * 100.0,
            "gate_status": "PASS" if passed else "PRUNE_OVERHEAD_GT_15PCT",
        }

    return {
        "device": str(device),
        "dtype": str(dtype),
        "shape": [batch_size, seq_len, d_model],
        "iters": iters,
        "baseline_gemm_ms": round(base_gemm_ms, 4),
        "baseline_block_ms": round(base_block_ms, 4),
        "operators": results,
        "all_operators_clear_15pct_gate": not any_pruned,
    }


# ---------------------------------------------------------------------------
# Training Loop (WEIGHTS=0, Zero Checkpoints Saved to Disk)
# ---------------------------------------------------------------------------


def train_and_eval_arm(
    cfg: S110ModelConfig,
    train_chunks: Sequence[torch.Tensor],
    eval_chunks: Sequence[torch.Tensor],
    device: torch.device,
    steps: int = 200,
    batch_size: int = 4,
    lr: float = 1e-3,
    amp_bf16: bool = False,
    seed: int = 42,
) -> Dict[str, Any]:
    """Train one arm from scratch for `steps` steps and return JSON metrics only (WEIGHTS=0)."""
    torch.manual_seed(seed)
    rng = random.Random(seed)
    model = GeosphereNetLM(cfg, seed=seed).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=0.1, betas=(0.9, 0.95))

    # Stage-1 frozen quantile calibration of Bingham tau_Y if enabled.
    bingham_cal: List[Dict[str, float]] = []
    if cfg.use_bingham:
        cal_batch = torch.stack([train_chunks[i % len(train_chunks)][:-1] for i in range(min(4, len(train_chunks)))], dim=0).to(device)
        bingham_cal = model.calibrate_bingham_quantiles(cal_batch, yield_number=cfg.bingham_yield)

    use_amp = bool(amp_bf16 and device.type == "cuda")
    t0 = time.perf_counter()
    losses: List[float] = []
    model.train()
    for step in range(steps):
        batch = torch.stack([train_chunks[rng.randrange(len(train_chunks))] for _ in range(batch_size)], dim=0).to(device)
        inp = batch[:, :-1]
        tgt = batch[:, 1:]
        opt.zero_grad(set_to_none=True)
        with torch.autocast(device_type=device.type, dtype=torch.bfloat16, enabled=use_amp):
            logits, info = model(inp, return_draft=(model.mtp_draft is not None))
            ce_loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), tgt.reshape(-1), ignore_index=PAD_ID)
            loss = ce_loss + 0.05 * info["ponder_loss"]
            if info.get("draft_logits") is not None:
                d_loss = torch.zeros((), dtype=torch.float32, device=device)
                seq_len = tgt.shape[1]
                for k_idx, dl in enumerate(info["draft_logits"]):
                    off = k_idx + 1
                    if seq_len > off:
                        d_loss = d_loss + F.cross_entropy(
                            dl[:, : seq_len - off].reshape(-1, dl.shape[-1]),
                            tgt[:, off:].reshape(-1),
                            ignore_index=PAD_ID,
                        )
                loss = loss + (0.05 / float(max(1, len(info["draft_logits"])))) * d_loss
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        losses.append(float(ce_loss.detach().item()))

    wall_s = time.perf_counter() - t0
    eval_r2 = evaluate_exact_bpb(model, eval_chunks, device)
    eval_r6 = evaluate_exact_bpb(model, eval_chunks[: min(4, len(eval_chunks))], device, r_loops_override=6)
    patch_audit = evaluate_pre_norm_counterfactual_patching(model, eval_chunks[: min(4, len(eval_chunks))], device, patch_pass_idx=1)

    # Portal-3 Beltrami Rayleigh tracking on one eval chunk
    with torch.no_grad():
        _, tr = model(eval_chunks[0][:-1].unsqueeze(0).to(device), r_loops_override=4, return_trace=True)
        rayleigh = tr.get("beltrami_rayleigh_by_pass", [])

    beltrami_diag = None
    if cfg.use_cayley and model.core_blocks[0].cayley is not None:
        beltrami_diag = run_beltrami_helicity_diagnostic(model.core_blocks[0].cayley, n_steps=6, seed=seed)

    p_stats = count_parameters(model)
    f_stats = analytical_forward_flops_per_token(cfg, seq_len=int(train_chunks[0].numel() - 1))
    return {
        "arm_name": cfg.arm_name,
        "stage": cfg.stage,
        "seed": seed,
        "params": p_stats,
        "flops": f_stats,
        "train_steps": steps,
        "train_wall_s": round(wall_s, 3),
        "train_loss_start": round(losses[0], 6),
        "train_loss_end": round(losses[-1], 6),
        "eval_default": eval_r2,
        "eval_r6_extrap": eval_r6,
        "pre_norm_counterfactual_patching": patch_audit,
        "bingham_calibration": bingham_cal,
        "beltrami_rayleigh_by_pass": [round(x, 6) for x in rayleigh],
        "beltrami_commutator_diag": beltrami_diag,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="PREREG-S110 + Amendment 1 Geosphere-Net Harness (WEIGHTS=0)")
    parser.add_argument("--device", choices=("cpu", "cuda"), default="cpu")
    parser.add_argument("--amp-bf16", action="store_true")
    parser.add_argument("--microbench", action="store_true", help="Run <2 min sm_86 wall-clock latency kill gate")
    parser.add_argument("--stage", choices=("H10a", "H10b", "all"), default="H10b")
    parser.add_argument("--scale", choices=("full15m", "tiny"), default="full15m")
    parser.add_argument("--seq-len", type=int, default=512)
    parser.add_argument("--batch-size", type=int, default=8)
    parser.add_argument("--steps", type=int, default=1000)
    parser.add_argument("--lr", type=float, default=1e-3)
    parser.add_argument("--seeds", type=int, nargs="+", default=list(DEFAULT_SEEDS))
    parser.add_argument("--corpus-path", type=str, default=None)
    parser.add_argument("--out-json", type=str, default=None)
    args = parser.parse_args(argv)

    if args.device == "cuda":
        require_ok(torch.cuda.is_available(), "CUDA requested but torch.cuda.is_available() is False")
    device = torch.device(args.device)

    payload: Dict[str, Any] = {
        "schema": "aletheia.track_s110.geosphere_net_run.v1",
        "prereg_s110_sha256": PREREG_S110_SHA256,
        "prereg_s110_amend1_sha256": PREREG_S110_AMEND1_SHA256,
        "weights_saved": 0,
        "device": args.device,
        "amp_bf16": bool(args.amp_bf16),
    }

    if args.microbench:
        d_bench = 384 if args.scale == "full15m" else 64
        payload["microbench"] = run_operator_microbench(
            device=device,
            amp_bf16=args.amp_bf16,
            d_model=d_bench,
            seq_len=args.seq_len,
            batch_size=args.batch_size,
            iters=20 if args.device == "cuda" else 5,
            warmup=5 if args.device == "cuda" else 2,
        )
    else:
        arms = build_s110_arm_configs(scale=args.scale)
        if args.stage == "H10a":
            selected = [k for k, v in arms.items() if v.stage == "H10a_single_shell"]
        elif args.stage == "H10b":
            selected = [k for k, v in arms.items() if v.stage in ("H10b_coupled_loso", "baseline_anchor")]
        else:
            selected = list(arms.keys())

        train_chunks, eval_chunks, corpus_tag = load_offline_byte_chunks(
            seq_len=args.seq_len,
            n_train=max(16, args.batch_size * 8),
            n_eval=16,
            seed=args.seeds[0],
            corpus_path=args.corpus_path,
        )
        payload["corpus"] = corpus_tag
        runs: List[Dict[str, Any]] = []
        bpb_by_arm: Dict[str, List[float]] = {}
        for arm_name in selected:
            bpb_by_arm[arm_name] = []
            for seed in args.seeds:
                res = train_and_eval_arm(
                    arms[arm_name],
                    train_chunks,
                    eval_chunks,
                    device=device,
                    steps=args.steps,
                    batch_size=args.batch_size,
                    lr=args.lr,
                    amp_bf16=args.amp_bf16,
                    seed=seed,
                )
                runs.append(res)
                bpb_by_arm[arm_name].append(float(res["eval_default"]["bpb"]))
        payload["runs"] = runs
        if "H10b_Geosphere_Full" in bpb_by_arm and len(args.seeds) >= 2:
            payload["loso_holm_bonferroni"] = evaluate_loso_matrix(bpb_by_arm)

    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    final_txt = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    if args.out_json:
        Path(args.out_json).write_text(final_txt, encoding="utf-8")
    else:
        sys.stdout.write(final_txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
