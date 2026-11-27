#!/usr/bin/env python3
"""Track S172 Stage-1 Rapid Kill-Gate Probe: EXP-Q63a (CPU-Only).

Tests residual-stream laminarity on real cached Qwen/Qwen2.5-0.5B (24 layers)
and real HoloSphere-V4 15M (6 Cayley-SU(2) layers, 0 A_16 syndrome errors) on
held-out WikiText-2 test + Python stdlib chunks (seed=20261126), and correlates
per-layer turbulence/curvature with real Track S165 3.0 bpw A_16 quantization
sensitivity + live single-layer 3.0 bpw Block-H4 / RTN output KL sensitivity.

Strict Stage-1 Discipline:
- CPU-only (CUDA_VISIBLE_DEVICES="").
- Zero bare asserts, zero unseeded RNG, zero personal home-dir path literals.
- Energy policy: UNCONTROLLED_LAPTOP_NOT_CLAIMED.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import random
import sys
import time
from pathlib import Path
from typing import Any

import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM, AutoTokenizer

SEED = 20261126
SEQ_LEN = 256
N_WIKI_CHUNKS = 4
N_PY_CHUNKS = 4
N_PERM = 1000
WINDOW_K = 8
GROUP_SIZE = 128

STDLIB_PY_MODULES = (
    "fractions.py",
    "difflib.py",
    "decimal.py",
    "statistics.py",
    "argparse.py",
    "json/decoder.py",
)

QWEN_SNAP_REL = (
    Path(".cache")
    / "huggingface"
    / "hub"
    / "models--Qwen--Qwen2.5-0.5B"
    / "snapshots"
    / "060db6499f32faf8b98477b0a26969ef7d8b9987"
)
S49B_REL = Path(".cache") / "huggingface" / "s49b_eval"
HOLO_REL = Path("hf-releases") / "holosphere-v4-monarch2-sm86-15m"


def require_ok(cond: bool, msg: str) -> None:
    if cond is not True:
        raise RuntimeError(f"S172_Q63A_ERROR: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _load_python_eval_text() -> tuple[list[str], str]:
    stdlib_dir = Path(json.__file__).resolve().parent.parent
    chunks: list[str] = []
    h = hashlib.sha256()
    for rel in STDLIB_PY_MODULES:
        raw = (stdlib_dir / rel).read_bytes()
        h.update(rel.encode("utf-8") + b"\0" + raw)
        chunks.append(raw.decode("utf-8", errors="ignore"))
    return chunks, h.hexdigest()


def _sample_heldout_chunks(
    tokenizer: Any,
    wt_test_text: str,
    py_texts: list[str],
    seed: int,
) -> tuple[torch.Tensor, list[str], dict[str, Any]]:
    rng = random.Random(seed)

    # WikiText-2 test chunks
    wt_ids = tokenizer(wt_test_text, return_tensors="pt", add_special_tokens=False).input_ids[0]
    n_wt_avail = int(wt_ids.numel()) // SEQ_LEN
    require_ok(n_wt_avail >= N_WIKI_CHUNKS, f"Too few WT chunks: {n_wt_avail}")
    wt_indices = sorted(rng.sample(range(n_wt_avail), N_WIKI_CHUNKS))
    wt_chunks = [wt_ids[idx * SEQ_LEN : (idx + 1) * SEQ_LEN] for idx in wt_indices]

    # Python stdlib chunks (balanced across modules, sampled deterministically)
    py_pool: list[tuple[str, torch.Tensor]] = []
    for mod_name, txt in zip(STDLIB_PY_MODULES, py_texts):
        ids = tokenizer(txt, return_tensors="pt", add_special_tokens=False).input_ids[0]
        n_m = int(ids.numel()) // SEQ_LEN
        for j in range(n_m):
            py_pool.append((f"{mod_name}#chunk{j}", ids[j * SEQ_LEN : (j + 1) * SEQ_LEN]))
    require_ok(len(py_pool) >= N_PY_CHUNKS, f"Too few Py chunks: {len(py_pool)}")
    py_pick_idx = sorted(rng.sample(range(len(py_pool)), N_PY_CHUNKS))
    py_chunks = [py_pool[i][1] for i in py_pick_idx]
    py_labels = [py_pool[i][0] for i in py_pick_idx]

    all_chunks = torch.stack(wt_chunks + py_chunks, dim=0).contiguous()
    decoded_texts = [
        tokenizer.decode(all_chunks[i].tolist(), clean_up_tokenization_spaces=False)
        for i in range(all_chunks.shape[0])
    ]
    meta = {
        "n_chunks": int(all_chunks.shape[0]),
        "seq_len_tokens": SEQ_LEN,
        "wikitext2_chunk_indices": wt_indices,
        "python_chunk_sources": py_labels,
    }
    return all_chunks, decoded_texts, meta


def _encode_utf8_byte_chunks(texts: list[str], bos_id: int, seq_len: int) -> torch.Tensor:
    rows: list[torch.Tensor] = []
    for txt in texts:
        raw = list(txt.encode("utf-8", errors="replace"))
        seq = ([bos_id] + raw)[:seq_len]
        if len(seq) < seq_len:
            pad_needed = seq_len - len(seq)
            seq = seq + [32] * pad_needed
        rows.append(torch.tensor(seq, dtype=torch.long))
    return torch.stack(rows, dim=0).contiguous()


def compute_trajectory_metrics(
    states_list: list[torch.Tensor],
    *,
    window_k: int = WINDOW_K,
) -> dict[str, Any]:
    """Compute exact trajectory laminarity metrics on [N, T, D] hidden states across L+1 depths."""
    require_ok(len(states_list) >= 3, f"Need >= 3 state depths (L >= 2), got {len(states_list)}")
    # Stack -> (N, L+1, T, D) in float64
    h = torch.stack([s.detach().to(dtype=torch.float64, device="cpu") for s in states_list], dim=1)
    n_chunks, depth_p1, seq_t, _ = h.shape
    l_layers = depth_p1 - 1
    eps = 1e-12

    dx = h[:, 1:, :, :] - h[:, :-1, :, :]  # (N, L, T, D)
    dx_norm = torch.linalg.vector_norm(dx, dim=-1)  # (N, L, T)
    x_norm = torch.linalg.vector_norm(h[:, :-1, :, :], dim=-1)  # (N, L, T)

    chord = h[:, -1, :, :] - h[:, 0, :, :]  # (N, T, D)
    chord_norm = torch.linalg.vector_norm(chord, dim=-1)  # (N, T)

    path_len = dx_norm.sum(dim=1)  # (N, T)
    action_sum = (dx_norm ** 2).sum(dim=1)  # (N, T)

    e_bb = (float(l_layers) * action_sum) / (chord_norm ** 2 + eps)  # (N, T)
    t_lam = path_len / (chord_norm + eps)  # (N, T)

    # Spherical geodesic tortuosity on unit-projected states
    h_hat = h / (torch.linalg.vector_norm(h, dim=-1, keepdim=True) + eps)
    step_cos = torch.clamp((h_hat[:, 1:, :, :] * h_hat[:, :-1, :, :]).sum(dim=-1), -1.0, 1.0)
    step_arc = torch.acos(step_cos)  # (N, L, T)
    net_cos = torch.clamp((h_hat[:, -1, :, :] * h_hat[:, 0, :, :]).sum(dim=-1), -1.0, 1.0)
    net_arc = torch.acos(net_cos)  # (N, T)
    t_sph = step_arc.sum(dim=1) / (net_arc + eps)  # (N, T)

    # State turn per layer l = 0..L-1: 1 - cos(x_{l+1}, x_l)
    state_turn_per_tok = 1.0 - step_cos  # (N, L, T)
    state_turn_l = state_turn_per_tok.mean(dim=(0, 2)).tolist()

    # Step norm relative to incoming state norm
    step_norm_rel_l = (dx_norm / (x_norm + eps)).mean(dim=(0, 2)).tolist()

    # Local step curvature: 1 - cos(dx_l, dx_{l-1}) for l = 1..L-1; and l=0 incoming angle 1 - cos(dx_0, x_0)
    dx_unit = dx / (dx_norm.unsqueeze(-1) + eps)
    dx0_cos = (dx_unit[:, 0, :, :] * h_hat[:, 0, :, :]).sum(dim=-1)
    turn_0 = (1.0 - dx0_cos).mean().item()
    dx_cos_int = (dx_unit[:, 1:, :, :] * dx_unit[:, :-1, :, :]).sum(dim=-1)  # (N, L-1, T)
    dx_turn_int = 1.0 - dx_cos_int  # (N, L-1, T)
    dx_turn_int_l = dx_turn_int.mean(dim=(0, 2)).tolist()
    dx_turn_all_l = [turn_0] + dx_turn_int_l

    # Token-streamline separation & Jacobian divergence between adjacent tokens
    sep = h[:, :, 1:, :] - h[:, :, :-1, :]  # (N, L+1, T-1, D)
    sep_norm = torch.linalg.vector_norm(sep, dim=-1)  # (N, L+1, T-1)
    sep_unit = sep / (sep_norm.unsqueeze(-1) + eps)
    sep_turn = 1.0 - (sep_unit[:, 1:, :, :] * sep_unit[:, :-1, :, :]).sum(dim=-1)  # (N, L, T-1)
    streamline_sep_turn_l = sep_turn.mean(dim=(0, 2)).tolist()
    log_jac_div = torch.abs(torch.log((sep_norm[:, 1:, :] + eps) / (sep_norm[:, :-1, :] + eps)))  # (N, L, T-1)
    log_jac_div_l = log_jac_div.mean(dim=(0, 2)).tolist()

    # Pairwise distance rank inversion rate inside local window [t - w .. t + w]
    # For every anchor token t, collect neighbor distances to offsets o in [1..window_k] (future causal/local neighbors t+1..t+w)
    # and check fraction of pairs (o1 < o2) whose distance order inverts between layer l and l+1.
    max_t = seq_t - window_k
    require_ok(max_t > 8, f"seq_t={seq_t} too small for window_k={window_k}")
    dists_by_layer: list[torch.Tensor] = []
    for lv in range(depth_p1):
        hl = h[:, lv, :, :]  # (N, T, D)
        anchor = hl[:, :max_t, :].unsqueeze(2)  # (N, max_t, 1, D)
        nbrs = torch.stack([hl[:, o : max_t + o, :] for o in range(1, window_k + 1)], dim=2)  # (N, max_t, K, D)
        dists_by_layer.append(torch.linalg.vector_norm(anchor - nbrs, dim=-1))  # (N, max_t, K)

    crossing_rate_l: list[float] = []
    idx_i, idx_j = torch.triu_indices(window_k, window_k, offset=1)
    for lv in range(l_layers):
        d0 = dists_by_layer[lv]
        d1 = dists_by_layer[lv + 1]
        diff0 = d0[:, :, idx_i] - d0[:, :, idx_j]
        diff1 = d1[:, :, idx_i] - d1[:, :, idx_j]
        inv = ((diff0 * diff1) < 0.0).to(torch.float64)
        crossing_rate_l.append(float(inv.mean().item()))

    # Per-chunk summaries for variance/SE reporting
    e_bb_chunk = e_bb.mean(dim=1).tolist()
    t_lam_chunk = t_lam.mean(dim=1).tolist()
    t_sph_chunk = t_sph.mean(dim=1).tolist()

    return {
        "n_layers": l_layers,
        "n_chunks": n_chunks,
        "seq_len": seq_t,
        "global": {
            "E_BB_mean": float(e_bb.mean().item()),
            "E_BB_median": float(e_bb.median().item()),
            "E_BB_chunk_means": [float(v) for v in e_bb_chunk],
            "T_lam_mean": float(t_lam.mean().item()),
            "T_lam_median": float(t_lam.median().item()),
            "T_lam_chunk_means": [float(v) for v in t_lam_chunk],
            "T_sph_mean": float(t_sph.mean().item()),
            "T_sph_median": float(t_sph.median().item()),
            "T_sph_chunk_means": [float(v) for v in t_sph_chunk],
            "mean_dx_turn_interior": float(dx_turn_int.mean().item()),
            "mean_dx_turn_all": float(sum(dx_turn_all_l) / len(dx_turn_all_l)),
            "mean_state_turn": float(state_turn_per_tok.mean().item()),
            "mean_step_norm_rel": float(sum(step_norm_rel_l) / len(step_norm_rel_l)),
            "mean_streamline_sep_turn": float(sum(streamline_sep_turn_l) / len(streamline_sep_turn_l)),
            "mean_streamline_crossing": float(sum(crossing_rate_l) / len(crossing_rate_l)),
            "mean_log_jac_div": float(sum(log_jac_div_l) / len(log_jac_div_l)),
        },
        "per_layer": {
            "dx_turn_all": [float(v) for v in dx_turn_all_l],
            "dx_turn_interior": [float(v) for v in dx_turn_int_l],
            "state_turn": [float(v) for v in state_turn_l],
            "step_norm_rel": [float(v) for v in step_norm_rel_l],
            "streamline_sep_turn": [float(v) for v in streamline_sep_turn_l],
            "streamline_crossing": [float(v) for v in crossing_rate_l],
            "log_jac_div": [float(v) for v in log_jac_div_l],
        },
    }


def _average_ranks(vals: list[float]) -> list[float]:
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and vals[order[j]] == vals[order[i]]:
            j += 1
        avg_r = 0.5 * (i + j - 1) + 1.0
        for k in range(i, j):
            ranks[order[k]] = avg_r
        i = j
    return ranks


def _pearson(x: list[float], y: list[float]) -> float:
    n = len(x)
    mx = sum(x) / n
    my = sum(y) / n
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    dx = math.sqrt(sum((a - mx) ** 2 for a in x))
    dy = math.sqrt(sum((b - my) ** 2 for b in y))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def spearman_perm_test(
    x: list[float],
    y: list[float],
    *,
    n_perm: int = N_PERM,
    seed: int = SEED,
) -> dict[str, Any]:
    require_ok(len(x) == len(y) and len(x) >= 4, "Need equal length >= 4 for Spearman test")
    rx = _average_ranks(x)
    ry = _average_ranks(y)
    rho_obs = _pearson(rx, ry)

    rng = random.Random(seed)
    ry_perm = list(ry)
    ge_count = 0
    abs_ge_count = 0
    null_rhos: list[float] = []
    for _ in range(n_perm):
        rng.shuffle(ry_perm)
        r_p = _pearson(rx, ry_perm)
        null_rhos.append(r_p)
        if r_p >= rho_obs - 1e-15:
            ge_count += 1
        if abs(r_p) >= abs(rho_obs) - 1e-15:
            abs_ge_count += 1

    p_ge = float(ge_count + 1) / float(n_perm + 1)
    p_2sided = float(abs_ge_count + 1) / float(n_perm + 1)
    null_mean = sum(null_rhos) / len(null_rhos)
    null_std = math.sqrt(sum((v - null_mean) ** 2 for v in null_rhos) / max(len(null_rhos) - 1, 1))
    return {
        "n": len(x),
        "spearman_rho": float(rho_obs),
        "p_perm_ge": p_ge,
        "p_perm_2sided": p_2sided,
        "null_mean": float(null_mean),
        "null_std": float(null_std),
    }


def holm_adjust(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = sorted(range(m), key=lambda i: pvals[i])
    adj = [1.0] * m
    running = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, pvals[idx] * (m - rank))
        running = max(running, val)
        adj[idx] = running
    return adj


def _sylvester_hadamard(n: int) -> torch.Tensor:
    h = torch.tensor([[1.0]], dtype=torch.float32)
    while h.shape[0] < n:
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    return h / math.sqrt(float(n))


def _block_hadamard(d: int, b: int) -> torch.Tensor:
    hb = _sylvester_hadamard(b)
    return torch.block_diag(*([hb] * (d // b)))


def _quantize_3bpw_group(
    w_f32: torch.Tensor,
    *,
    group_size: int = GROUP_SIZE,
    q_rot: torch.Tensor | None = None,
) -> torch.Tensor:
    """Symmetric 3.0-bpw matched group quantization (qmax=3, FP16 group scale, optional Block-H4)."""
    x = w_f32
    if q_rot is not None:
        d = int(q_rot.shape[0])
        x = (x.reshape(x.shape[0], -1, d) @ q_rot.T).reshape(w_f32.shape)
    xg = x.reshape(-1, group_size)
    amax = xg.abs().amax(dim=1).clamp_min(1e-30)
    scale = (amax / 3.0).to(torch.float16).to(torch.float32).clamp_min(1e-30)
    q = torch.clamp(torch.round(xg / scale.unsqueeze(1)), -3.0, 3.0)
    wq = (q * scale.unsqueeze(1)).reshape(w_f32.shape)
    if q_rot is not None:
        d = int(q_rot.shape[0])
        wq = (wq.reshape(wq.shape[0], -1, d) @ q_rot).reshape(w_f32.shape)
    return wq


@torch.no_grad()
def _collect_ref_log_probs_chunked(
    model: Any,
    chunks: torch.Tensor,
) -> tuple[list[torch.Tensor], float, list[torch.Tensor]]:
    """Compute reference log_probs chunk-by-chunk (low RAM) and collect hidden states."""
    ref_lps: list[torch.Tensor] = []
    hidden_per_layer: list[list[torch.Tensor]] | None = None
    total_nll = 0.0
    total_toks = 0
    for i in range(chunks.shape[0]):
        inp = chunks[i : i + 1]
        out = model(inp, output_hidden_states=True, use_cache=False)
        if hidden_per_layer is None:
            hidden_per_layer = [[] for _ in range(len(out.hidden_states))]
        for lv, hs in enumerate(out.hidden_states):
            hidden_per_layer[lv].append(hs.cpu())
        logits = out.logits[:, :-1, :].to(torch.float32)
        lp = F.log_softmax(logits, dim=-1)
        targets = inp[:, 1:]
        nll = F.nll_loss(lp.reshape(-1, lp.shape[-1]), targets.reshape(-1), reduction="sum")
        total_nll += float(nll.item())
        total_toks += int(targets.numel())
        ref_lps.append(lp.cpu())
        del out, logits
    require_ok(hidden_per_layer is not None, "Empty chunks in _collect_ref_log_probs_chunked")
    stacked_hidden = [torch.cat(parts, dim=0) for parts in hidden_per_layer]  # type: ignore[arg-type]
    return ref_lps, float(math.exp(total_nll / max(total_toks, 1))), stacked_hidden


@torch.no_grad()
def _eval_mean_kl(
    model: Any,
    chunks: torch.Tensor,
    ref_log_probs: list[torch.Tensor],
) -> tuple[float, float]:
    kl_sum = 0.0
    total_nll = 0.0
    total_toks = 0
    for i in range(chunks.shape[0]):
        inp = chunks[i : i + 1]
        logits = model(inp, use_cache=False).logits[:, :-1, :].to(torch.float32)
        log_q = F.log_softmax(logits, dim=-1)
        log_p = ref_log_probs[i]
        p_ref = torch.exp(log_p)
        kl_sum += float((p_ref * (log_p - log_q)).sum().item())
        targets = inp[:, 1:]
        nll = F.nll_loss(log_q.reshape(-1, log_q.shape[-1]), targets.reshape(-1), reduction="sum")
        total_nll += float(nll.item())
        total_toks += int(targets.numel())
        del logits, log_q, p_ref
    return kl_sum / float(max(total_toks, 1)), float(math.exp(total_nll / float(max(total_toks, 1))))


@torch.no_grad()
def run_analytic_controls() -> dict[str, Any]:
    gen = torch.Generator(device="cpu").manual_seed(SEED)
    n_c, l_steps, t_tok, d_dim = 4, 24, 64, 64
    x0 = torch.randn((n_c, t_tok, d_dim), generator=gen, dtype=torch.float64)
    v = torch.randn((n_c, t_tok, d_dim), generator=gen, dtype=torch.float64)
    straight_states = [x0 + (float(lv) / float(l_steps)) * v for lv in range(l_steps + 1)]
    straight_m = compute_trajectory_metrics(straight_states, window_k=WINDOW_K)

    rw_states = [x0]
    cur = x0
    for _ in range(l_steps):
        cur = cur + 0.1 * torch.randn((n_c, t_tok, d_dim), generator=gen, dtype=torch.float64)
        rw_states.append(cur)
    rw_m = compute_trajectory_metrics(rw_states, window_k=WINDOW_K)
    return {
        "straight_line": straight_m["global"],
        "gaussian_random_walk_L24": rw_m["global"],
    }


def main() -> int:
    t0 = time.monotonic()
    torch.manual_seed(SEED)

    home = Path.home()
    qwen_dir = home / QWEN_SNAP_REL
    s49b_dir = home / S49B_REL
    holo_dir = home / HOLO_REL
    s165_path = Path(__file__).resolve().parent.parent / "track-s165-hadwiger-john-siliquant" / "s165_empirical_results.json"

    require_ok(qwen_dir.is_dir(), "Missing cached Qwen2.5-0.5B snapshot")
    require_ok(s49b_dir.is_dir(), "Missing cached s49b_eval directory")
    require_ok(holo_dir.is_dir(), "Missing external HoloSphere-V4 directory")
    require_ok(s165_path.is_file(), "Missing S165 empirical results JSON")

    pins = json.loads((s49b_dir / "pins.json").read_text(encoding="utf-8"))
    wt_test_text = (s49b_dir / "wikitext2_test.txt").read_text(encoding="utf-8")
    py_texts, py_sha256 = _load_python_eval_text()
    s165_data = json.loads(s165_path.read_text(encoding="utf-8"))
    s165_sha256 = sha256_file(s165_path)

    # 1. Analytic controls
    analytic_controls = run_analytic_controls()

    # 2. Load Qwen2.5-0.5B on CPU (float32) & sample held-out chunks
    print("[S172 Q63a] Loading cached Qwen/Qwen2.5-0.5B on CPU...", flush=True)
    tokenizer = AutoTokenizer.from_pretrained(str(qwen_dir), local_files_only=True)
    qwen = AutoModelForCausalLM.from_pretrained(str(qwen_dir), local_files_only=True, dtype=torch.float32)
    qwen.eval()

    chunks, decoded_texts, corpus_meta = _sample_heldout_chunks(tokenizer, wt_test_text, py_texts, SEED)
    corpus_meta["python_stdlib_sha256"] = py_sha256
    corpus_meta["wikitext2_test_sha256"] = pins["wikitext2"]["test_sha256"]
    corpus_meta["s165_results_sha256"] = s165_sha256

    print("[S172 Q63a] Running Qwen2.5-0.5B forward pass for 24-layer trajectory...", flush=True)
    ref_log_probs, base_ppl, q_hidden = _collect_ref_log_probs_chunked(qwen, chunks)

    qwen_metrics = compute_trajectory_metrics(q_hidden, window_k=WINDOW_K)

    # Matched-depth L=6 Qwen2.5-0.5B diagnostics (removing L=6 vs L=24 depth confound)
    qwen_l6_stride4 = compute_trajectory_metrics([q_hidden[i] for i in range(0, 25, 4)], window_k=WINDOW_K)
    qwen_l6_slices = [
        compute_trajectory_metrics(q_hidden[s : s + 7], window_k=WINDOW_K)["global"]
        for s in (0, 6, 12, 18)
    ]

    # 3. Live per-layer 3.0 bpw Block-H4 & RTN single-layer perturbation KL on CPU
    print("[S172 Q63a] Running live 24-layer single-layer 3.0 bpw Block-H4 & RTN KL sweep...", flush=True)
    bh4_16 = _block_hadamard(16, 4)
    mod_map = dict(qwen.named_modules())
    proj_suffixes = (
        "self_attn.q_proj",
        "self_attn.k_proj",
        "self_attn.v_proj",
        "self_attn.o_proj",
        "mlp.gate_proj",
        "mlp.up_proj",
        "mlp.down_proj",
    )
    live_bh4_kl: list[float] = []
    live_bh4_ppl: list[float] = []
    live_rtn_kl: list[float] = []
    live_rtn_ppl: list[float] = []

    for l_idx in range(24):
        layer_mods = [(suf, mod_map[f"model.layers.{l_idx}.{suf}"]) for suf in proj_suffixes]
        orig_w = {suf: mod.weight.detach().clone() for suf, mod in layer_mods}
        try:
            with torch.no_grad():
                for suf, mod in layer_mods:
                    mod.weight.copy_(_quantize_3bpw_group(orig_w[suf], group_size=GROUP_SIZE, q_rot=bh4_16))
                kl_b, ppl_b = _eval_mean_kl(qwen, chunks, ref_log_probs)
                live_bh4_kl.append(kl_b)
                live_bh4_ppl.append(ppl_b)

                for suf, mod in layer_mods:
                    mod.weight.copy_(_quantize_3bpw_group(orig_w[suf], group_size=GROUP_SIZE, q_rot=None))
                kl_r, ppl_r = _eval_mean_kl(qwen, chunks, ref_log_probs)
                live_rtn_kl.append(kl_r)
                live_rtn_ppl.append(ppl_r)
        finally:
            with torch.no_grad():
                for suf, mod in layer_mods:
                    mod.weight.copy_(orig_w[suf])
        print(
            f"  layer {l_idx:02d}: bh4_kl={kl_b:.6f} rtn_kl={kl_r:.6f} "
            f"dx_turn={qwen_metrics['per_layer']['dx_turn_all'][l_idx]:.4f} "
            f"cross={qwen_metrics['per_layer']['streamline_crossing'][l_idx]:.4f}",
            flush=True,
        )

    # Free Qwen2.5-0.5B before loading HoloSphere-V4
    del qwen, q_hidden, ref_log_probs
    torch.cuda.empty_cache() if torch.cuda.is_available() else None

    # 4. Pinned Track S165 3.0 bpw per-layer weighted MSE sensitivity + Spearman correlation
    q_arms = s165_data["models"]["Qwen/Qwen2.5-0.5B"]["arms"]
    sens_series: dict[str, list[float]] = {
        "s165_a2_b30_hmse": [float(v) for v in q_arms["A2_b30_A16_BlockH4_hess"]["layer_weighted_mse_rel"]],
        "s165_b1b_b30_hmse": [float(v) for v in q_arms["B1b_b30_JohnHess_BlockH4_Folded0B"]["layer_weighted_mse_rel"]],
        "s165_a0_b30_hmse": [float(v) for v in q_arms["A0_b30_RTN_unwhitened"]["layer_weighted_mse_rel"]],
        "live_bh4_b30_kl": live_bh4_kl,
        "live_rtn_b30_kl": live_rtn_kl,
    }

    turb_series_24 = {
        "dx_turn_all": qwen_metrics["per_layer"]["dx_turn_all"],
        "state_turn": qwen_metrics["per_layer"]["state_turn"],
        "step_norm_rel": qwen_metrics["per_layer"]["step_norm_rel"],
        "streamline_crossing": qwen_metrics["per_layer"]["streamline_crossing"],
        "streamline_sep_turn": qwen_metrics["per_layer"]["streamline_sep_turn"],
        "log_jac_div": qwen_metrics["per_layer"]["log_jac_div"],
    }

    corr_results: dict[str, dict[str, Any]] = {}
    primary_pairs: list[tuple[str, str]] = [
        ("dx_turn_all", "s165_a2_b30_hmse"),
        ("state_turn", "s165_a2_b30_hmse"),
        ("step_norm_rel", "s165_a2_b30_hmse"),
        ("streamline_crossing", "s165_a2_b30_hmse"),
        ("dx_turn_all", "live_bh4_b30_kl"),
        ("state_turn", "live_bh4_b30_kl"),
        ("step_norm_rel", "live_bh4_b30_kl"),
        ("streamline_crossing", "live_bh4_b30_kl"),
    ]
    primary_p_ge: list[float] = []
    primary_keys: list[str] = []

    for t_name, t_vals in turb_series_24.items():
        for s_name, s_vals in sens_series.items():
            key = f"{t_name}__vs__{s_name}"
            res = spearman_perm_test(t_vals, s_vals, n_perm=N_PERM, seed=SEED)
            corr_results[key] = res
            if (t_name, s_name) in primary_pairs:
                primary_keys.append(key)
                primary_p_ge.append(res["p_perm_ge"])

    # Also test interior 23 layers (l=1..23) for dx_turn_interior
    for s_name, s_vals in sens_series.items():
        key = f"dx_turn_interior_23L__vs__{s_name}"
        corr_results[key] = spearman_perm_test(
            qwen_metrics["per_layer"]["dx_turn_interior"],
            s_vals[1:],
            n_perm=N_PERM,
            seed=SEED,
        )

    holm_p = holm_adjust(primary_p_ge)
    primary_summary: dict[str, Any] = {}
    for k, ph in zip(primary_keys, holm_p):
        r = corr_results[k]
        primary_summary[k] = {
            **r,
            "p_holm_ge": float(ph),
            "passes_kg_a1_raw": bool(r["spearman_rho"] >= 0.50 and r["p_perm_ge"] < 0.01),
            "passes_kg_a1_holm": bool(r["spearman_rho"] >= 0.50 and ph < 0.05),
        }

    # 5. Load real HoloSphere-V4 15M & extract 6-layer Cayley-SU(2) trajectory
    print("[S172 Q63a] Loading real HoloSphere-V4 15M (verify_receipt=True)...", flush=True)
    sys.path.insert(0, str(holo_dir))
    import modeling_holosphere_v4 as m4  # noqa: E402

    holo = m4.HoloSphereV4ForCausalLM.from_pretrained(str(holo_dir), device="cpu", verify_receipt=True)
    syn_info = holo.verify_all_a16_syndromes(strict=True)
    require_ok(syn_info["syndrome_errors"] == 0, f"Non-zero A16 syndromes: {syn_info}")

    byte_chunks_256 = _encode_utf8_byte_chunks(decoded_texts, m4.BOS_ID, 256)
    byte_chunks_512 = _encode_utf8_byte_chunks(decoded_texts, m4.BOS_ID, 512)

    def _run_holo_traj(inp_bytes: torch.Tensor) -> tuple[dict[str, Any], dict[str, Any]]:
        with torch.no_grad():
            x0 = holo.byte_conv(
                m4.h256_bent4_inject_zero_vram(
                    inp_bytes,
                    holo.config.d_model,
                    input_vocab_size=holo.config.input_vocab_size,
                )
            )
            layer_states = [x0]
            sub_states = [x0]
            x = x0
            for i, blk in enumerate(holo.blocks):
                h_gen = blk._feature_space_v_ring(x, gumbel_temp=0.0, step_seed=42 + i * 31)
                sub_states.append(h_gen)
                raw_w = blk.w_omega(h_gen).view(x.shape[0], x.shape[1], blk.d_model // 4, 3)
                w_su2 = m4.bounded_cayley_omega(
                    raw_w * blk.omega_scale.view(1, 1, blk.d_model // 4, 1), r_max=8.0
                ).view(x.shape[0], x.shape[1], blk.n_heads, 8, 3)
                y_cell_f32, _, _ = m4.chunk32_sfast_fp32_reference(h_gen.float(), w_su2.float(), blk.w_q_fast.float())
                h_cell = m4.safe_unit_norm(blk.w_cell_out(y_cell_f32.to(x.dtype)), dim=-1, eps=1e-6)
                x_cell = m4.safe_unit_norm(h_gen + blk.alpha_cell.abs() * (h_cell - h_gen), dim=-1, eps=1e-6)
                sub_states.append(x_cell)
                h_mlp = m4.safe_unit_norm(blk.ffn(x_cell), dim=-1, eps=1e-6)
                x = m4.safe_unit_norm(x_cell + blk.alpha_mlp.abs() * (h_mlp - x_cell), dim=-1, eps=1e-6)
                sub_states.append(x)
                layer_states.append(x)
        return (
            compute_trajectory_metrics(layer_states, window_k=WINDOW_K),
            compute_trajectory_metrics(sub_states, window_k=WINDOW_K),
        )

    holo_256_layers, holo_256_substeps = _run_holo_traj(byte_chunks_256)
    holo_512_layers, _ = _run_holo_traj(byte_chunks_512)

    # Evaluate Kill Gates KG-A1 and KG-A2 honestly (Law 4)
    # KG-A1: any preregistered primary pair reaches rho >= 0.50 & p_perm_ge < 0.01
    kg_a1_s165_pass = any(
        primary_summary[k]["passes_kg_a1_raw"]
        for k in primary_keys
        if k.endswith("__vs__s165_a2_b30_hmse")
    )
    kg_a1_live_pass = any(
        primary_summary[k]["passes_kg_a1_raw"]
        for k in primary_keys
        if k.endswith("__vs__live_bh4_b30_kl")
    )
    kg_a1_any_primary_pass = any(v["passes_kg_a1_raw"] for v in primary_summary.values())
    kg_a1_any_holm_pass = any(v["passes_kg_a1_holm"] for v in primary_summary.values())

    # KG-A2: HoloSphere-V4 strictly lower tortuosity & curvature than Qwen2.5-0.5B
    # Compare across global E_BB, T_lam, T_sph, and local mean_dx_turn_all vs BOTH full 24L Qwen AND matched-depth 6L Qwen stride-4
    hg = holo_256_layers["global"]
    qg = qwen_metrics["global"]
    qs4 = qwen_l6_stride4["global"]
    qslice_means = {
        mkey: sum(sl[mkey] for sl in qwen_l6_slices) / len(qwen_l6_slices)
        for mkey in ("E_BB_mean", "T_lam_mean", "T_sph_mean", "mean_dx_turn_all", "mean_streamline_crossing")
    }

    kg_a2_checks = {
        "holo_E_BB_lt_qwen_24L": hg["E_BB_mean"] < qg["E_BB_mean"],
        "holo_T_lam_lt_qwen_24L": hg["T_lam_mean"] < qg["T_lam_mean"],
        "holo_T_sph_lt_qwen_24L": hg["T_sph_mean"] < qg["T_sph_mean"],
        "holo_dx_turn_lt_qwen_24L": hg["mean_dx_turn_all"] < qg["mean_dx_turn_all"],
        "holo_E_BB_lt_qwen_L6_stride4": hg["E_BB_mean"] < qs4["E_BB_mean"],
        "holo_T_lam_lt_qwen_L6_stride4": hg["T_lam_mean"] < qs4["T_lam_mean"],
        "holo_T_sph_lt_qwen_L6_stride4": hg["T_sph_mean"] < qs4["T_sph_mean"],
        "holo_dx_turn_lt_qwen_L6_stride4": hg["mean_dx_turn_all"] < qs4["mean_dx_turn_all"],
        "holo_E_BB_lt_qwen_L6_slice_mean": hg["E_BB_mean"] < qslice_means["E_BB_mean"],
        "holo_T_lam_lt_qwen_L6_slice_mean": hg["T_lam_mean"] < qslice_means["T_lam_mean"],
        "holo_T_sph_lt_qwen_L6_slice_mean": hg["T_sph_mean"] < qslice_means["T_sph_mean"],
        "holo_dx_turn_lt_qwen_L6_slice_mean": hg["mean_dx_turn_all"] < qslice_means["mean_dx_turn_all"],
    }

    kg_a1_verdict = "PASS" if (kg_a1_any_primary_pass and kg_a1_any_holm_pass) else "KILL_FALSIFIED"
    kg_a2_core_pass = (
        kg_a2_checks["holo_T_lam_lt_qwen_24L"]
        and kg_a2_checks["holo_E_BB_lt_qwen_24L"]
        and kg_a2_checks["holo_dx_turn_lt_qwen_24L"]
        and kg_a2_checks["holo_T_lam_lt_qwen_L6_stride4"]
    )
    kg_a2_verdict = "PASS" if kg_a2_core_pass else "KILL_FALSIFIED"

    elapsed_s = round(time.monotonic() - t0, 3)
    out = {
        "schema": "aletheia.s172.exp_q63a_results.v1",
        "track_id": "TRACK-S172",
        "experiment_id": "EXP-Q63a",
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "cpu_only": True,
        "seed": SEED,
        "n_permutations": N_PERM,
        "wall_clock_sec": elapsed_s,
        "corpora": corpus_meta,
        "analytic_controls": analytic_controls,
        "qwen25_05b": {
            "base_float32_ppl": base_ppl,
            "full_24L": qwen_metrics,
            "matched_L6_stride4": qwen_l6_stride4,
            "matched_L6_contiguous_slices": qwen_l6_slices,
            "matched_L6_contiguous_slice_means": qslice_means,
            "live_3bpw_single_layer": {
                "bh4_kl": live_bh4_kl,
                "bh4_ppl": live_bh4_ppl,
                "rtn_kl": live_rtn_kl,
                "rtn_ppl": live_rtn_ppl,
            },
            "pinned_s165_layer_weighted_mse_rel": {
                "A2_b30_A16_BlockH4_hess": sens_series["s165_a2_b30_hmse"],
                "B1b_b30_JohnHess_BlockH4_Folded0B": sens_series["s165_b1b_b30_hmse"],
                "A0_b30_RTN_unwhitened": sens_series["s165_a0_b30_hmse"],
            },
        },
        "holosphere_v4_15m": {
            "a16_syndrome_check": syn_info,
            "seq256_layers6": holo_256_layers,
            "seq256_substeps18": holo_256_substeps,
            "seq512_layers6": holo_512_layers,
        },
        "correlations": {
            "primary_matrix": primary_summary,
            "all_pairs": corr_results,
        },
        "kill_gates": {
            "KG-A1": {
                "verdict": kg_a1_verdict,
                "s165_a2_pass_raw": kg_a1_s165_pass,
                "live_bh4_kl_pass_raw": kg_a1_live_pass,
                "any_primary_raw_pass": kg_a1_any_primary_pass,
                "any_primary_holm_pass": kg_a1_any_holm_pass,
            },
            "KG-A2": {
                "verdict": kg_a2_verdict,
                "checks": kg_a2_checks,
            },
        },
    }

    out_path = Path(__file__).resolve().parent / "exp_q63a_results.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[S172 Q63a] DONE in {elapsed_s}s -> {out_path.name}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
