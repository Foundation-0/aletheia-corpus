"""KG-335F Stage-1 Component Ablations for EIM-1 Daughter Tricks -> CrystalSpec 1-Layer Drafter.

Isolates EVERY architectural trick excavated from live Daughter weights/JS:
  1. HalfShift-K (per-head 1-step shifted keys k_t = [k_{t-1}[:d_h/2], k_t[d_h/2:]])
  2. Shared-Ptr (Head-0 shared joint vocab+pointer softmax, 0 extra params, Astra KG-335D arm)
  3. Dedicated PostBlock-Shift-Ptr (faithful Daughter post-MLP low-rank r=32 shifted pointer)
  4. Analytic LogPower-Pos (b_h(d) = c_h - alpha_h * ln(2 if d==0 else d), 0 pos params)
  5. Factored-Emb (W_word + W_meaning @ D_0 using frozen target-like descriptor basis, foldable)
  6. Partition-Balanced Frozen Unigram-Prior (B[w] = ln(V * p_unigram(w)), sum exp(B) == V)

CPU-only ($0.00), deterministic, R4 3-mode clean, 0 bare asserts.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import statistics
import sys
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
import torch
from torch import nn
from torch.nn import functional as F

HERE = Path(__file__).resolve().parent
DEFAULT_OUT = HERE / "KG335F_RESULTS.json"

VOCAB = 64        # 0..47 content (8 groups x 6 tokens), 48..55 syntax/ops, 56..60 task tags, 61..63 pad/spare
D_MODEL = 64
N_HEADS = 2
D_HEAD = D_MODEL // N_HEADS  # 32
TRAIN_CTX = 21    # mode(1) + history(20)
MAX_POS = 26      # mode(1) + history(20) + cue(1) + 3 teacher-forced targets = 25 (26 safe)
SEEDS = (33511, 33512, 33513)
STEPS = 360
BATCH = 40        # 8 examples per task x 5 tasks
TEST_N = 1024

TASKS = (
    "induction_unique",
    "code_ambig_recency",
    "semantic_rare_zipf",
    "fresh_rule_nocopy",
    "prose_zipf_null",
)

ARMS = (
    "A0_std",
    "A1_halfshift",
    "A2_ptr_shared",
    "A3_halfshift_ptr_shared",
    "A4_ptr_postblock_shift",
    "A5_full_shift_postptr",
    "A6_logpower_shift_ptr",
    "A7_factored_emb_E0",
    "A8_unigram_prior",
    "A9_daughter_combo",
    "A10_postptr_logpower_only",
    "A11_crystalspec_optimal",
)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def setup_deterministic() -> None:
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.set_default_device("cpu")
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "" and not torch.cuda.is_initialized(),
          "KG-335F must run CPU-only")
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
          "R4 violation: bare assert detected")


def build_frozen_descriptors_and_zipf() -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Build non-leaky frozen descriptor matrix D_0 [32, VOCAB] (modeling frozen Qwen3-4B E_0)
    and Zipfian probabilities for semantic/prose tasks.

    Content tokens 0..47 form 8 semantic groups (g = tok // 6, 6 tokens/group: 0..2 frequent, 3..5 rare).
    D_0 encodes noisy group identity + random token-specific orthogonal variation (NO transition-rule leak!).
    """
    g = torch.Generator().manual_seed(335999)
    # 8 group prototypes in R^32 + small random per-token noise, column-normalized to norm 1.0, row-centered
    group_vecs = torch.randn(32, 8, generator=g)
    group_vecs = group_vecs / group_vecs.norm(dim=0, keepdim=True)
    D = torch.randn(32, VOCAB, generator=g) * 0.25
    for tok in range(48):
        grp = tok // 6
        D[:, tok] = 0.85 * group_vecs[:, grp] + 0.25 * D[:, tok]
    # Normalize columns to L2 norm 1.5 (Daughter semantic prior scale) and row-center
    D = D / D.norm(dim=0, keepdim=True).clamp_min(1e-6) * 1.5
    D = D - D.mean(dim=1, keepdim=True)

    # Zipfian weights over 0..47 (s = 1.15)
    ranks = torch.arange(1, 49, dtype=torch.float32)
    zipf_48 = (1.0 / ranks.pow(1.15))
    zipf_48 = zipf_48 / zipf_48.sum()

    # For semantic_rare_zipf: within each group of 6 tokens, first 3 get 92% train mass, last 3 (rare tail) get 8%!
    group_train_p = torch.tensor([0.38, 0.32, 0.22, 0.03, 0.03, 0.02], dtype=torch.float32)
    return D, zipf_48, group_train_p


def make_batch(n: int, task_idx: int, g: torch.Generator, zipf_48: torch.Tensor,
               group_train_p: torch.Tensor, eval_rare: bool = False, hist_len: int = 20) -> torch.Tensor:
    """Returns [n, 1 + hist_len + 5]: [mode, history(hist_len), cue, target_0..target_3]."""
    mode = torch.full((n, 1), 56 + task_idx, dtype=torch.long)

    if task_idx == 0:
        # 0: induction_unique (works for hist_len=20 or hist_len=40!)
        pool = torch.rand(n, 48, generator=g).argsort(dim=1)
        history = pool[:, :hist_len]
        start = torch.randint(hist_len - 4, (n, 1), generator=g)
        answer = history.gather(1, start + torch.arange(5))
        return torch.cat([mode, history, answer], dim=1)

    if task_idx == 1:
        # 1: code_ambig_recency — 4 statements `var = fn arg ;` where the queried var appears TWICE
        # with DIFFERENT (fn, arg) bindings; must copy the MOST RECENT binding!
        check(hist_len == 20, "code_ambig_recency expects hist_len=20")
        pool = torch.rand(n, 48, generator=g).argsort(dim=1)
        # Pick 3 distinct vars + 4 distinct args
        v0, v1, v2 = pool[:, 0], pool[:, 1], pool[:, 2]
        args = pool[:, 3:7]
        fns = 49 + torch.randint(4, (n, 4), generator=g)  # 49..52
        # Place the repeated var v0 at an early slot (0 or 1) and a late slot (2 or 3)
        early = torch.randint(2, (n,), generator=g)
        late = 2 + torch.randint(2, (n,), generator=g)
        block = torch.empty(n, 4, 5, dtype=torch.long)
        # Fill default vars
        var_mat = torch.stack([v1, v2, v1, v2], dim=1)
        ar = torch.arange(n)
        var_mat[ar, early] = v0
        var_mat[ar, late] = v0
        block[:, :, 0] = var_mat
        block[:, :, 1] = 48  # '='
        block[:, :, 2] = fns
        block[:, :, 3] = args
        block[:, :, 4] = 53  # ';'
        history = block.reshape(n, 20)
        # Cue is v0; answer MUST be the LATE binding!
        answer = block[ar, late, :]  # [v0, '=', fn_late, arg_late, ';']
        return torch.cat([mode, history, answer], dim=1)

    if task_idx == 2:
        # 2: semantic_rare_zipf — next token depends on semantic group g(t) -> (g(t)+1) mod 8,
        # emitting canonical head token 6*g_next + 0 (deterministic target given group of cue!).
        # In TRAIN: cue mostly uses frequent members (0..2) of group, rare tail (3..5) only 8%.
        # In EVAL (eval_rare=True): cue uses ONLY rare tail members (3..5) of each group!
        grp_start = torch.randint(8, (n, 1), generator=g)
        seq_grps = (grp_start + torch.arange(5)) % 8  # [n, 5]
        # History: random filler tokens from 0..47 drawn from Zipf
        hist_idx = torch.multinomial(zipf_48, n * hist_len, replacement=True, generator=g).view(n, hist_len)
        if eval_rare:
            # Cue is a rare tail member (offset 3, 4, or 5) of grp_start!
            cue_off = 3 + torch.randint(3, (n, 1), generator=g)
        else:
            cue_off = torch.multinomial(group_train_p, n, replacement=True, generator=g).view(n, 1)
        cue = seq_grps[:, :1] * 6 + cue_off
        # Targets 0..3: predictable canonical representative (offset 0) of next 4 groups!
        targets = seq_grps[:, 1:] * 6
        answer = torch.cat([cue, targets], dim=1)
        return torch.cat([mode, hist_idx, answer], dim=1)

    if task_idx == 3:
        # 3: fresh_rule_nocopy — exact (x + 7) mod 48, answers strictly excluded from history
        pool = torch.rand(n, 48, generator=g).argsort(dim=1)
        answer = (pool[:, :1] + 7 * torch.arange(5)) % 48
        ok = (pool[:, :, None] != answer[:, None, :]).all(dim=-1)
        history = pool[ok].view(n, 43)[:, :hist_len]
        return torch.cat([mode, history, answer], dim=1)

    # 4: prose_zipf_null — pure i.i.d. Zipfian non-copy stream (no copy, no arithmetic rule)
    all_toks = torch.multinomial(zipf_48, n * (hist_len + 5), replacement=True, generator=g).view(n, hist_len + 5)
    return torch.cat([mode, all_toks], dim=1)


def estimate_unigram_prior(train_batches: list[torch.Tensor]) -> torch.Tensor:
    """Compute Daughter's exact partition-balanced unigram log-prior:
    B[w] = ln(V * (count[w] + 0.5) / Z), guaranteed sum_w exp(B[w]) == VOCAB!
    """
    counts = torch.full((VOCAB,), 0.5, dtype=torch.float64)
    for b in train_batches:
        targets = b[:, -4:].reshape(-1)
        counts.scatter_add_(0, targets, torch.ones_like(targets, dtype=torch.float64))
    probs = counts / counts.sum()
    bias = torch.log(VOCAB * probs).to(torch.float32)
    check(abs(float(bias.exp().sum()) - VOCAB) < 1e-3, "unigram prior partition balance failed")
    return bias


def build_logpower_bias(q_len: int, k_len: int, alphas: tuple[float, ...], c0s: tuple[float, ...]) -> torch.Tensor:
    """Exact Daughter analytic power-law recency bias:
    b_h(now, then) = c0_h - alpha_h * ln(2 if d == 0 else d), for then <= now, -inf for then > now.
    Returns [len(alphas), q_len, k_len] for the last q_len query positions of a k_len sequence.
    """
    q_pos = torch.arange(k_len - q_len, k_len, dtype=torch.long)[:, None]  # [q_len, 1]
    k_pos = torch.arange(k_len, dtype=torch.long)[None, :]                 # [1, k_len]
    d = q_pos - k_pos                                                      # [q_len, k_len]
    causal_ok = d >= 0
    eff_d = torch.where(d == 0, torch.full_like(d, 2), d.clamp_min(1)).to(torch.float32)
    log_d = torch.log(eff_d)
    out = []
    for a, c0 in zip(alphas, c0s):
        mat = c0 - a * log_d
        mat = mat.masked_fill(~causal_ok, -torch.inf)
        out.append(mat)
    return torch.stack(out, dim=0)


def rms_norm(x: torch.Tensor) -> torch.Tensor:
    return x * torch.rsqrt(x.pow(2).mean(dim=-1, keepdim=True) + 1e-6)


class DaughterAblationDrafter(nn.Module):
    """Unified 1-layer drafter supporting orthogonal toggles for every Daughter mechanism."""

    def __init__(self, arm: str, frozen_D: torch.Tensor, frozen_unigram_bias: torch.Tensor):
        super().__init__()
        self.arm = arm
        # Exact boolean flags per arm
        self.use_halfshift = arm in (
            "A1_halfshift", "A3_halfshift_ptr_shared", "A5_full_shift_postptr",
            "A6_logpower_shift_ptr", "A8_unigram_prior", "A9_daughter_combo",
        )
        self.use_shared_ptr = arm in (
            "A2_ptr_shared", "A3_halfshift_ptr_shared", "A6_logpower_shift_ptr", "A8_unigram_prior",
        )
        self.use_postblock_ptr = arm in (
            "A4_ptr_postblock_shift", "A5_full_shift_postptr", "A9_daughter_combo",
            "A10_postptr_logpower_only", "A11_crystalspec_optimal",
        )
        self.use_logpower_attn = arm in ("A6_logpower_shift_ptr", "A9_daughter_combo")
        self.use_logpower_ptr = arm in (
            "A6_logpower_shift_ptr", "A9_daughter_combo",
            "A10_postptr_logpower_only", "A11_crystalspec_optimal",
        )
        self.use_factored_emb = arm in ("A7_factored_emb_E0", "A9_daughter_combo", "A11_crystalspec_optimal")
        self.use_unigram_prior_frozen = arm in ("A8_unigram_prior", "A9_daughter_combo")
        self.use_unigram_prior_init = arm in ("A11_crystalspec_optimal",)

        self.register_buffer("D0", frozen_D.clone())               # [32, VOCAB]
        self.register_buffer("unigram_b", frozen_unigram_bias.clone())  # [VOCAB]

        self.emb_word = nn.Embedding(VOCAB, D_MODEL)
        if self.use_factored_emb:
            self.in_meaning = nn.Linear(32, D_MODEL, bias=False)
            self.out_meaning = nn.Linear(32, D_MODEL, bias=False)
            nn.init.normal_(self.in_meaning.weight, std=0.05)
            nn.init.normal_(self.out_meaning.weight, std=0.05)
        else:
            self.in_meaning = None
            self.out_meaning = None

        if not self.use_logpower_attn:
            self.pos = nn.Parameter(torch.randn(MAX_POS, D_MODEL) * 0.1)
        else:
            self.pos = None

        self.qkv = nn.Linear(D_MODEL, 3 * D_MODEL, bias=False)
        self.o_proj = nn.Linear(D_MODEL, D_MODEL, bias=False)
        self.ff = nn.Sequential(
            nn.Linear(D_MODEL, 2 * D_MODEL),
            nn.GELU(),
            nn.Linear(2 * D_MODEL, D_MODEL),
        )
        self.out_word = nn.Linear(D_MODEL, VOCAB, bias=not self.use_unigram_prior_frozen)
        if self.use_unigram_prior_init:
            with torch.no_grad():
                self.out_word.bias.copy_(frozen_unigram_bias)

        # Dedicated low-rank r=32 post-block shifted pointer (faithful Daughter design, tiny param cost!)
        if self.use_postblock_ptr:
            self.ptr_rank = 32
            self.ptr_q = nn.Linear(D_MODEL, self.ptr_rank, bias=False)
            self.ptr_k = nn.Linear(D_MODEL, self.ptr_rank, bias=False)
        else:
            self.ptr_rank = 0
            self.ptr_q = None
            self.ptr_k = None

    def _input_emb(self, ids: torch.Tensor) -> torch.Tensor:
        e = self.emb_word(ids)
        if self.use_factored_emb:
            # D0[:, ids] -> [32, B, T] -> [B, T, 32]
            d_tok = self.D0[:, ids].permute(1, 2, 0)
            e = e + self.in_meaning(d_tok)
        return e

    def _vocab_logits(self, h_final: torch.Tensor) -> torch.Tensor:
        logits = self.out_word(h_final)
        if self.use_factored_emb:
            # E_out_mean = out_meaning(D0.T) -> [VOCAB, D_MODEL]
            e_out_mean = self.out_meaning(self.D0.transpose(0, 1))
            logits = logits + F.linear(h_final, e_out_mean)
        if self.use_unigram_prior_frozen:
            logits = logits + self.unigram_b
        return logits

    def forward(self, ids: torch.Tensor, queries: int = 4) -> torch.Tensor:
        b, t = ids.shape
        x = self._input_emb(ids)
        if not self.use_logpower_attn:
            idx = torch.arange(t, device=ids.device).clamp_max(MAX_POS - 1)
            x = x + self.pos[idx]

        h_in = rms_norm(x)
        q, k_raw, v = self.qkv(h_in).chunk(3, dim=-1)
        qh = q.reshape(b, t, N_HEADS, D_HEAD).transpose(1, 2)  # [B, H, T, Dh]
        kh = k_raw.reshape(b, t, N_HEADS, D_HEAD).transpose(1, 2)
        vh = v.reshape(b, t, N_HEADS, D_HEAD).transpose(1, 2)

        if self.use_halfshift:
            half = D_HEAD // 2
            prev = F.pad(kh[:, :, :-1, :half], (0, 0, 1, 0))
            kh = torch.cat([prev, kh[:, :, :, half:]], dim=-1)

        scores = (qh[:, :, -queries:, :] @ kh.transpose(-2, -1)) / math.sqrt(D_HEAD)
        if self.use_logpower_attn:
            # Exact Daughter head slopes: H0 local (-2.5), H1 global (-0.7), self-penalty d=0->2
            pb = build_logpower_bias(queries, t, (2.5, 0.7), (0.0, 0.0))
            scores = scores + pb.unsqueeze(0)
        else:
            mask = torch.ones(queries, t, dtype=torch.bool).triu(t - queries + 1)
            scores = scores.masked_fill(mask, -torch.inf)

        att = scores.softmax(dim=-1) @ vh
        att_cat = att.transpose(1, 2).reshape(b, queries, D_MODEL)
        h_q = x[:, -queries:, :] + self.o_proj(att_cat)
        h_q = h_q + self.ff(rms_norm(h_q))
        h_final = rms_norm(h_q)

        vocab_logits = self._vocab_logits(h_final)

        if not self.use_shared_ptr and not self.use_postblock_ptr:
            return vocab_logits.log_softmax(dim=-1)

        if self.use_shared_ptr:
            ptr_scores = scores[:, 0, :, :]  # [B, queries, T]
            if self.use_logpower_ptr:
                pb_ptr = build_logpower_bias(queries, t, (0.45,), (0.7,))[0]
                raw_dot = (qh[:, 0, -queries:, :] @ kh[:, 0].transpose(-2, -1)) / math.sqrt(D_HEAD)
                ptr_scores = raw_dot + pb_ptr.unsqueeze(0)
        else:
            # Dedicated post-block shifted pointer over FULL sequence's post-block states!
            att_all_scores = (qh @ kh.transpose(-2, -1)) / math.sqrt(D_HEAD)
            if self.use_logpower_attn:
                pb_all = build_logpower_bias(t, t, (2.5, 0.7), (0.0, 0.0))
                att_all_scores = att_all_scores + pb_all.unsqueeze(0)
            else:
                mask_all = torch.ones(t, t, dtype=torch.bool).triu(1)
                att_all_scores = att_all_scores.masked_fill(mask_all, -torch.inf)
            att_all = (att_all_scores.softmax(dim=-1) @ vh).transpose(1, 2).reshape(b, t, D_MODEL)
            h_all = x + self.o_proj(att_all)
            h_all = h_all + self.ff(rms_norm(h_all))
            h_all_norm = rms_norm(h_all)

            pq = self.ptr_q(h_all_norm[:, -queries:, :])  # [B, queries, r]
            pk_raw = self.ptr_k(h_all_norm)               # [B, T, r]
            phalf = self.ptr_rank // 2
            pk = torch.cat([F.pad(pk_raw[:, :-1, :phalf], (0, 0, 1, 0)), pk_raw[:, :, phalf:]], dim=-1)
            ptr_scores = (pq @ pk.transpose(-2, -1)) / math.sqrt(self.ptr_rank)
            if self.use_logpower_ptr:
                pb_ptr = build_logpower_bias(queries, t, (0.45,), (0.7,))[0]
                ptr_scores = ptr_scores + pb_ptr.unsqueeze(0)
            else:
                mask = torch.ones(queries, t, dtype=torch.bool).triu(t - queries + 1)
                ptr_scores = ptr_scores.masked_fill(mask, -torch.inf)

        joint = torch.cat([vocab_logits, ptr_scores], dim=-1).softmax(dim=-1)
        prob = joint[:, :, :VOCAB].scatter_add(
            2, ids[:, None, :].expand(-1, queries, -1), joint[:, :, VOCAB:]
        )
        return prob.clamp_min(1e-35).log()


@torch.no_grad()
def evaluate_task(model: DaughterAblationDrafter, data: torch.Tensor) -> dict:
    lp = model(data[:, :-1], queries=4)
    gold = data[:, -4:]
    check(bool(torch.isfinite(lp).all()) and float((lp.exp().sum(-1) - 1.0).abs().max()) < 1e-4,
          f"invalid log-probs in {model.arm}")
    hits = lp.argmax(dim=-1).eq(gold)
    lengths = hits.long().cumprod(dim=1).sum(dim=1)
    # Cross-check free-running greedy rollout (guarantees 0 future leakage!)
    ctx = data[:, :-4]
    for _ in range(4):
        pred = model(ctx, queries=1).squeeze(1).argmax(dim=-1, keepdim=True)
        ctx = torch.cat([ctx, pred], dim=1)
    free = ctx[:, -4:].eq(gold).long().cumprod(dim=1).sum(dim=1)
    check(torch.equal(free, lengths), f"free-running rollout mismatch in {model.arm}")
    nll = -lp.gather(-1, gold[..., None]).double().squeeze(-1)
    return {
        "first_acc": float(hits[:, 0].double().mean().item()),
        "all_acc": float(hits.double().mean().item()),
        "first_nll": float(nll[:, 0].mean().item()),
        "mean_nll": float(nll.mean().item()),
        "tau": float(1.0 + lengths.double().mean().item()),
    }


def crystalspec_overhead_table() -> dict:
    """Exact FLOPs, trainable parameter, and KV-byte overhead for dropping Daughter tricks
    into CrystalSpec's Qwen3-4B ManifoldTreeDrafter (hidden=2560, inter=5120, n_taps=3,
    n_heads=4, draft_vocab=16384, group=128).
    """
    H = 2560
    INTER = 2 * H
    N_TAPS = 3
    HEADS = 4
    V_DRAFT = 16384
    base_params = (
        N_TAPS * H * H          # fuse
        + H * (3 * H)           # qkv
        + H * H                 # o
        + H * (2 * INTER)       # gate_up
        + INTER * H             # down
        + H * V_DRAFT           # head
    )
    # 1-token decode GEMM FLOPs = 2 * base_params + attention dot/v (4 * H * T)
    def decode_flops(T: int) -> int:
        return 2 * base_params + 4 * H * T

    base_kv_bytes_per_pos = 2 * H * 2  # K + V in FP16

    def entry(extra_params: int, extra_flops_512: int, extra_flops_2048: int,
              extra_kv_per_pos: int, extra_kv_fixed: int, notes: str) -> dict:
        return {
            "extra_trainable_params": extra_params,
            "param_overhead_pct": round(100.0 * extra_params / base_params, 4),
            "flops_overhead_T512_pct": round(100.0 * extra_flops_512 / decode_flops(512), 4),
            "flops_overhead_T2048_pct": round(100.0 * extra_flops_2048 / decode_flops(2048), 4),
            "extra_kv_bytes_per_pos": extra_kv_per_pos,
            "kv_overhead_per_pos_pct": round(100.0 * extra_kv_per_pos / base_kv_bytes_per_pos, 4),
            "extra_kv_bytes_per_branch_fixed": extra_kv_fixed,
            "notes": notes,
        }

    r128 = 128
    r64 = 64
    return {
        "crystalspec_qwen3_4b_base": {
            "hidden": H, "inter": INTER, "n_taps": N_TAPS, "n_heads": HEADS,
            "draft_vocab": V_DRAFT, "trainable_params": base_params,
            "decode_flops_T512": decode_flops(512),
            "decode_flops_T2048": decode_flops(2048),
            "kv_bytes_per_pos_fp16": base_kv_bytes_per_pos,
        },
        "HalfShift_K_per_head": entry(
            0, 0, 0, 0, H,  # H/2 FP16 = H bytes per active branch for prev raw K half
            "Exact drop-in; stores 1 raw K_half (2.5 KB) per active tree branch, 0 per history pos.",
        ),
        "Shared_Ptr_Head0": entry(
            0, 2 * 512, 2 * 2048, 0, 0,
            "Reuses Head-0 attention scores; joint softmax + scatter_add over history token IDs.",
        ),
        "PostBlock_Shift_Ptr_r64": entry(
            2 * H * r64, 4 * H * r64 + 2 * r64 * 512, 4 * H * r64 + 2 * r64 * 2048,
            r64 * 2, r64,
            "Dedicated post-MLP shifted pointer (FP16 r=64): <0.3% params/FLOPs, 128 B/pos KV.",
        ),
        "PostBlock_Shift_Ptr_r128_W4": entry(
            2 * H * r128, 4 * H * r128 + 2 * r128 * 512, 4 * H * r128 + 2 * r128 * 2048,
            r128 * 2, r128,
            "W4 g128-compatible post-MLP shifted pointer (r=128): 0.515% params, 0.556% FLOPs@512.",
        ),
        "LogPower_Pos_analytic": entry(
            0, HEADS * 512, HEADS * 2048, 0, 0,
            "Zero-param power-law recency bias -alpha_h*ln(2 if d==0 else d) via 1D L1 LUT.",
        ),
        "Unigram_Prior_balanced": entry(
            0, V_DRAFT, V_DRAFT, 0, 0,
            "Frozen B[w]=ln(V_draft*p_uni(w)) with sum exp(B)==V_draft; 32 KB buffer, 0.006% FLOPs.",
        ),
        "Factored_Emb_E0_folded": entry(
            0, 0, 0, 0, 0,
            "Train W_head = W_word + E0[vocab_map] @ W_meaning^T; fold offline before W4 pack -> 0% decode cost!",
        ),
    }


def main() -> None:
    setup_deterministic()
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_OUT

    D0, zipf_48, group_train_p = build_frozen_descriptors_and_zipf()

    # Build deterministic held-out test sets (shared across ALL seeds and ALL arms!)
    test_sets = {}
    for ti, tname in enumerate(TASKS):
        tg = torch.Generator().manual_seed(335800 + ti)
        eval_rare = (tname == "semantic_rare_zipf")
        test_sets[tname] = make_batch(TEST_N, ti, tg, zipf_48, group_train_p, eval_rare=eval_rare, hist_len=20)
    # 2x length extrapolation test (hist_len=40 vs trained hist_len=20!)
    test_extrap_2x = make_batch(TEST_N, 0, torch.Generator().manual_seed(335899), zipf_48, group_train_p, hist_len=40)

    runs = []
    for seed in SEEDS:
        rng = torch.Generator().manual_seed(seed + 10000)
        per_task = BATCH // len(TASKS)
        train_batches = [
            torch.cat([make_batch(per_task, ti, rng, zipf_48, group_train_p, eval_rare=False, hist_len=20)
                       for ti in range(len(TASKS))], dim=0)
            for _ in range(STEPS)
        ]
        uni_bias = estimate_unigram_prior(train_batches)

        for arm in ARMS:
            torch.manual_seed(seed)
            model = DaughterAblationDrafter(arm, D0, uni_bias)
            opt = torch.optim.AdamW(model.parameters(), lr=0.003, weight_decay=0.01, foreach=False)
            for data in train_batches:
                opt.zero_grad(set_to_none=True)
                lp = model(data[:, :-1], queries=4)
                loss = -lp.gather(-1, data[:, -4:, None]).mean()
                loss.backward()
                nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
                opt.step()
            model.eval()
            metrics = {tname: evaluate_task(model, test_sets[tname]) for tname in TASKS}
            metrics["extrap_2x_induction"] = evaluate_task(model, test_extrap_2x)
            n_params = sum(p.numel() for p in model.parameters())
            runs.append({
                "seed": seed,
                "arm": arm,
                "trainable_params": n_params,
                "metrics": metrics,
            })
            print(
                f"seed={seed} {arm:<24} params={n_params:5d} "
                f"ind={metrics['induction_unique']['tau']:.3f} "
                f"code={metrics['code_ambig_recency']['tau']:.3f} "
                f"rare={metrics['semantic_rare_zipf']['tau']:.3f} "
                f"rule={metrics['fresh_rule_nocopy']['tau']:.3f} "
                f"null_nll={metrics['prose_zipf_null']['mean_nll']:.3f} "
                f"ext2x={metrics['extrap_2x_induction']['tau']:.3f}",
                flush=True,
            )

    all_tasks = list(TASKS) + ["extrap_2x_induction"]
    means = {}
    for tname in all_tasks:
        means[tname] = {}
        for arm in ARMS:
            sub = [r["metrics"][tname] for r in runs if r["arm"] == arm]
            means[tname][arm] = {
                k: round(statistics.mean(m[k] for m in sub), 6)
                for k in ("first_acc", "all_acc", "first_nll", "mean_nll", "tau")
            }

    # Exact 2x2 synergy decomposition: HalfShift-K x Copy-Pointer (A0, A1, A2, A3)
    synergy_2x2 = {}
    for tname in all_tasks:
        t0 = means[tname]["A0_std"]["tau"]
        t1 = means[tname]["A1_halfshift"]["tau"]
        t2 = means[tname]["A2_ptr_shared"]["tau"]
        t3 = means[tname]["A3_halfshift_ptr_shared"]["tau"]
        n0 = means[tname]["A0_std"]["mean_nll"]
        n1 = means[tname]["A1_halfshift"]["mean_nll"]
        n2 = means[tname]["A2_ptr_shared"]["mean_nll"]
        n3 = means[tname]["A3_halfshift_ptr_shared"]["mean_nll"]
        synergy_2x2[tname] = {
            "delta_shift_only_tau": round(t1 - t0, 6),
            "delta_ptr_only_tau": round(t2 - t0, 6),
            "delta_combined_tau": round(t3 - t0, 6),
            "interaction_synergy_tau": round((t3 - t0) - ((t1 - t0) + (t2 - t0)), 6),
            "delta_shift_only_nll": round(n1 - n0, 6),
            "delta_ptr_only_nll": round(n2 - n0, 6),
            "delta_combined_nll": round(n3 - n0, 6),
            "interaction_synergy_nll": round((n3 - n0) - ((n1 - n0) + (n2 - n0)), 6),
        }

    # Exact prose_zipf_null theoretical entropy floor H(zipf_48)
    zipf_entropy = float(-(zipf_48.double() * zipf_48.double().log()).sum().item())

    payload = {
        "config": {
            "vocab": VOCAB, "d_model": D_MODEL, "n_heads": N_HEADS, "d_head": D_HEAD,
            "steps": STEPS, "batch": BATCH, "test_n": TEST_N, "seeds": list(SEEDS),
            "torch_version": str(torch.__version__),
            "prose_zipf_entropy_floor_nats": round(zipf_entropy, 6),
        },
        "test_hashes": {
            **{k: sha(v.numpy().tobytes()) for k, v in test_sets.items()},
            "extrap_2x_induction": sha(test_extrap_2x.numpy().tobytes()),
        },
        "arm_params": {arm: next(r["trainable_params"] for r in runs if r["arm"] == arm) for arm in ARMS},
        "means": means,
        "synergy_2x2_halfshift_x_pointer": synergy_2x2,
        "crystalspec_overhead": crystalspec_overhead_table(),
        "runs": runs,
    }
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    out_path.write_text(text, encoding="utf-8")
    print(f"\nWROTE {out_path} SHA256={sha(text.encode('utf-8'))}")


if __name__ == "__main__":
    main()
