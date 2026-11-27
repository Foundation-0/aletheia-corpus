#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S171 Arm 2 (EXP-Q61b): Lossless Two-Stage Speculative Decoding + Fail-Fast Prefix Reuse.

Live RTX 3080 (sm_86) Stage-1 Rapid Kill-Gate on REAL cached checkpoints:
  - Stage-1 Drafter: Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw
  - Target A: Qwen2.5-1.5B (BF16)
  - Target B: Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw
  - Held-out Prompts: 4 WikiText-2 test paragraphs + 4 Python stdlib/NumPy code excerpts (eval.bin)
  - Plus Track S163 zero-switch ternary tile skip ratio & sm_86 GEMV microbench.
"""

from __future__ import annotations

import ctypes
import gc
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Any, Dict, List, Tuple

import pyarrow.parquet as pq
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer, DynamicCache, StaticCache

GEN_NEW_TOKENS = 64
MAX_CACHE_LEN = 512
DRAFT_KS = (2, 4, 6)
FAIL_FAST_MARGINS = (0.5, 1.0, 1.5, 2.0)
KILL_GATE_SPEEDUP = 1.25
KILL_GATE_VRAM_GIB = 7.5
S163_SKIP_FRACTIONS = (0.0, 193.0 / 864.0, 0.35, 0.50)

_S163_TERNARY_CU = r"""
#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <cstdint>

namespace s171_s163 {

__device__ __forceinline__ float warp_sum_32(float v) {
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        v += __shfl_down_sync(0xFFFFFFFFu, v, off);
    }
    return v;
}

__device__ __forceinline__ int pack4_s8(int a, int b, int c, int d) {
    return ((a & 0xFF) | ((b & 0xFF) << 8) | ((c & 0xFF) << 16) | ((d & 0xFF) << 24));
}

__device__ __forceinline__ int dp4a_s32(int a, int b, int c) {
    int out;
    asm("dp4a.s32.s32 %0, %1, %2, %3;" : "=r"(out) : "r"(a), "r"(b), "r"(c));
    return out;
}

// Ternary switch s in {-1, 0, +1} per 16-weight A_16 tile (zero payload mutation):
//   s ==  0 => skip tile (0 HBM weight load, 0 H_4 butterfly, 0 dp4a)
//   s == +1 => +scale * H_4(c) . x
//   s == -1 => -scale * H_4(c) . x
__global__ void a16_blockh4_ternary_skip_gemv_sm86(
    const uint64_t* __restrict__ packed,
    const __half* __restrict__ scales,
    const int8_t* __restrict__ switch_mask,
    const int4* __restrict__ x_i8,
    float x_scale,
    float* __restrict__ y,
    int M,
    int K,
    int use_skip
) {
    int warp_id = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    int lane = threadIdx.x & 31;
    if (warp_id >= M) return;

    const int n_blk16 = K >> 4;
    const uint64_t* row_p = packed + (size_t)warp_id * n_blk16;
    const __half* row_s = scales + (size_t)warp_id * (K >> 5);
    const int8_t* row_m = switch_mask + (size_t)warp_id * n_blk16;

    float acc = 0.0f;
    for (int b = lane; b < n_blk16; b += 32) {
        int sw = use_skip ? (int)__ldg(row_m + b) : 1;
        if (sw == 0) continue;

        uint64_t w64 = __ldg(row_p + b);
        int4 xv = __ldg(x_i8 + b);
        int idot = 0;
        #pragma unroll
        for (int g = 0; g < 4; ++g) {
            uint32_t nibs = (uint32_t)(w64 >> (g * 16));
            int c0 = ((int)(nibs & 0xFu) << 28) >> 28;
            int c1 = ((int)((nibs >> 4) & 0xFu) << 28) >> 28;
            int c2 = ((int)((nibs >> 8) & 0xFu) << 28) >> 28;
            int c3 = ((int)((nibs >> 12) & 0xFu) << 28) >> 28;
            int s01 = c0 + c1, d01 = c0 - c1;
            int s23 = c2 + c3, d23 = c2 - c3;
            int wp = pack4_s8(s01 + s23, d01 + d23, s01 - s23, d01 - d23);
            int xp = (g == 0) ? xv.x : ((g == 1) ? xv.y : ((g == 2) ? xv.z : xv.w));
            idot = dp4a_s32(wp, xp, idot);
        }
        float sc = 0.5f * __half2float(__ldg(row_s + (b >> 1))) * x_scale * (float)sw;
        acc = fmaf((float)idot, sc, acc);
    }
    acc = warp_sum_32(acc);
    if (lane == 0) y[warp_id] = acc;
}

} // namespace s171_s163

extern "C" int launch_s163_ternary_gemv_sm86(
    const void* packed,
    const void* scales,
    const void* switch_mask,
    const void* x_i8,
    float x_scale,
    void* y,
    int M,
    int K,
    int use_skip,
    void* stream
) {
    int warps_per_blk = 4;
    int threads = warps_per_blk * 32;
    int blocks = (M + warps_per_blk - 1) / warps_per_blk;
    cudaStream_t st = static_cast<cudaStream_t>(stream);
    s171_s163::a16_blockh4_ternary_skip_gemv_sm86<<<blocks, threads, 0, st>>>(
        static_cast<const uint64_t*>(packed),
        static_cast<const __half*>(scales),
        static_cast<const int8_t*>(switch_mask),
        static_cast<const int4*>(x_i8),
        x_scale,
        static_cast<float*>(y),
        M,
        K,
        use_skip
    );
    return static_cast<int>(cudaGetLastError());
}
"""


def _require(cond: bool, code: str, msg: str) -> None:
    if cond is not True:
        raise RuntimeError(f"[{code}] {msg}")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _load_heldout_prompts(tokenizer: Any) -> List[Dict[str, Any]]:
    hf_hub = Path.home() / ".cache" / "huggingface" / "hub"
    wt_snaps = sorted((hf_hub / "datasets--Salesforce--wikitext" / "snapshots").glob("*/wikitext-2-raw-v1/test-00000-of-00001.parquet"))
    _require(len(wt_snaps) >= 1, "WIKITEXT_MISSING", "Cached WikiText-2 test parquet not found")
    wt_path = wt_snaps[0]
    tbl = pq.read_table(str(wt_path))
    wt_paras = [t.strip() for t in tbl["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 280]
    _require(len(wt_paras) >= 20, "WIKITEXT_SHORT", "Insufficient WikiText-2 paragraphs")

    hf_rel = Path(os.environ.get("ALETHEIA_HF_RELEASES", str(Path.home() / "hf-releases")))
    eval_bin = hf_rel / "holosphere-v3-flagship-corpus" / "eval.bin"
    _require(eval_bin.is_file(), "EVAL_BIN_MISSING", "Cached Python eval.bin not found")
    py_text = eval_bin.read_bytes().decode("utf-8", errors="ignore")
    py_chunks = [c.strip() for c in py_text.split("\ndef ") if len(c.strip()) >= 240]
    _require(len(py_chunks) >= 6, "PYTHON_CHUNKS_SHORT", "Insufficient Python chunks in eval.bin")

    prompts: List[Dict[str, Any]] = []
    # 4 held-out WikiText-2 prompts (~80 prompt tokens each)
    for idx, p_idx in enumerate((0, 5, 11, 17)):
        text = wt_paras[p_idx]
        ids = tokenizer.encode(text, add_special_tokens=False)[:80]
        prompts.append({"name": f"wikitext2_test_{idx}", "domain": "wikitext2", "token_ids": ids})
    # 4 held-out Python stdlib/NumPy code prompts (~80 prompt tokens each)
    for idx, c_idx in enumerate((2, 3, 4, 5)):
        text = "def " + py_chunks[c_idx]
        ids = tokenizer.encode(text, add_special_tokens=False)[:80]
        prompts.append({"name": f"python_eval_{idx}", "domain": "python", "token_ids": ids})
    return prompts


class CudaGraphCausalRunner:
    """Zero-allocation StaticCache + explicit 4D causal mask CUDAGraph runner for Qwen2/Siliquant."""

    def __init__(
        self,
        model: Any,
        max_cache_len: int,
        q_lens: Tuple[int, ...],
        device: torch.device,
        mask_dtype: torch.dtype = torch.bfloat16,
    ) -> None:
        self.model = model
        self.max_cache_len = int(max_cache_len)
        self.device = device
        self.cache = StaticCache(config=model.config, max_cache_len=self.max_cache_len)
        self.arange_k = torch.arange(self.max_cache_len, device=device, dtype=torch.long).view(1, 1, 1, self.max_cache_len)
        self.neg_inf = torch.tensor(torch.finfo(mask_dtype).min, dtype=mask_dtype, device=device)
        self.zero_bf = torch.tensor(0.0, dtype=mask_dtype, device=device)
        self.graphs: Dict[int, Dict[str, Any]] = {}

        # Trigger lazy weight dequantization & cache allocation once on dummy prompt
        dummy = torch.tensor([[1, 2, 3, 4]], dtype=torch.long, device=device)
        pos0 = torch.arange(4, device=device, dtype=torch.long)
        with torch.no_grad():
            _ = self.model(dummy, cache=self.cache, cache_position=pos0, use_cache=True)
        torch.cuda.synchronize(device)

        cap_stream = torch.cuda.Stream(device=device)
        for ql in q_lens:
            s_in = torch.zeros((1, ql), dtype=torch.long, device=device)
            s_pos = torch.arange(4, 4 + ql, dtype=torch.long, device=device)
            s_pos2d = s_pos.unsqueeze(0)
            s_mask = torch.where(self.arange_k <= s_pos.view(1, 1, ql, 1), self.zero_bf, self.neg_inf).contiguous()
            with torch.no_grad():
                with torch.cuda.stream(cap_stream):
                    for _ in range(2):
                        self.set_seq_len(4)
                        _ = self.model(
                            s_in,
                            cache=self.cache,
                            cache_position=s_pos,
                            position_ids=s_pos2d,
                            attention_mask=s_mask,
                            use_cache=True,
                        )
                cap_stream.synchronize()
                self.set_seq_len(4)
                g = torch.cuda.CUDAGraph()
                with torch.cuda.graph(g, stream=cap_stream):
                    out = self.model(
                        s_in,
                        cache=self.cache,
                        cache_position=s_pos,
                        position_ids=s_pos2d,
                        attention_mask=s_mask,
                        use_cache=True,
                    )
                    logits = out.logits
                cap_stream.synchronize()
            self.graphs[ql] = {"graph": g, "s_in": s_in, "s_pos": s_pos, "s_mask": s_mask, "logits": logits}
        self.cache.reset()
        torch.cuda.synchronize(device)

    def set_seq_len(self, seq_len: int) -> None:
        for layer in self.cache.layers:
            if hasattr(layer, "cumulative_length"):
                if isinstance(layer.cumulative_length, int):
                    layer.cumulative_length = int(seq_len)
                else:
                    layer.cumulative_length.fill_(int(seq_len))

    @torch.no_grad()
    def prefill(self, prompt_ids: torch.Tensor) -> torch.Tensor:
        self.cache.reset()
        seq_len = int(prompt_ids.shape[1])
        pos = torch.arange(seq_len, device=self.device, dtype=torch.long)
        out = self.model(prompt_ids, cache=self.cache, cache_position=pos, position_ids=pos.unsqueeze(0), use_cache=True)
        return out.logits

    @torch.no_grad()
    def step_graph(self, token_ids_2d: torch.Tensor, start_pos: int) -> torch.Tensor:
        ql = int(token_ids_2d.shape[1])
        entry = self.graphs[ql]
        entry["s_in"].copy_(token_ids_2d)
        if ql == 1:
            entry["s_pos"].fill_(start_pos)
        else:
            entry["s_pos"].copy_(torch.arange(start_pos, start_pos + ql, device=self.device, dtype=torch.long))
        entry["s_mask"].copy_(torch.where(self.arange_k <= entry["s_pos"].view(1, 1, ql, 1), self.zero_bf, self.neg_inf))
        entry["graph"].replay()
        return entry["logits"]

    def snapshot_prefix_kv(self, prefix_len: int) -> List[Tuple[torch.Tensor, torch.Tensor]]:
        snaps: List[Tuple[torch.Tensor, torch.Tensor]] = []
        for layer in self.cache.layers:
            snaps.append((layer.keys[:, :, :prefix_len, :].clone(), layer.values[:, :, :prefix_len, :].clone()))
        return snaps

    def restore_prefix_kv(self, snaps: List[Tuple[torch.Tensor, torch.Tensor]]) -> None:
        prefix_len = int(snaps[0][0].shape[2])
        for layer, (k_s, v_s) in zip(self.cache.layers, snaps):
            layer.keys[:, :, :prefix_len, :].copy_(k_s, non_blocking=True)
            layer.values[:, :, :prefix_len, :].copy_(v_s, non_blocking=True)
        self.set_seq_len(prefix_len)


@torch.no_grad()
def _run_target_only_baseline(
    target_runner: CudaGraphCausalRunner,
    prompt_ids: torch.Tensor,
    n_new: int,
    device: torch.device,
) -> Tuple[List[int], float, float]:
    l0 = int(prompt_ids.shape[1])
    tok_buf = torch.empty((1, 1), dtype=torch.long, device=device)
    torch.cuda.synchronize(device)
    t_all0 = time.perf_counter()
    logits0 = target_runner.prefill(prompt_ids)
    first_tok = int(logits0[0, -1].argmax().item())
    torch.cuda.synchronize(device)
    t_dec0 = time.perf_counter()

    emitted: List[int] = [first_tok]
    cur_pos = l0
    for _ in range(n_new - 1):
        tok_buf.fill_(emitted[-1])
        lg = target_runner.step_graph(tok_buf, cur_pos)
        emitted.append(int(lg[0, -1].argmax().item()))
        cur_pos += 1
    torch.cuda.synchronize(device)
    t_end = time.perf_counter()
    return emitted, (t_end - t_dec0), (t_end - t_all0)


@torch.no_grad()
def _run_speculative_decode(
    draft_runner: CudaGraphCausalRunner,
    target_runner: CudaGraphCausalRunner,
    prompt_ids: torch.Tensor,
    n_new: int,
    draft_k: int,
    fail_fast_margin: float | None,
    device: torch.device,
) -> Dict[str, Any]:
    l0 = int(prompt_ids.shape[1])
    tok1_buf = torch.empty((1, 1), dtype=torch.long, device=device)
    tok2_buf = torch.empty((1, 2), dtype=torch.long, device=device)
    ver_bufs = {q: torch.empty((1, q), dtype=torch.long, device=device) for q in range(2, draft_k + 2)}

    torch.cuda.synchronize(device)
    t_all0 = time.perf_counter()
    t_lg0 = target_runner.prefill(prompt_ids)
    _ = draft_runner.prefill(prompt_ids)
    last_verified = int(t_lg0[0, -1].argmax().item())
    torch.cuda.synchronize(device)
    t_dec0 = time.perf_counter()

    emitted: List[int] = [last_verified]
    cur_len = l0
    draft_pending: List[int] = [last_verified]
    draft_cache_len = l0

    total_drafted = 0
    total_accepted = 0
    total_rounds = 0
    total_early_truncs = 0

    while len(emitted) < n_new:
        rem = n_new - len(emitted)
        k_max_round = min(draft_k, rem)
        if k_max_round <= 0:
            break

        # Stage-1: Draft 1..k_max_round tokens with optional fail-fast margin truncation
        draft_toks: List[int] = []
        for d_idx in range(k_max_round):
            if d_idx == 0:
                if len(draft_pending) == 1:
                    tok1_buf.fill_(draft_pending[0])
                    d_lg = draft_runner.step_graph(tok1_buf, draft_cache_len)
                    draft_cache_len += 1
                else:
                    tok2_buf[0, 0] = draft_pending[0]
                    tok2_buf[0, 1] = draft_pending[1]
                    d_lg = draft_runner.step_graph(tok2_buf, draft_cache_len)
                    draft_cache_len += 2
            else:
                tok1_buf.fill_(draft_toks[-1])
                d_lg = draft_runner.step_graph(tok1_buf, draft_cache_len)
                draft_cache_len += 1

            last_d_lg = d_lg[0, -1]
            if fail_fast_margin is not None and d_idx < k_max_round - 1:
                top2_v, top2_i = torch.topk(last_d_lg, 2)
                d_tok = int(top2_i[0].item())
                margin = float((top2_v[0] - top2_v[1]).item())
                draft_toks.append(d_tok)
                if margin < fail_fast_margin:
                    total_early_truncs += 1
                    break
            else:
                draft_toks.append(int(last_d_lg.argmax().item()))

        k_eff = len(draft_toks)
        total_drafted += k_eff
        total_rounds += 1

        # Stage-2: Single-pass target verification of [last_verified, d_0, ..., d_{k_eff-1}]
        v_len = k_eff + 1
        vb = ver_bufs[v_len]
        vb[0, 0] = last_verified
        for j, dt in enumerate(draft_toks):
            vb[0, j + 1] = dt
        v_lg = target_runner.step_graph(vb, cur_len)
        t_preds = v_lg[0].argmax(dim=-1).tolist()

        # Lossless greedy accept/reject + zero-copy StaticCache prefix rollback
        n_acc = 0
        while n_acc < k_eff and t_preds[n_acc] == draft_toks[n_acc]:
            n_acc += 1
        total_accepted += n_acc

        if n_acc < k_eff:
            # Mismatch at j = n_acc: accept draft_toks[:n_acc] + exact target token t_preds[n_acc]
            for j in range(n_acc):
                if len(emitted) < n_new:
                    emitted.append(draft_toks[j])
            corr_tok = int(t_preds[n_acc])
            if len(emitted) < n_new:
                emitted.append(corr_tok)
            new_len = cur_len + 1 + n_acc
            cur_len = new_len
            draft_cache_len = new_len
            target_runner.set_seq_len(new_len)
            draft_runner.set_seq_len(new_len)
            last_verified = corr_tok
            draft_pending = [corr_tok]
        else:
            # All k_eff draft tokens accepted + exact bonus token t_preds[k_eff]
            for dt in draft_toks:
                if len(emitted) < n_new:
                    emitted.append(dt)
            bonus_tok = int(t_preds[k_eff])
            if len(emitted) < n_new:
                emitted.append(bonus_tok)
            cur_len = cur_len + k_eff + 1
            # draft_cache_len currently equals old_cur_len + k_eff; missing draft_toks[-1] + bonus_tok
            draft_cache_len = cur_len - 1
            last_verified = bonus_tok
            draft_pending = [draft_toks[-1], bonus_tok]

    torch.cuda.synchronize(device)
    t_end = time.perf_counter()
    return {
        "tokens": emitted,
        "decode_s": t_end - t_dec0,
        "total_s": t_end - t_all0,
        "drafted": total_drafted,
        "accepted": total_accepted,
        "rounds": total_rounds,
        "early_truncs": total_early_truncs,
    }


def _run_suite_for_target(
    suite_name: str,
    draft_runner: CudaGraphCausalRunner,
    target_model: Any,
    prompts: List[Dict[str, Any]],
    device: torch.device,
    mask_dtype: torch.dtype = torch.bfloat16,
) -> Dict[str, Any]:
    target_runner = CudaGraphCausalRunner(
        target_model,
        max_cache_len=MAX_CACHE_LEN,
        q_lens=(1, 2, 3, 4, 5, 6, 7),
        device=device,
        mask_dtype=mask_dtype,
    )

    # Verify eager DynamicCache parity against CUDAGraph baseline on prompt 0
    p0_ids = torch.tensor([prompts[0]["token_ids"]], dtype=torch.long, device=device)
    with torch.no_grad():
        dc = DynamicCache()
        out0 = target_model(p0_ids, cache=dc, use_cache=True)
        eager_toks = [int(out0.logits[0, -1].argmax().item())]
        for _ in range(GEN_NEW_TOKENS - 1):
            out0 = target_model(torch.tensor([[eager_toks[-1]]], device=device), cache=dc, use_cache=True)
            eager_toks.append(int(out0.logits[0, -1].argmax().item()))

    # Warmup 1 prompt on baseline and speculative
    _ = _run_target_only_baseline(target_runner, p0_ids, 16, device)
    _ = _run_speculative_decode(draft_runner, target_runner, p0_ids, 16, 4, None, device)

    # 1. Target-only Baseline across all 8 real prompts
    base_tokens_by_prompt: List[List[int]] = []
    base_dec_s = 0.0
    base_tot_s = 0.0
    for pr in prompts:
        p_ids = torch.tensor([pr["token_ids"]], dtype=torch.long, device=device)
        toks, d_s, t_s = _run_target_only_baseline(target_runner, p_ids, GEN_NEW_TOKENS, device)
        base_tokens_by_prompt.append(toks)
        base_dec_s += d_s
        base_tot_s += t_s

    eager_vs_cg_match_p0 = base_tokens_by_prompt[0] == eager_toks
    total_gen_toks = len(prompts) * GEN_NEW_TOKENS
    base_decode_tok_s = (len(prompts) * (GEN_NEW_TOKENS - 1)) / base_dec_s
    base_e2e_tok_s = total_gen_toks / base_tot_s

    # 2. Speculative configs: fixed draft_k in {2, 4, 6} + fail-fast truncation (k_max=6, margin in {0.5, 1.0, 1.5})
    configs: List[Tuple[str, int, float | None]] = [
        (f"fixed_k{k}", k, None) for k in DRAFT_KS
    ] + [
        (f"failfast_k6_m{str(m).replace('.', 'p')}", 6, m) for m in FAIL_FAST_MARGINS
    ]

    spec_results: Dict[str, Any] = {}
    for cfg_name, dk, ff_m in configs:
        dec_s = 0.0
        tot_s = 0.0
        n_drafted = 0
        n_accepted = 0
        n_rounds = 0
        n_truncs = 0
        exact_tok_matches = 0
        exact_prompt_matches = 0
        domain_stats: Dict[str, Dict[str, int]] = {
            "wikitext2": {"drafted": 0, "accepted": 0, "matches": 0, "total": 0},
            "python": {"drafted": 0, "accepted": 0, "matches": 0, "total": 0},
        }
        for p_idx, pr in enumerate(prompts):
            p_ids = torch.tensor([pr["token_ids"]], dtype=torch.long, device=device)
            res = _run_speculative_decode(draft_runner, target_runner, p_ids, GEN_NEW_TOKENS, dk, ff_m, device)
            dec_s += res["decode_s"]
            tot_s += res["total_s"]
            n_drafted += res["drafted"]
            n_accepted += res["accepted"]
            n_rounds += res["rounds"]
            n_truncs += res["early_truncs"]
            ref = base_tokens_by_prompt[p_idx]
            matches = sum(1 for a, b in zip(res["tokens"], ref) if a == b)
            exact_tok_matches += matches
            if res["tokens"] == ref:
                exact_prompt_matches += 1
            dom = pr["domain"]
            domain_stats[dom]["drafted"] += res["drafted"]
            domain_stats[dom]["accepted"] += res["accepted"]
            domain_stats[dom]["matches"] += matches
            domain_stats[dom]["total"] += GEN_NEW_TOKENS

        dec_tok_s = (len(prompts) * (GEN_NEW_TOKENS - 1)) / dec_s
        e2e_tok_s = total_gen_toks / tot_s
        alpha = n_accepted / max(1, n_drafted)
        spec_results[cfg_name] = {
            "draft_k": dk,
            "fail_fast_margin": ff_m,
            "decode_tok_per_s": round(dec_tok_s, 2),
            "decode_ms_per_tok": round(1000.0 / dec_tok_s, 3),
            "e2e_tok_per_s": round(e2e_tok_s, 2),
            "decode_speedup_vs_target_only_x": round(dec_tok_s / base_decode_tok_s, 4),
            "e2e_speedup_vs_target_only_x": round(e2e_tok_s / base_e2e_tok_s, 4),
            "acceptance_rate_alpha": round(alpha, 4),
            "wikitext2_alpha": round(domain_stats["wikitext2"]["accepted"] / max(1, domain_stats["wikitext2"]["drafted"]), 4),
            "python_alpha": round(domain_stats["python"]["accepted"] / max(1, domain_stats["python"]["drafted"]), 4),
            "mean_tokens_per_round": round((len(prompts) * (GEN_NEW_TOKENS - 1)) / max(1, n_rounds), 3),
            "total_drafted": n_drafted,
            "total_accepted": n_accepted,
            "total_rounds": n_rounds,
            "early_truncations": n_truncs,
            "exact_token_match_count": exact_tok_matches,
            "total_tokens": total_gen_toks,
            "exact_token_match_pct": round(100.0 * exact_tok_matches / total_gen_toks, 4),
            "exact_prompt_matches": f"{exact_prompt_matches}/{len(prompts)}",
            "bit_exact_100pct": exact_tok_matches == total_gen_toks,
        }

    # 3. Shared-Prefix KV Cache Reuse microbench (256-token shared prefix across 2 queries)
    long_prefix = (prompts[0]["token_ids"] + prompts[1]["token_ids"] + prompts[4]["token_ids"])[:224]
    pref_t = torch.tensor([long_prefix], dtype=torch.long, device=device)
    torch.cuda.synchronize(device)
    e0, e1 = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
    e0.record()
    lg_cold = target_runner.prefill(pref_t)
    e1.record()
    torch.cuda.synchronize(device)
    cold_prefill_ms = float(e0.elapsed_time(e1))
    kv_snap = target_runner.snapshot_prefix_kv(len(long_prefix))
    kv_snap_bytes = sum(int(k.numel() * k.element_size() + v.numel() * v.element_size()) for k, v in kv_snap)

    # Restore KV snapshot and verify next-token exact equivalence vs cold prefill
    restore_ms_list: List[float] = []
    for _ in range(20):
        target_runner.cache.reset()
        torch.cuda.synchronize(device)
        e0.record()
        target_runner.restore_prefix_kv(kv_snap)
        e1.record()
        torch.cuda.synchronize(device)
        restore_ms_list.append(float(e0.elapsed_time(e1)))
    restore_ms_sorted = sorted(restore_ms_list)
    restore_med_ms = restore_ms_sorted[len(restore_ms_sorted) // 2]

    next_tok_cold = int(lg_cold[0, -1].argmax().item())
    tok1 = torch.tensor([[next_tok_cold]], dtype=torch.long, device=device)
    lg_after_restore = target_runner.step_graph(tok1, len(long_prefix)).clone()
    _ = target_runner.prefill(pref_t)
    lg_after_cold = target_runner.step_graph(tok1, len(long_prefix)).clone()
    kv_restore_max_err = float((lg_after_restore - lg_after_cold).abs().max().item())

    del kv_snap, target_runner
    gc.collect()
    torch.cuda.empty_cache()

    best_cfg = max(spec_results.items(), key=lambda kv: kv[1]["decode_speedup_vs_target_only_x"])
    return {
        "suite_name": suite_name,
        "eager_vs_cudagraph_p0_64tok_exact": eager_vs_cg_match_p0,
        "baseline_target_only": {
            "decode_tok_per_s": round(base_decode_tok_s, 2),
            "decode_ms_per_tok": round(1000.0 / base_decode_tok_s, 3),
            "e2e_tok_per_s": round(base_e2e_tok_s, 2),
            "total_tokens": total_gen_toks,
        },
        "speculative_configs": spec_results,
        "best_config_name": best_cfg[0],
        "best_decode_speedup_x": best_cfg[1]["decode_speedup_vs_target_only_x"],
        "best_e2e_speedup_x": best_cfg[1]["e2e_speedup_vs_target_only_x"],
        "best_bit_exact_100pct": best_cfg[1]["bit_exact_100pct"],
        "shared_prefix_kv_reuse_T224": {
            "prefix_tokens": len(long_prefix),
            "cold_prefill_ms": round(cold_prefill_ms, 3),
            "kv_restore_d2d_median_ms": round(restore_med_ms, 4),
            "prefill_speedup_x": round(cold_prefill_ms / max(1e-6, restore_med_ms), 2),
            "kv_snapshot_bytes": kv_snap_bytes,
            "restore_max_abs_err": kv_restore_max_err,
        },
    }


def _run_s163_ternary_tile_skip_audit(draft_model: Any, device: torch.device) -> Dict[str, Any]:
    """Audit real A_16 tile zero density & benchmark Track S163 ternary switch tile-skip GEMV on sm_86."""
    # 1. Inspect real packed A_16 layers of Qwen2.5-0.5B-Siliquant for exact-zero 16-weight tiles
    total_tiles = 0
    exact_zero_tiles = 0
    sample_m = 4864
    sample_k = 896
    for mod in draft_model.modules():
        if hasattr(mod, "qquot") and hasattr(mod, "qham11") and hasattr(mod, "in_features"):
            m_dim = int(mod.out_features)
            k_dim = int(mod.in_features)
            n_blk16 = m_dim * (k_dim // 16)
            total_tiles += n_blk16
            # Check exact zero tiles via dequantized weight blocks (zero syndrome already verified)
            w_deq = mod.dequantize(dtype=torch.float32, verify_syndrome=False).reshape(n_blk16, 16)
            exact_zero_tiles += int((w_deq.abs().amax(dim=-1) == 0.0).sum().item())

    # 2. Benchmark Track S163 ternary switch s in {-1, 0, +1} tile-skip GEMV on real Qwen2.5-1.5B MLP shape (8960 x 1536)
    M, K = 8960, 1536
    n_blk16 = K // 16
    gen = torch.Generator(device="cpu").manual_seed(20261127)
    # Build valid A_16 words (all-zero LSBs is valid codeword 0x0000 with syndrome 0, non-zero upper nibbles)
    nibs_even = (torch.randint(-3, 4, (M, n_blk16, 16), generator=gen, dtype=torch.int64) * 2) & 0xF
    shifts = torch.arange(16, dtype=torch.int64) * 4
    packed_cpu = (nibs_even << shifts.view(1, 1, 16)).sum(dim=-1)
    packed_gpu = packed_cpu.to(device=device, dtype=torch.int64).contiguous()
    scales_gpu = torch.full((M, K // 32), 0.125, dtype=torch.float16, device=device).contiguous()
    x_i8_gpu = torch.randint(-63, 64, (K,), generator=gen, dtype=torch.int8).to(device=device).contiguous()
    y_gpu = torch.empty((M,), dtype=torch.float32, device=device)

    with tempfile.TemporaryDirectory(prefix="s171_s163_build_") as tmpdir:
        cu_path = Path(tmpdir) / "s163_ternary.cu"
        so_path = Path(tmpdir) / "libs163_ternary.so"
        cu_path.write_text(_S163_TERNARY_CU, encoding="utf-8")
        proc = subprocess.run(
            ["nvcc", "-O3", "-std=c++17", "-arch=sm_86", "--shared", "-Xcompiler", "-fPIC", str(cu_path), "-o", str(so_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        _require(proc.returncode == 0, "S163_NVCC_FAIL", proc.stderr[-800:])
        lib = ctypes.CDLL(str(so_path))
        p = ctypes.c_void_p
        lib.launch_s163_ternary_gemv_sm86.argtypes = [p, p, p, p, ctypes.c_float, p, ctypes.c_int, ctypes.c_int, ctypes.c_int, p]
        lib.launch_s163_ternary_gemv_sm86.restype = ctypes.c_int

        s_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(device).cuda_stream))
        e0, e1 = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)

        # Verify exact reversibility (+1 -> -1 -> +1 and +1 -> 0 -> +1) on GPU with 0.0 drift!
        mask_pos = torch.ones((M, n_blk16), dtype=torch.int8, device=device)
        mask_neg = torch.full((M, n_blk16), -1, dtype=torch.int8, device=device)
        mask_zero = torch.zeros((M, n_blk16), dtype=torch.int8, device=device)

        def _launch(mask_t: torch.Tensor, use_skip: int) -> None:
            rc = lib.launch_s163_ternary_gemv_sm86(
                ctypes.c_void_p(packed_gpu.data_ptr()),
                ctypes.c_void_p(scales_gpu.data_ptr()),
                ctypes.c_void_p(mask_t.data_ptr()),
                ctypes.c_void_p(x_i8_gpu.data_ptr()),
                1.0 / 64.0,
                ctypes.c_void_p(y_gpu.data_ptr()),
                M,
                K,
                use_skip,
                s_ptr,
            )
            _require(rc == 0, "S163_LAUNCH", f"rc={rc}")

        _launch(mask_pos, 1)
        torch.cuda.synchronize(device)
        y_pos = y_gpu.clone()
        _launch(mask_neg, 1)
        torch.cuda.synchronize(device)
        y_neg = y_gpu.clone()
        _launch(mask_zero, 1)
        torch.cuda.synchronize(device)
        y_zero = y_gpu.clone()
        _launch(mask_pos, 1)
        torch.cuda.synchronize(device)
        y_restored = y_gpu.clone()

        neg_err = float((y_neg + y_pos).abs().max().item())
        zero_err = float(y_zero.abs().max().item())
        restore_err = float((y_restored - y_pos).abs().max().item())

        # Dense baseline (use_skip=0)
        for _ in range(30):
            _launch(mask_pos, 0)
        torch.cuda.synchronize(device)
        e0.record()
        for _ in range(200):
            _launch(mask_pos, 0)
        e1.record()
        torch.cuda.synchronize(device)
        dense_us = float(e0.elapsed_time(e1)) * 1000.0 / 200.0

        skip_bench: Dict[str, Any] = {}
        for frac in S163_SKIP_FRACTIONS:
            # Structured row-block skip mask (warp-coherent 32-tile chunks) vs unstructured random tile skip
            r_unstruct = torch.rand((M, n_blk16), generator=gen)
            m_unstruct = torch.where(r_unstruct < frac, torch.zeros_like(r_unstruct, dtype=torch.int8), torch.ones_like(r_unstruct, dtype=torch.int8)).to(device=device)
            r_row = torch.rand((M, 1), generator=gen).expand(M, n_blk16)
            m_warp = torch.where(r_row < frac, torch.zeros_like(r_row, dtype=torch.int8), torch.ones_like(r_row, dtype=torch.int8)).to(device=device)

            for _ in range(20):
                _launch(m_unstruct, 1)
            torch.cuda.synchronize(device)
            e0.record()
            for _ in range(200):
                _launch(m_unstruct, 1)
            e1.record()
            torch.cuda.synchronize(device)
            unstruct_us = float(e0.elapsed_time(e1)) * 1000.0 / 200.0

            for _ in range(20):
                _launch(m_warp, 1)
            torch.cuda.synchronize(device)
            e0.record()
            for _ in range(200):
                _launch(m_warp, 1)
            e1.record()
            torch.cuda.synchronize(device)
            warp_us = float(e0.elapsed_time(e1)) * 1000.0 / 200.0

            label = f"skip_{round(frac * 100, 2)}pct"
            skip_bench[label] = {
                "target_skip_ratio": round(frac, 4),
                "actual_unstruct_skip_ratio": round(float((m_unstruct == 0).float().mean().item()), 4),
                "actual_warp_coherent_skip_ratio": round(float((m_warp == 0).float().mean().item()), 4),
                "unstruct_us": round(unstruct_us, 2),
                "unstruct_speedup_vs_dense_x": round(dense_us / unstruct_us, 3),
                "warp_coherent_us": round(warp_us, 2),
                "warp_coherent_speedup_vs_dense_x": round(dense_us / warp_us, 3),
            }

    return {
        "real_qwen05b_a16_total_tiles": total_tiles,
        "real_qwen05b_a16_natural_exact_zero_tiles": exact_zero_tiles,
        "real_qwen05b_a16_natural_zero_ratio": round(exact_zero_tiles / max(1, total_tiles), 6),
        "gemv_shape": [M, K],
        "dense_a16_gemv_us": round(dense_us, 2),
        "ternary_switch_negation_max_abs_err": neg_err,
        "ternary_switch_zero_max_abs_err": zero_err,
        "ternary_switch_restore_max_abs_err": restore_err,
        "skip_ratio_sweep": skip_bench,
    }


def run_arm2(out_json: Path, dtype_name: str = "bfloat16", run_s163: bool = True) -> Dict[str, Any]:
    _require(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "CUDA GPU required")
    _require(dtype_name in ("bfloat16", "float16"), "DTYPE_INVALID", f"Unsupported dtype={dtype_name}")
    run_dtype = torch.bfloat16 if dtype_name == "bfloat16" else torch.float16
    device = torch.device("cuda:0")
    torch.cuda.set_device(device)
    torch.cuda.init()
    # Disable reduced-precision BF16/FP16 reduction so GEMV (q=1) and GEMM (q=k+1) accumulate in FP32
    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction = False
    torch.cuda.reset_peak_memory_stats(device)
    t_start = time.perf_counter()

    hf_rel = Path(os.environ.get("ALETHEIA_HF_RELEASES", str(Path.home() / "hf-releases")))
    hf_hub = Path.home() / ".cache" / "huggingface" / "hub"
    draft_dir = hf_rel / "Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw"
    target_sq_dir = hf_rel / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
    t15_snaps = sorted((hf_hub / "models--Qwen--Qwen2.5-1.5B" / "snapshots").iterdir())
    _require(len(t15_snaps) >= 1, "QWEN15_BF16_MISSING", "Cached Qwen2.5-1.5B not found")
    target_dense_dir = t15_snaps[0]

    _require(draft_dir.is_dir(), "DRAFT_MISSING", f"Missing {draft_dir.name}")
    _require(target_sq_dir.is_dir(), "TARGET_SQ_MISSING", f"Missing {target_sq_dir.name}")

    tokenizer = AutoTokenizer.from_pretrained(str(target_dense_dir), local_files_only=True)
    prompts = _load_heldout_prompts(tokenizer)

    # Load real Qwen2.5-0.5B-Siliquant-A16 drafter + verify 100% of A_16 syndromes
    draft_model = AutoModelForCausalLM.from_pretrained(
        str(draft_dir), trust_remote_code=True, local_files_only=True, dtype=run_dtype
    ).to(device).eval()
    draft_syn = draft_model.verify_all_syndromes()
    _require(int(draft_syn["total_syndrome_errors"]) == 0, "DRAFT_SYN_ERR", str(draft_syn))

    s163_audit: Dict[str, Any] | None = None
    if run_s163:
        s163_audit = _run_s163_ternary_tile_skip_audit(draft_model, device)

    draft_runner = CudaGraphCausalRunner(
        draft_model,
        max_cache_len=MAX_CACHE_LEN,
        q_lens=(1, 2),
        device=device,
        mask_dtype=run_dtype,
    )

    # Suite A: Target = Qwen2.5-1.5B dense (BF16 or FP16)
    torch.cuda.reset_peak_memory_stats(device)
    target_dense = AutoModelForCausalLM.from_pretrained(
        str(target_dense_dir), local_files_only=True, dtype=run_dtype
    ).to(device).eval()
    suite_dense = _run_suite_for_target(
        f"Qwen2.5-1.5B-{dtype_name.upper()}", draft_runner, target_dense, prompts, device, mask_dtype=run_dtype
    )
    peak_vram_dense_gib = round(torch.cuda.max_memory_allocated(device) / (1024.0 ** 3), 3)
    peak_res_dense_gib = round(torch.cuda.max_memory_reserved(device) / (1024.0 ** 3), 3)
    del target_dense
    gc.collect()
    torch.cuda.empty_cache()

    # Suite B: Target = Qwen2.5-1.5B-Siliquant-A16-BlockH4 (4.5 bpw)
    torch.cuda.reset_peak_memory_stats(device)
    target_sq = AutoModelForCausalLM.from_pretrained(
        str(target_sq_dir), trust_remote_code=True, local_files_only=True, dtype=run_dtype
    ).to(device).eval()
    target_sq_syn = target_sq.verify_all_syndromes()
    _require(int(target_sq_syn["total_syndrome_errors"]) == 0, "TARGET_SQ_SYN_ERR", str(target_sq_syn))
    suite_sq = _run_suite_for_target(
        f"Qwen2.5-1.5B-Siliquant-A16-BlockH4-{dtype_name.upper()}",
        draft_runner,
        target_sq,
        prompts,
        device,
        mask_dtype=run_dtype,
    )
    peak_vram_sq_gib = round(torch.cuda.max_memory_allocated(device) / (1024.0 ** 3), 3)
    peak_res_sq_gib = round(torch.cuda.max_memory_reserved(device) / (1024.0 ** 3), 3)
    del target_sq, draft_runner, draft_model
    gc.collect()
    torch.cuda.empty_cache()

    overall_peak_vram_gib = max(peak_vram_dense_gib, peak_vram_sq_gib)
    overall_peak_res_gib = max(peak_res_dense_gib, peak_res_sq_gib)

    dense_gate = (
        suite_dense["best_bit_exact_100pct"]
        and suite_dense["best_decode_speedup_x"] >= KILL_GATE_SPEEDUP
        and peak_vram_dense_gib < KILL_GATE_VRAM_GIB
    )
    sq_gate = (
        suite_sq["best_bit_exact_100pct"]
        and suite_sq["best_decode_speedup_x"] >= KILL_GATE_SPEEDUP
        and peak_vram_sq_gib < KILL_GATE_VRAM_GIB
    )
    verdict = "PROMOTE_TO_STAGE2" if (dense_gate and sq_gate) else "KILL_FALSIFIED"

    result: Dict[str, Any] = {
        "schema": "aletheia.s171.arm2_siliquant_specdec_results.v1",
        "arm_id": "EXP-Q61b",
        "compute_dtype": dtype_name,
        "hardware": torch.cuda.get_device_name(device),
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "provenance": {
            "draft_model": draft_dir.name,
            "draft_safetensors_sha256": _sha256_file(draft_dir / "model.safetensors"),
            "draft_syndrome_audit": draft_syn,
            "target_dense_revision": target_dense_dir.name,
            "target_dense_safetensors_sha256": _sha256_file((target_dense_dir / "model.safetensors").resolve()),
            "target_siliquant_model": target_sq_dir.name,
            "target_siliquant_safetensors_sha256": _sha256_file(target_sq_dir / "model.safetensors"),
            "target_siliquant_syndrome_audit": target_sq_syn,
            "n_prompts": len(prompts),
            "gen_new_tokens_per_prompt": GEN_NEW_TOKENS,
            "total_evaluated_tokens": len(prompts) * GEN_NEW_TOKENS,
        },
        "suite_target_dense": suite_dense,
        "suite_target_siliquant_a16": suite_sq,
        "track_s163_ternary_tile_skip_audit": s163_audit,
        "memory_gib": {
            "suite_dense_peak_allocated_gib": peak_vram_dense_gib,
            "suite_dense_peak_reserved_gib": peak_res_dense_gib,
            "suite_siliquant_peak_allocated_gib": peak_vram_sq_gib,
            "suite_siliquant_peak_reserved_gib": peak_res_sq_gib,
            "overall_peak_allocated_gib": overall_peak_vram_gib,
            "overall_peak_reserved_gib": overall_peak_res_gib,
            "gate_under_7p5_gib": overall_peak_vram_gib < KILL_GATE_VRAM_GIB,
        },
        "kill_gates": {
            "dense_target_100pct_exact": suite_dense["best_bit_exact_100pct"],
            "dense_target_speedup_ge_1p25x": suite_dense["best_decode_speedup_x"] >= KILL_GATE_SPEEDUP,
            "siliquant_target_100pct_exact": suite_sq["best_bit_exact_100pct"],
            "siliquant_target_speedup_ge_1p25x": suite_sq["best_decode_speedup_x"] >= KILL_GATE_SPEEDUP,
            "peak_vram_under_7p5_gib": overall_peak_vram_gib < KILL_GATE_VRAM_GIB,
        },
        "wall_clock_sec": round(time.perf_counter() - t_start, 2),
        "verdict": verdict,
    }

    out_json.write_text(json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    return result


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description="Track S171 Arm 2 Speculative Decoding Benchmark")
    ap.add_argument("--dtype", choices=("bfloat16", "float16"), default="float16")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--skip-s163", action="store_true")
    ns = ap.parse_args()
    default_name = "arm2_siliquant_specdec_fp16_results.json" if ns.dtype == "float16" else "arm2_siliquant_specdec_results.json"
    out_p = ns.out if ns.out is not None else (Path(__file__).resolve().parent / default_name)
    res = run_arm2(out_p, dtype_name=ns.dtype, run_s163=not ns.skip_s163)
    print(json.dumps({
        "arm_id": res["arm_id"],
        "dtype": res["compute_dtype"],
        "verdict": res["verdict"],
        "dense_base_tok_s": res["suite_target_dense"]["baseline_target_only"]["decode_tok_per_s"],
        "dense_best_cfg": res["suite_target_dense"]["best_config_name"],
        "dense_best_speedup_x": res["suite_target_dense"]["best_decode_speedup_x"],
        "dense_exact": res["suite_target_dense"]["best_bit_exact_100pct"],
        "sq_base_tok_s": res["suite_target_siliquant_a16"]["baseline_target_only"]["decode_tok_per_s"],
        "sq_best_cfg": res["suite_target_siliquant_a16"]["best_config_name"],
        "sq_best_speedup_x": res["suite_target_siliquant_a16"]["best_decode_speedup_x"],
        "sq_exact": res["suite_target_siliquant_a16"]["best_bit_exact_100pct"],
        "peak_vram_gib": res["memory_gib"]["overall_peak_allocated_gib"],
        "wall_s": res["wall_clock_sec"],
    }, indent=2, sort_keys=True))
