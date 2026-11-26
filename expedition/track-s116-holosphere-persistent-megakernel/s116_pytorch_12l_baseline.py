#!/usr/bin/env python3
"""Track S116 Phase-2B (`H16a-v2`): Live RTX 3080 PyTorch Eager 12-Layer Decode Baseline.

Measures exact batch-1 autoregressive decode latency (us/tok), NVML GPU energy (mJ/tok),
SM clock (MHz), CUDA launch count per token, and exact KV-cache memory bytes for a
standard 12-layer d_model=256 BF16 Transformer at T=2048 and T=8192.
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import math
import sys
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F


class _NvmlSampler:
    def __init__(self) -> None:
        self.ok = False
        self._lib = None
        self._dev = ctypes.c_void_p()
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
            if lib.nvmlInit_v2() == 0 and lib.nvmlDeviceGetHandleByIndex_v2(0, ctypes.byref(self._dev)) == 0:
                self._lib = lib
                self.ok = True
        except OSError:
            self.ok = False

    def read_watts(self) -> float:
        if not self.ok or self._lib is None:
            return 0.0
        mw = ctypes.c_uint(0)
        if self._lib.nvmlDeviceGetPowerUsage(self._dev, ctypes.byref(mw)) != 0:
            return 0.0
        return float(mw.value) * 1e-3

    def read_sm_clock_mhz(self) -> int:
        if not self.ok or self._lib is None:
            return 0
        mhz = ctypes.c_uint(0)
        if self._lib.nvmlDeviceGetClockInfo(self._dev, 1, ctypes.byref(mhz)) != 0:
            return 0
        return int(mhz.value)

    def close(self) -> None:
        if self.ok and self._lib is not None:
            self._lib.nvmlShutdown()
            self.ok = False


class _StandardTransformerLayer(nn.Module):
    def __init__(self, d_model: int = 256, n_heads: int = 8) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.norm1 = nn.LayerNorm(d_model)
        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.o_proj = nn.Linear(d_model, d_model, bias=False)
        self.norm2 = nn.LayerNorm(d_model)
        self.fc1 = nn.Linear(d_model, 4 * d_model, bias=False)
        self.fc2 = nn.Linear(4 * d_model, d_model, bias=False)

    def decode_step(
        self,
        x: torch.Tensor,
        k_cache: torch.Tensor,
        v_cache: torch.Tensor,
        pos: int,
    ) -> torch.Tensor:
        h = self.norm1(x)
        qkv = self.qkv(h).view(1, 1, 3, self.n_heads, self.d_head)
        q = qkv[:, :, 0].transpose(1, 2)  # [1, H, 1, d_h]
        k = qkv[:, :, 1].transpose(1, 2)
        v = qkv[:, :, 2].transpose(1, 2)
        k_cache[:, :, pos : pos + 1, :] = k
        v_cache[:, :, pos : pos + 1, :] = v
        k_ctx = k_cache[:, :, : pos + 1, :]
        v_ctx = v_cache[:, :, : pos + 1, :]
        scores = torch.matmul(q, k_ctx.transpose(-2, -1)) * (1.0 / math.sqrt(float(self.d_head)))
        attn = torch.softmax(scores, dim=-1)
        out = torch.matmul(attn, v_ctx).transpose(1, 2).reshape(1, 1, self.d_model)
        x = x + self.o_proj(out)
        h2 = self.norm2(x)
        x = x + self.fc2(F.gelu(self.fc1(h2)))
        return x


class _StandardTransformer12L(nn.Module):
    def __init__(self, n_layers: int = 12, d_model: int = 256, n_heads: int = 8, vocab_size: int = 256) -> None:
        super().__init__()
        self.embed = nn.Embedding(vocab_size, d_model)
        self.layers = nn.ModuleList([_StandardTransformerLayer(d_model, n_heads) for _ in range(n_layers)])
        self.norm_f = nn.LayerNorm(d_model)
        self.lm_head = nn.Linear(d_model, vocab_size, bias=False)

    def decode_token(
        self,
        tok: torch.Tensor,
        k_caches: List[torch.Tensor],
        v_caches: List[torch.Tensor],
        pos: int,
    ) -> torch.Tensor:
        x = self.embed(tok)
        for idx, layer in enumerate(self.layers):
            x = layer.decode_step(x, k_caches[idx], v_caches[idx], pos)
        logits = self.lm_head(self.norm_f(x))
        return logits.argmax(dim=-1)


def _measure_context(
    model: _StandardTransformer12L,
    sampler: _NvmlSampler,
    ctx_len: int,
    n_warmup: int,
    n_bench: int,
    device: torch.device,
) -> Dict[str, Any]:
    n_layers = len(model.layers)
    n_heads = model.layers[0].n_heads
    d_head = model.layers[0].d_head
    max_len = ctx_len + n_warmup + n_bench + 4

    k_caches = [
        torch.randn(1, n_heads, max_len, d_head, device=device, dtype=torch.bfloat16)
        for _ in range(n_layers)
    ]
    v_caches = [
        torch.randn(1, n_heads, max_len, d_head, device=device, dtype=torch.bfloat16)
        for _ in range(n_layers)
    ]
    tok = torch.tensor([[65]], device=device, dtype=torch.long)

    # Count exact CUDA kernel launches per token on 1 step via torch.profiler
    cuda_launches = 0
    with torch.no_grad():
        with torch.profiler.profile(activities=[torch.profiler.ProfilerActivity.CUDA]) as prof:
            _ = model.decode_token(tok, k_caches, v_caches, ctx_len)
            torch.cuda.synchronize()
        for evt in prof.key_averages():
            if getattr(evt, "device_type", None) == torch.profiler.DeviceType.CUDA:
                cuda_launches += int(evt.count)

        # P0 warmup + steady-state warmup
        for i in range(n_warmup):
            tok = model.decode_token(tok, k_caches, v_caches, ctx_len + (i % 16))
        torch.cuda.synchronize()

        watts: List[float] = []
        clocks: List[int] = []
        stop = threading.Event()

        def _poll() -> None:
            while not stop.is_set():
                watts.append(sampler.read_watts())
                clocks.append(sampler.read_sm_clock_mhz())
                time.sleep(0.005)

        th = threading.Thread(target=_poll, daemon=True)
        th.start()
        t0 = time.perf_counter()
        for i in range(n_bench):
            tok = model.decode_token(tok, k_caches, v_caches, ctx_len + (i % 16))
            torch.cuda.synchronize()
        elapsed_s = time.perf_counter() - t0
        stop.set()
        th.join()

    mean_w = sum(watts) / max(1, len(watts))
    mean_mhz = sum(clocks) / max(1, len(clocks))
    us_per_tok = (elapsed_s * 1e6) / float(n_bench)
    mj_per_tok = (mean_w * elapsed_s * 1e3) / float(n_bench)
    kv_bytes_at_ctx = 2 * n_layers * ctx_len * (n_heads * d_head) * 2  # BF16 K+V
    return {
        "context_len_T": ctx_len,
        "bench_tokens": n_bench,
        "cuda_launches_per_tok": cuda_launches,
        "us_per_tok": round(us_per_tok, 4),
        "mj_per_tok": round(mj_per_tok, 6),
        "mean_watts": round(mean_w, 4),
        "mean_sm_clock_mhz": round(mean_mhz, 2),
        "nvml_samples": len(watts),
        "kv_cache_bf16_bytes": kv_bytes_at_ctx,
        "kv_cache_bf16_mib": round(kv_bytes_at_ctx / (1024.0 * 1024.0), 4),
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Live RTX 3080 PyTorch 12L eager decode baseline")
    parser.add_argument("--out-json", required=True, help="Output JSON path")
    parser.add_argument("--n-bench", type=int, default=256, help="Steady-state benchmark tokens")
    args = parser.parse_args(argv)

    torch.manual_seed(42)
    torch.cuda.manual_seed_all(42)
    device = torch.device("cuda:0")
    model = _StandardTransformer12L(n_layers=12, d_model=256, n_heads=8, vocab_size=256).to(
        device=device, dtype=torch.bfloat16
    )
    model.eval()
    n_params = sum(p.numel() for p in model.parameters())

    # Brief GEMM warmup so GPU is cleanly at P0 boost before measurements
    a = torch.randn(2048, 2048, device=device, dtype=torch.bfloat16)
    b = torch.randn(2048, 2048, device=device, dtype=torch.bfloat16)
    for _ in range(25):
        _ = torch.matmul(a, b)
    torch.cuda.synchronize()

    sampler = _NvmlSampler()
    try:
        res_2048 = _measure_context(model, sampler, 2048, 32, args.n_bench, device)
        res_8192 = _measure_context(model, sampler, 8192, 32, args.n_bench, device)
    finally:
        sampler.close()

    payload = {
        "schema": "s116_phase2b_pytorch_12l_baseline_v1",
        "gpu_name": torch.cuda.get_device_name(0),
        "n_layers": 12,
        "d_model": 256,
        "n_heads": 8,
        "dtype": "bfloat16",
        "total_params": n_params,
        "weights_bf16_bytes": n_params * 2,
        "T_2048": res_2048,
        "T_8192": res_8192,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canonical).hexdigest()

    out_path = Path(args.out_json)
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    sys.stdout.write(json.dumps(payload, sort_keys=True, indent=2, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
