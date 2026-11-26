#!/usr/bin/env python3
"""Track S156 Live RTX 3080 Runner: Structured Non-Diagonal <= 8 KiB Mixing Ahead of FWHT_256 x bent4.

Executes (STRICT ZERO NVML / POWER / ENERGY POLICY):
  1. Cold nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -Werror + cuobjdump -sass
     on s156_structured_fwht_heads_sm86.cu -> ptxas_s156_zero_spill_receipt.json (0 B spills).
  2. Bare-metal RTX 3080 silicon parity (< 1e-5 vs FP64) & P0-warmed 3-trial interleaved
     CUDA-Graph latency (us/tok) for arm2b (2 B), arm5 (2 KiB), arm7 (8 KiB).
  3. Controlled 7-arm x 3-seed ({42, 137, 2026}) iso-budget UTF-8 BPB study on
     holosphere-v3-flagship-corpus (identical trunk init & byte stream across all 7 arms),
     evaluating exact FP16 head-parameter quantization parity for every structured arm.
  4. Emits canonical zero-float pure-Q receipt: s156_structured_nondiag_fwht_results.json.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Tuple

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_S156.md"
KERNEL_CU = TRACK_DIR / "s156_structured_fwht_heads_sm86.cu"
BENCH_CU = TRACK_DIR / "s156_live_gpu_bench.cu"
PTXAS_OUT = TRACK_DIR / "ptxas_s156_zero_spill_receipt.json"
RESULTS_OUT = TRACK_DIR / "s156_structured_nondiag_fwht_results.json"

ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
SCHEMA_PTXAS = "holosphere.track_s156.ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s156.structured_nondiag_fwht_results.v1"


class S156RunnerError(RuntimeError):
    """Typed fail-closed error for Track S156 runner."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S156RunnerError(code, message)


def sha256_file(path: Path) -> str:
    require_ok(path.is_file(), "MISSING_FILE", path.name)
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def canonical_sha256(obj: Dict[str, Any], *, exclude_key: str | None = None) -> str:
    payload = obj if exclude_key is None else {k: v for k, v in obj.items() if k != exclude_key}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    return hashlib.sha256(raw).hexdigest()


def to_q_str(val: float, max_den: int = 1_000_000) -> str:
    require_ok(math.isfinite(val), "NON_FINITE", f"val={val!r}")
    f = Fraction(val).limit_denominator(max_den)
    return f"{f.numerator}/{f.denominator}"


def parse_q(s: str) -> Fraction:
    a, b = s.split("/", 1)
    return Fraction(int(a), int(b))


def format_q(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def compile_ptxas_and_run_bench(nvcc: str, cuobjdump: str) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    nvcc_ver = subprocess.run([nvcc, "--version"], capture_output=True, text=True, check=True).stdout
    ver_line = next((ln.strip() for ln in nvcc_ver.splitlines() if "release" in ln), "unknown")

    with tempfile.TemporaryDirectory(prefix="s156_cuda_") as td:
        tdp = Path(td)
        so_path = tdp / "libs156_structured_fwht_heads_sm86.so"
        bin_path = tdp / "s156_live_gpu_bench"

        c_so = subprocess.run(
            [
                nvcc, "-O3", "-std=c++17", "-arch=sm_86", "--ptxas-options=-v",
                "--shared", "-Xcompiler", "-fPIC,-Wall,-Wextra,-Werror",
                str(KERNEL_CU), "-o", str(so_path),
            ],
            capture_output=True, text=True, check=True,
        )
        ptxas_log = c_so.stdout + "\n" + c_so.stderr
        sass_txt = subprocess.run([cuobjdump, "-sass", str(so_path)], capture_output=True, text=True, check=True).stdout

        kernels: Dict[str, Dict[str, int]] = {}
        cur: str | None = None
        for ln in ptxas_log.splitlines():
            m = re.search(r"Compiling entry function '([^']+)'", ln)
            if m:
                cur = m.group(1)
                kernels[cur] = {
                    "stack_bytes": 0, "spill_store_bytes": 0, "spill_load_bytes": 0,
                    "registers": 0, "barriers": 0, "smem_bytes": 0,
                    "ldl_insns": 0, "stl_insns": 0,
                }
                continue
            if cur is None:
                continue
            m_sp = re.search(r"(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads", ln)
            if m_sp:
                kernels[cur]["stack_bytes"] = int(m_sp.group(1))
                kernels[cur]["spill_store_bytes"] = int(m_sp.group(2))
                kernels[cur]["spill_load_bytes"] = int(m_sp.group(3))
            m_reg = re.search(r"Used (\d+) registers(?:, used (\d+) barriers)?(?:, (\d+) bytes smem)?", ln)
            if m_reg:
                kernels[cur]["registers"] = int(m_reg.group(1))
                kernels[cur]["barriers"] = int(m_reg.group(2) or 0)
                kernels[cur]["smem_bytes"] = int(m_reg.group(3) or 0)

        cur_s: str | None = None
        for ln in sass_txt.splitlines():
            m_fn = re.search(r"Function\s*:\s*(\S+)", ln)
            if m_fn:
                cur_s = m_fn.group(1)
                continue
            if cur_s in kernels:
                if re.search(r"\bLDL\b", ln):
                    kernels[cur_s]["ldl_insns"] += 1
                if re.search(r"\bSTL\b", ln):
                    kernels[cur_s]["stl_insns"] += 1

        nonzero = sum(
            1 for st in kernels.values()
            if st["stack_bytes"] or st["spill_store_bytes"] or st["spill_load_bytes"]
            or st["ldl_insns"] or st["stl_insns"] or st["registers"] <= 0
        )
        ptx_doc: Dict[str, Any] = {
            "schema": SCHEMA_PTXAS,
            "energy_power_status": ENERGY_POLICY_STATUS,
            "arch": "sm_86",
            "nvcc_version": ver_line,
            "cu_filename": KERNEL_CU.name,
            "cu_sha256": sha256_file(KERNEL_CU),
            "total_kernels": len(kernels),
            "zero_spill_kernels": len(kernels) - nonzero,
            "nonzero_spill_kernels": nonzero,
            "kernels": kernels,
        }
        ptx_doc["receipt_sha256"] = canonical_sha256(ptx_doc)
        PTXAS_OUT.write_text(json.dumps(ptx_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")

        subprocess.run(
            [
                nvcc, "-O3", "-std=c++17", "-arch=sm_86", "-Xcompiler", "-Wall,-Wextra,-Werror",
                str(BENCH_CU), "-o", str(bin_path),
            ],
            capture_output=True, text=True, check=True,
        )
        bench_raw = subprocess.run([str(bin_path)], capture_output=True, text=True, check=True).stdout
        bench = json.loads(bench_raw)
        return ptx_doc, bench


def run_bpb_study(
    corpus_dir: Path,
    *,
    steps: int,
    batch_size: int,
    seq_len: int,
    eval_chunks: int,
    seeds: List[int],
) -> Dict[str, Any]:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    require_ok(torch.cuda.is_available(), "NO_CUDA", "CUDA device required for live Track S156 study")
    device = torch.device("cuda:0")
    d_model = 512
    n_heads = 16
    d_ff = 800
    n_layers = 4

    man_path = corpus_dir / "flagship_corpus_manifest.json"
    tr_path = corpus_dir / "train.bin"
    ev_path = corpus_dir / "eval.bin"
    require_ok(man_path.is_file() and tr_path.is_file() and ev_path.is_file(), "CORPUS_MISSING", corpus_dir.name)
    man = json.loads(man_path.read_text(encoding="utf-8"))
    tr_raw = tr_path.read_bytes()
    ev_raw = ev_path.read_bytes()
    tr_sha = hashlib.sha256(tr_raw).hexdigest()
    ev_sha = hashlib.sha256(ev_raw).hexdigest()
    require_ok(tr_sha == man["train"]["sha256"], "TRAIN_SHA_MISMATCH", tr_sha)
    require_ok(ev_sha == man["eval"]["sha256"], "EVAL_SHA_MISMATCH", ev_sha)
    require_ok(man["strict_sha256_doc_overlap_count"] == 0, "CORPUS_OVERLAP", "overlap != 0")

    # 1. Build exact orthonormal plain H_256 (H_256^2 = I_256) and FWHT_256 x bent4 (1/sqrt(32))
    h256_rows: List[List[float]] = []
    for k in range(256):
        h256_rows.append([(-0.0625 if ((k & j).bit_count() & 1) else 0.0625) for j in range(256)])
    h256_fp64 = torch.tensor(h256_rows, dtype=torch.float64)
    h256_cpu = h256_fp64.float()
    h256_ortho_err = float((h256_fp64 @ h256_fp64 - torch.eye(256, dtype=torch.float64)).abs().max().item())
    require_ok(h256_ortho_err < 1e-14, "H256_ORTHO_FAIL", f"err={h256_ortho_err}")

    inv_sqrt32 = 1.0 / math.sqrt(32.0)
    m_rows: List[List[float]] = []
    for tok in range(256):
        row: List[float] = []
        for d in range(256):
            lane = d & 31
            db = d ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            par = ((tok & db).bit_count() ^ b4) & 1
            row.append((-1.0 if par else 1.0) * inv_sqrt32)
        m_rows.append(row)
    fwht_bent_fp64 = torch.tensor(m_rows, dtype=torch.float64)
    fwht_bent_cpu = fwht_bent_fp64.float()

    inj_rows: List[List[float]] = []
    for tok in range(257):
        b_u8 = tok & 0xFF
        sp_tag = (tok >> 8) & 3
        row512: List[float] = []
        for d in range(512):
            bank = d >> 8
            d256 = d & 255
            lane = d256 & 31
            db = d256 ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            sp_flip = sp_tag & ((d256 >> 5) & 1)
            par = ((b_u8 & db).bit_count() ^ b4 ^ sp_flip) & 1
            sgn = -1.0 if bank == 1 else 1.0
            row512.append((-1.0 if par else 1.0) * inv_sqrt32 * sgn)
        inj_rows.append(row512)
    inj_mat_cpu = torch.tensor(inj_rows, dtype=torch.float32)

    # Preflight exact Cayley-SO(4) orthogonality check in FP64
    def _cayley_so4_blocks(skew6: torch.Tensor) -> torch.Tensor:
        # skew6: [64, 6] -> R = (I - A)(I + A)^{-1} in SO(4), shape [64, 4, 4]
        n = skew6.shape[0]
        a = torch.zeros((n, 4, 4), dtype=skew6.dtype, device=skew6.device)
        a[:, 0, 1] = skew6[:, 0]; a[:, 1, 0] = -skew6[:, 0]
        a[:, 0, 2] = skew6[:, 1]; a[:, 2, 0] = -skew6[:, 1]
        a[:, 0, 3] = skew6[:, 2]; a[:, 3, 0] = -skew6[:, 2]
        a[:, 1, 2] = skew6[:, 3]; a[:, 2, 1] = -skew6[:, 3]
        a[:, 1, 3] = skew6[:, 4]; a[:, 3, 1] = -skew6[:, 4]
        a[:, 2, 3] = skew6[:, 5]; a[:, 3, 2] = -skew6[:, 5]
        eye4 = torch.eye(4, dtype=skew6.dtype, device=skew6.device).unsqueeze(0)
        return torch.linalg.solve(eye4 + a, eye4 - a)

    g_chk = torch.Generator(device="cpu").manual_seed(2026)
    r_chk = _cayley_so4_blocks(torch.randn((64, 6), generator=g_chk, dtype=torch.float64))
    cayley_ortho_err = float((r_chk.transpose(-1, -2) @ r_chk - torch.eye(4, dtype=torch.float64)).abs().max().item())
    require_ok(cayley_ortho_err < 1e-13, "CAYLEY_SO4_ORTHO_FAIL", f"err={cayley_ortho_err}")

    def _unit_norm(t: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
        return t * torch.rsqrt((t * t).sum(dim=-1, keepdim=True) + eps * eps)

    class CausalDepthwiseByteConv4(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.weight = nn.Parameter(torch.zeros(dim, 1, 4))
            with torch.no_grad():
                self.weight[:, 0, 3] = 1.0

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            xt = x.transpose(1, 2)
            xp = F.pad(xt, (3, 0))
            out = F.conv1d(xp, self.weight, groups=xt.shape[1]).transpose(1, 2)
            return _unit_norm(out)

    class HoloSphereBlock(nn.Module):
        def __init__(self, dim: int, heads: int, ff: int) -> None:
            super().__init__()
            self.heads = heads
            self.hdim = dim // heads
            self.qkv = nn.Linear(dim, 3 * dim, bias=False)
            self.out_proj = nn.Linear(dim, dim, bias=False)
            self.alpha_attn = nn.Parameter(torch.full((dim,), 0.1))
            self.w_gate = nn.Linear(dim, ff, bias=False)
            self.w_up = nn.Linear(dim, ff, bias=False)
            self.w_down = nn.Linear(ff, dim, bias=False)
            self.alpha_ff = nn.Parameter(torch.full((dim,), 0.1))

        def forward(self, x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> torch.Tensor:
            bsz, seq, dim = x.shape
            qkv = self.qkv(x).view(bsz, seq, 3, self.heads, self.hdim)
            q = qkv[:, :, 0].transpose(1, 2)
            k = qkv[:, :, 1].transpose(1, 2)
            v = qkv[:, :, 2].transpose(1, 2)
            q1, q2 = q[..., 0::2], q[..., 1::2]
            k1, k2 = k[..., 0::2], k[..., 1::2]
            q = torch.stack((q1 * cos - q2 * sin, q1 * sin + q2 * cos), dim=-1).flatten(-2)
            k = torch.stack((k1 * cos - k2 * sin, k1 * sin + k2 * cos), dim=-1).flatten(-2)
            q = _unit_norm(q)
            k = _unit_norm(k)
            y = F.scaled_dot_product_attention(q, k, v, is_causal=True)
            y = self.out_proj(y.transpose(1, 2).contiguous().view(bsz, seq, dim))
            y = _unit_norm(y)
            x = _unit_norm(x + self.alpha_attn.abs().clamp(max=0.95) * (y - x))
            ff = self.w_down(F.silu(self.w_gate(x)) * self.w_up(x))
            ff = _unit_norm(ff)
            x = _unit_norm(x + self.alpha_ff.abs().clamp(max=0.95) * (ff - x))
            return x

    class HoloSphereS156LM(nn.Module):
        def __init__(self, head_kind: str) -> None:
            super().__init__()
            self.head_kind = head_kind
            self.register_buffer("inj_table", inj_mat_cpu.clone(), persistent=False)
            self.register_buffer("h256_mat", h256_cpu.clone(), persistent=False)
            self.register_buffer("fwht_mat", fwht_bent_cpu.clone(), persistent=False)
            self.byte_conv = CausalDepthwiseByteConv4(d_model)
            self.blocks = nn.ModuleList([HoloSphereBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])

            hdim = d_model // n_heads
            inv_freq = 1.0 / (10000.0 ** (torch.arange(0, hdim, 2, dtype=torch.float32) / float(hdim)))
            pos = torch.arange(seq_len, dtype=torch.float32)
            freqs = torch.outer(pos, inv_freq)
            self.register_buffer("rot_cos", freqs.cos().view(1, 1, seq_len, hdim // 2), persistent=False)
            self.register_buffer("rot_sin", freqs.sin().view(1, 1, seq_len, hdim // 2), persistent=False)

            if head_kind == "arm2b_scalar2B":
                self.logit_scale = nn.Parameter(torch.tensor(1.0))
            elif head_kind == "arm5_walsh_conv_2KiB":
                self.fold_alpha = nn.Parameter(torch.ones(256))
                self.fold_beta = nn.Parameter(-torch.ones(256))
                self.d1 = nn.Parameter(torch.ones(256))
                self.d2 = nn.Parameter(torch.ones(256))
            elif head_kind == "arm6_cayley4_fwht_4KiB":
                self.skew_a = nn.Parameter(torch.zeros(64, 6))
                self.skew_b = nn.Parameter(torch.zeros(64, 6))
                self.skew_c = nn.Parameter(torch.zeros(64, 6))
                self.fold_alpha = nn.Parameter(torch.ones(256))
                self.fold_beta = nn.Parameter(-torch.ones(256))
                self.logit_scale = nn.Parameter(torch.tensor(1.0))
            elif head_kind == "arm7_monarch16_fwht_8KiB":
                # 16 independent 16x16 blocks initialized to I_16 (exact 4,096 FP16 = 8,192 B = 8 KiB)
                eye16 = torch.eye(16).unsqueeze(0).repeat(16, 1, 1)
                self.monarch_b1 = nn.Parameter(eye16.clone())
            elif head_kind == "arm8a_lowrank16_fold256_16KiB":
                self.lr_down = nn.Linear(256, 16, bias=False)
                self.lr_up = nn.Linear(16, 256, bias=False)
                with torch.no_grad():
                    self.lr_up.weight.mul_(8.0)
            elif head_kind == "arm8b_lowrank16_full512_24KiB":
                self.lr_down = nn.Linear(512, 16, bias=False)
                self.lr_up = nn.Linear(16, 256, bias=False)
                with torch.no_grad():
                    self.lr_up.weight.mul_(8.0)
            elif head_kind == "arm4_dense_262KiB":
                self.lm_head = nn.Linear(d_model, 256, bias=False)
                self.logit_scale = nn.Parameter(torch.tensor(8.0))
            else:
                raise S156RunnerError("BAD_HEAD_KIND", head_kind)

        def head_spec(self) -> Tuple[int, int, int]:
            # (head_params, head_fp16_bytes, hbm_vocab_table_bytes)
            specs = {
                "arm2b_scalar2B": (1, 2, 0),
                "arm5_walsh_conv_2KiB": (1024, 2048, 0),
                "arm6_cayley4_fwht_4KiB": (1665, 3330, 0),
                "arm7_monarch16_fwht_8KiB": (4096, 8192, 0),
                "arm8a_lowrank16_fold256_16KiB": (8192, 16384, 16384),
                "arm8b_lowrank16_full512_24KiB": (12288, 24576, 24576),
                "arm4_dense_262KiB": (131073, 262146, 262146),
            }
            return specs[self.head_kind]

        def forward(self, tok_ids: torch.Tensor, *, fp16_head_eval: bool = False) -> torch.Tensor:
            x = F.embedding(tok_ids, self.inj_table)
            x = self.byte_conv(x)
            seq = tok_ids.shape[1]
            cos = self.rot_cos[:, :, :seq, :].to(x.dtype)
            sin = self.rot_sin[:, :, :seq, :].to(x.dtype)
            for blk in self.blocks:
                x = blk(x, cos, sin)
            x = _unit_norm(x)

            def _p(t: torch.Tensor) -> torch.Tensor:
                return t.half().to(x.dtype) if fp16_head_eval else t.to(x.dtype)

            if self.head_kind == "arm2b_scalar2B":
                u = x[..., :256] - x[..., 256:]
                return F.linear(u, self.fwht_mat.to(u.dtype)) * _p(self.logit_scale)

            if self.head_kind == "arm5_walsh_conv_2KiB":
                u = x[..., :256] * _p(self.fold_alpha) + x[..., 256:] * _p(self.fold_beta)
                hmat = self.h256_mat.to(u.dtype)
                z1 = F.linear(u, hmat) * _p(self.d1)
                z2 = F.linear(z1, hmat) * _p(self.d2)
                return F.linear(z2, self.fwht_mat.to(u.dtype))

            if self.head_kind == "arm6_cayley4_fwht_4KiB":
                # Compute Cayley-SO(4) in float32 for numerical stability, cast to x.dtype
                sa = self.skew_a.half().float() if fp16_head_eval else self.skew_a.float()
                sb = self.skew_b.half().float() if fp16_head_eval else self.skew_b.float()
                sc = self.skew_c.half().float() if fp16_head_eval else self.skew_c.float()
                ra = _cayley_so4_blocks(sa).to(x.dtype)
                rb = _cayley_so4_blocks(sb).to(x.dtype)
                rc = _cayley_so4_blocks(sc).to(x.dtype)
                bsz, sq, _ = x.shape
                xa = torch.einsum("bsgj,gkj->bsgk", x[..., :256].view(bsz, sq, 64, 4), ra).reshape(bsz, sq, 256)
                xb = torch.einsum("bsgj,gkj->bsgk", x[..., 256:].view(bsz, sq, 64, 4), rb).reshape(bsz, sq, 256)
                u = xa * _p(self.fold_alpha) + xb * _p(self.fold_beta)
                u_p = u.view(bsz, sq, 16, 16).transpose(-1, -2).contiguous().view(bsz, sq, 64, 4)
                z = torch.einsum("bsgj,gkj->bsgk", u_p, rc).reshape(bsz, sq, 256)
                return F.linear(z, self.fwht_mat.to(z.dtype)) * _p(self.logit_scale)

            if self.head_kind == "arm7_monarch16_fwht_8KiB":
                bsz, sq, _ = x.shape
                u = x[..., :256] - x[..., 256:]
                z1 = F.linear(u, self.h256_mat.to(u.dtype))
                # Transpose P_{16x16}: [bsz, sq, 16, 16] -> [bsz, sq, 16(g), 16(c)] where z2[g, c] = z1[c*16 + g]
                z2 = z1.view(bsz, sq, 16, 16).transpose(-1, -2).contiguous()
                b1 = _p(self.monarch_b1)  # [16(g), 16(r), 16(c)]
                z3 = torch.einsum("grc,bsgc->bsgr", b1, z2).reshape(bsz, sq, 256)
                return F.linear(z3, self.fwht_mat.to(z3.dtype))

            if self.head_kind == "arm8a_lowrank16_fold256_16KiB":
                u = x[..., :256] - x[..., 256:]
                wd = _p(self.lr_down.weight)
                wu = _p(self.lr_up.weight)
                return F.linear(F.linear(u, wd), wu)

            if self.head_kind == "arm8b_lowrank16_full512_24KiB":
                wd = _p(self.lr_down.weight)
                wu = _p(self.lr_up.weight)
                return F.linear(F.linear(x, wd), wu)

            return self.lm_head(x) * _p(self.logit_scale)

    ev_tensors = [
        torch.tensor([256] + list(ev_raw[ci * seq_len : (ci + 1) * seq_len]), dtype=torch.long)
        for ci in range(eval_chunks)
    ]
    ev_batch_all = torch.stack(ev_tensors, dim=0)

    def _eval_bpb(mod: HoloSphereS156LM, *, fp16_head_eval: bool) -> Tuple[float, int]:
        mod.eval()
        tot_nll = 0.0
        tot_toks = 0
        with torch.no_grad():
            for i in range(0, ev_batch_all.shape[0], batch_size):
                b = ev_batch_all[i : i + batch_size].to(device)
                inp = b[:, :-1]
                tgt = b[:, 1:]
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg = mod(inp, fp16_head_eval=fp16_head_eval)
                nll = F.cross_entropy(lg.float().reshape(-1, 256), tgt.reshape(-1), reduction="sum")
                tot_nll += float(nll.item())
                tot_toks += int(tgt.numel())
        return ((tot_nll / float(tot_toks)) / math.log(2.0), tot_toks)

    arm_names = [
        "arm2b_scalar2B",
        "arm5_walsh_conv_2KiB",
        "arm6_cayley4_fwht_4KiB",
        "arm7_monarch16_fwht_8KiB",
        "arm8a_lowrank16_fold256_16KiB",
        "arm8b_lowrank16_full512_24KiB",
        "arm4_dense_262KiB",
    ]
    max_start = len(tr_raw) - seq_len - 1
    backbone_init_by_seed: Dict[int, Dict[str, torch.Tensor]] = {}
    train_starts_by_seed: Dict[int, List[List[int]]] = {}
    for sd in seeds:
        torch.manual_seed(sd)
        torch.cuda.manual_seed_all(sd)
        ref_m = HoloSphereS156LM("arm2b_scalar2B")
        backbone_init_by_seed[sd] = {
            k: v.detach().cpu().clone()
            for k, v in ref_m.state_dict().items()
            if k.startswith("byte_conv.") or k.startswith("blocks.")
        }
        g_dat = torch.Generator(device="cpu").manual_seed(sd * 7919 + 17)
        train_starts_by_seed[sd] = torch.randint(0, max_start, (steps, batch_size), generator=g_dat).tolist()

    arm_results: Dict[str, Dict[str, Any]] = {}
    for arm in arm_names:
        per_seed: List[Dict[str, Any]] = []
        head_params, head_bytes, hbm_bytes = (0, 0, 0)
        total_params = 0
        for sd in seeds:
            torch.manual_seed(sd)
            torch.cuda.manual_seed_all(sd)
            model = HoloSphereS156LM(arm).to(device)
            cur_sd = model.state_dict()
            for k, v in backbone_init_by_seed[sd].items():
                cur_sd[k].copy_(v)
            model.load_state_dict(cur_sd, strict=True)
            head_params, head_bytes, hbm_bytes = model.head_spec()
            total_params = int(sum(p.numel() for p in model.parameters()))
            require_ok(total_params == 9_115_648 + head_params, "PARAM_COUNT_MISMATCH", f"{arm}: {total_params}")

            opt = torch.optim.AdamW(model.parameters(), lr=1.5e-3, betas=(0.9, 0.95), weight_decay=0.01)
            t0 = time.perf_counter()
            model.train()
            starts_sd = train_starts_by_seed[sd]
            for st in range(steps):
                w_steps = max(1, steps // 10)
                if st < w_steps:
                    lr_now = 1.5e-3 * float(st + 1) / float(w_steps)
                else:
                    prog = float(st - w_steps) / float(max(1, steps - w_steps))
                    lr_now = 1.5e-3 * (0.1 + 0.45 * (1.0 + math.cos(math.pi * prog)))
                for pg in opt.param_groups:
                    pg["lr"] = lr_now

                rows = [[256] + list(tr_raw[p : p + seq_len]) for p in starts_sd[st]]
                batch = torch.tensor(rows, dtype=torch.long, device=device)
                inp = batch[:, :-1]
                tgt = batch[:, 1:]
                opt.zero_grad(set_to_none=True)
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg = model(inp, fp16_head_eval=False)
                    loss = F.cross_entropy(lg.float().reshape(-1, 256), tgt.reshape(-1))
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()

            torch.cuda.synchronize(device)
            wall_s = time.perf_counter() - t0
            bpb_bf16, n_eval_toks = _eval_bpb(model, fp16_head_eval=False)
            bpb_fp16, _ = _eval_bpb(model, fp16_head_eval=True)
            per_seed.append(
                {
                    "seed": int(sd),
                    "eval_bpb_q": to_q_str(bpb_fp16, 100_000),
                    "eval_bpb_bf16_q": to_q_str(bpb_bf16, 100_000),
                    "fp16_quant_bpb_diff_q": to_q_str(abs(bpb_fp16 - bpb_bf16), 1_000_000),
                    "eval_tokens": int(n_eval_toks),
                    "train_wall_s_q": to_q_str(wall_s, 1000),
                }
            )
            del model, opt
            torch.cuda.empty_cache()

        mean_bpb_q = sum(parse_q(r["eval_bpb_q"]) for r in per_seed) / Fraction(len(per_seed))
        arm_results[arm] = {
            "head_params": head_params,
            "head_fp16_bytes": head_bytes,
            "hbm_vocab_table_bytes": hbm_bytes,
            "total_params": total_params,
            "mean_eval_bpb_q": format_q(mean_bpb_q),
            "seeds": per_seed,
        }

    return {
        "corpus_manifest_sha256": sha256_file(man_path),
        "train_bin_sha256": tr_sha,
        "eval_bin_sha256": ev_sha,
        "d_model": d_model,
        "d_ff": d_ff,
        "n_heads": n_heads,
        "n_layers": n_layers,
        "batch_size": batch_size,
        "seq_len": seq_len,
        "steps_per_seed": steps,
        "tokens_per_seed": steps * batch_size * seq_len,
        "eval_chunks": eval_chunks,
        "eval_bytes": eval_chunks * seq_len,
        "seeds": seeds,
        "h256_ortho_fp64_max_err_q": to_q_str(h256_ortho_err, 10**12),
        "cayley_so4_ortho_fp64_max_err_q": to_q_str(cayley_ortho_err, 10**12),
        "arms": arm_results,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S156 Structured Non-Diagonal <= 8 KiB FWHT Runner")
    parser.add_argument("--nvcc", default="/opt/cuda/bin/nvcc")
    parser.add_argument("--cuobjdump", default="/opt/cuda/bin/cuobjdump")
    parser.add_argument("--corpus-dir", default=str(Path.home() / "hf-releases" / "holosphere-v3-flagship-corpus"))
    parser.add_argument("--steps", type=int, default=300)
    parser.add_argument("--batch-size", type=int, default=8)
    parser.add_argument("--seq-len", type=int, default=512)
    parser.add_argument("--eval-chunks", type=int, default=64)
    args = parser.parse_args(argv)

    prereg_sha = sha256_file(PREREG_PATH)
    ptx_doc, bench = compile_ptxas_and_run_bench(args.nvcc, args.cuobjdump)
    study = run_bpb_study(
        Path(args.corpus_dir),
        steps=args.steps,
        batch_size=args.batch_size,
        seq_len=args.seq_len,
        eval_chunks=args.eval_chunks,
        seeds=[42, 137, 2026],
    )

    arms = study["arms"]
    m_2b = parse_q(arms["arm2b_scalar2B"]["mean_eval_bpb_q"])
    m_5 = parse_q(arms["arm5_walsh_conv_2KiB"]["mean_eval_bpb_q"])
    m_6 = parse_q(arms["arm6_cayley4_fwht_4KiB"]["mean_eval_bpb_q"])
    m_7 = parse_q(arms["arm7_monarch16_fwht_8KiB"]["mean_eval_bpb_q"])
    m_8a = parse_q(arms["arm8a_lowrank16_fold256_16KiB"]["mean_eval_bpb_q"])
    m_8b = parse_q(arms["arm8b_lowrank16_full512_24KiB"]["mean_eval_bpb_q"])
    m_4 = parse_q(arms["arm4_dense_262KiB"]["mean_eval_bpb_q"])

    best_struct_arm = "arm7_monarch16_fwht_8KiB" if m_7 <= m_5 else "arm5_walsh_conv_2KiB"
    m_best = m_7 if best_struct_arm == "arm7_monarch16_fwht_8KiB" else m_5

    def _all_seeds_le(arm_a: str, arm_b: str, *, strict: bool) -> bool:
        sa = [parse_q(r["eval_bpb_q"]) for r in arms[arm_a]["seeds"]]
        sb = [parse_q(r["eval_bpb_q"]) for r in arms[arm_b]["seeds"]]
        return all((x < y) if strict else (x <= y) for x, y in zip(sa, sb))

    arm5_lift = m_2b - m_5
    arm6_lift = m_2b - m_6
    arm7_lift = m_2b - m_7
    best_lift = m_2b - m_best
    dense_gap = m_2b - m_4
    gap_closed_ratio = best_lift / dense_gap

    arm5_beats_2b_all = _all_seeds_le("arm5_walsh_conv_2KiB", "arm2b_scalar2B", strict=True)
    arm7_beats_2b_all = _all_seeds_le("arm7_monarch16_fwht_8KiB", "arm2b_scalar2B", strict=True)
    arm5_le_8a_all = _all_seeds_le("arm5_walsh_conv_2KiB", "arm8a_lowrank16_fold256_16KiB", strict=False)
    arm7_le_8a_all = _all_seeds_le("arm7_monarch16_fwht_8KiB", "arm8a_lowrank16_fold256_16KiB", strict=False)
    arm7_le_8b_all = _all_seeds_le("arm7_monarch16_fwht_8KiB", "arm8b_lowrank16_full512_24KiB", strict=False)

    arm5_pass_g1 = (arm5_lift >= Fraction(1, 1)) and arm5_beats_2b_all and (m_5 <= m_8a) and arm5_le_8a_all
    arm7_pass_g1 = (arm7_lift >= Fraction(1, 1)) and arm7_beats_2b_all and (m_7 <= m_8a) and arm7_le_8a_all
    g1 = arm5_pass_g1 or arm7_pass_g1

    err_2b_q = parse_q(to_q_str(bench["arm2b_fp64_max_err"], 10**9))
    err_5_q = parse_q(to_q_str(bench["arm5_fp64_max_err"], 10**9))
    err_7_q = parse_q(to_q_str(bench["arm7_fp64_max_err"], 10**9))
    us_2b_q = parse_q(to_q_str(bench["arm2b_us_per_tok"], 10**6))
    us_5_q = parse_q(to_q_str(bench["arm5_us_per_tok"], 10**6))
    us_7_q = parse_q(to_q_str(bench["arm7_us_per_tok"], 10**6))

    g2 = (
        ptx_doc["nonzero_spill_kernels"] == 0
        and ptx_doc["total_kernels"] == 3
        and err_2b_q < Fraction(1, 100_000)
        and err_5_q < Fraction(1, 100_000)
        and err_7_q < Fraction(1, 100_000)
        and us_5_q <= Fraction(3, 1)
        and us_7_q <= Fraction(3, 1)
    )
    best_beats_2b_all = arm7_beats_2b_all if best_struct_arm == "arm7_monarch16_fwht_8KiB" else arm5_beats_2b_all
    if g1 and g2:
        verdict = "CONFIRMED"
    elif (g1 and not g2) or (not g1 and g2 and best_beats_2b_all):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    res_doc: Dict[str, Any] = {
        "schema": SCHEMA_RESULTS,
        "protocol_id": "PREREG-S156",
        "prereg_sha256": prereg_sha,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "hardware": {
            "device": bench["device"],
            "sm": bench["sm"],
            "nvcc_version": ptx_doc["nvcc_version"],
        },
        "source_bindings": {
            "kernel_cu_filename": KERNEL_CU.name,
            "kernel_cu_sha256": ptx_doc["cu_sha256"],
            "bench_cu_filename": BENCH_CU.name,
            "bench_cu_sha256": sha256_file(BENCH_CU),
            "ptxas_receipt_filename": PTXAS_OUT.name,
            "ptxas_receipt_sha256": ptx_doc["receipt_sha256"],
        },
        "silicon_sm86_bench": {
            "arm2b_fp64_max_err_q": format_q(err_2b_q),
            "arm5_fp64_max_err_q": format_q(err_5_q),
            "arm7_fp64_max_err_q": format_q(err_7_q),
            "arm2b_us_per_tok_q": format_q(us_2b_q),
            "arm5_us_per_tok_q": format_q(us_5_q),
            "arm7_us_per_tok_q": format_q(us_7_q),
        },
        "utf8_bpb_study": study,
        "bpb_summary": {
            "best_structured_arm": best_struct_arm,
            "dense_gap_2b_minus_4_q": format_q(dense_gap),
            "arm5_lift_over_2b_q": format_q(arm5_lift),
            "arm6_lift_over_2b_q": format_q(arm6_lift),
            "arm7_lift_over_2b_q": format_q(arm7_lift),
            "best_lift_over_2b_q": format_q(best_lift),
            "best_gap_closed_fraction_q": format_q(gap_closed_ratio),
            "arm5_minus_arm8a_q": format_q(m_5 - m_8a),
            "arm7_minus_arm8a_q": format_q(m_7 - m_8a),
            "arm7_minus_arm8b_q": format_q(m_7 - m_8b),
            "arm7_minus_arm4_dense_q": format_q(m_7 - m_4),
            "arm5_beats_2b_all_seeds": arm5_beats_2b_all,
            "arm7_beats_2b_all_seeds": arm7_beats_2b_all,
            "arm5_le_8a_all_seeds": arm5_le_8a_all,
            "arm7_le_8a_all_seeds": arm7_le_8a_all,
            "arm7_le_8b_all_seeds": arm7_le_8b_all,
        },
        "gates": {
            "G1_bpb_gap_and_lowrank_beat": g1,
            "G2_sm86_zero_spill_latency_parity": g2,
        },
        "verdict": verdict,
    }
    res_doc["result_sha256"] = canonical_sha256(res_doc)
    RESULTS_OUT.write_text(json.dumps(res_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    summary_out = {
        "verdict": verdict,
        "gates": res_doc["gates"],
        "best_structured_arm": best_struct_arm,
        "silicon_us": {
            "arm2b": round(float(us_2b_q), 4),
            "arm5_2KiB": round(float(us_5_q), 4),
            "arm7_8KiB": round(float(us_7_q), 4),
        },
        "silicon_fp64_err": {
            "arm2b": float(err_2b_q),
            "arm5_2KiB": float(err_5_q),
            "arm7_8KiB": float(err_7_q),
        },
        "bpb_means": {k: round(float(parse_q(v["mean_eval_bpb_q"])), 4) for k, v in arms.items()},
        "best_lift_over_2b": round(float(best_lift), 4),
        "best_gap_closed_pct": round(100.0 * float(gap_closed_ratio), 2),
        "result_sha256": res_doc["result_sha256"],
    }
    sys.stdout.write(json.dumps(summary_out, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
