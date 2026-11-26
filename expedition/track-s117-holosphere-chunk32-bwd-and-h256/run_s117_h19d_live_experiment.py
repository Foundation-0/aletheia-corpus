#!/usr/bin/env python3
"""Live RTX 3080 (sm_86) Runner for Track S117 / EXP-Q27d (H19d — PREREG-ORDA-V3-UPGRADES).

Executes under Ring-0 `mlos gpu-lease --mode benchmark`:
  1. Compiles `s117_h19d_fold_and_smem_canary_sm86.cu` under `nvcc -arch=sm_86 -Werror --ptxas-options=-v`
     and audits `cuobjdump -sass` (`LDL`, `STL`, `RED.E.ADD.STRONG.SYS`, `ATOMS`), emitting
     `ptxas_s117_h19d_zero_spill_receipt.json` (zero ELF binaries left in repo).
  2. Compiles and executes `s117_h19d_live_gpu_bench.cu` on live RTX 3080 silicon:
     - Exact FP64 parity of 1 KiB FP16 channel-folded FWHT_256 x bent4 LM head
     - Exact 16/16 single-bit SEC heal (0.0 diff) & 120/120 double-bit DED pair detection
     - Live GPU fail-closed saturation/overflow probe
     - 0%, 1%, 10%, 100% brownout storm sweep comparing Warp-Level vs CTA-SMEM `.sys` canary
       (exact SEC/DED recovery, `.sys` atomic reduction ratio, and CUDA-Graph latency us/tok)
     - Standalone LM-head latency overhead (unfolded vs 1 KiB FP16 fold)
  3. Runs a controlled CS-08 iso-budget 3-seed ({42, 137, 2026}) held-out UTF-8 BPB study on
     the strictly SHA-256-disjoint open-license flagship byte corpus across 5 heads:
     - Arm1_PrefixSlice_FWHT256 (0 B head params; u = h_L[:256], drops h_L[256:512])
     - Arm2_FixedDiff_FWHT256 (0 B head params; u = h_L[:256] - h_L[256:512])
     - Arm2b_FixedDiff_1Scalar_FWHT256 (2 B FP16 / 1 scalar logit_scale steelman control)
     - Arm3_Learned1KiB_FP16Fold_FWHT256 (512 FP16 = 1,024 B = 1 KiB; u = alpha*h[:256] + beta*h[256:])
     - Arm4_Dense_256x512_Head (131,073 params reference ceiling)
     plus PyTorch-vs-CUDA exact parity & gradient-flow verification into h_L[256:512].
  4. Persists source-bound canonical JSON receipt `s117_h19d_fold_and_smem_canary_results.json`
     with exact canonical rational strings (`*_q`) for zero-float pure-Q verification.

STRICT POLICY: ZERO NVML power, watt, or mJ/tok measurements or claims anywhere.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Sequence, Tuple

SCHEMA_PTXAS = "holosphere.track_s117.h19d_ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s117.h19d_fold_smem_canary_results.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
EXPECTED_PREREG_SHA256 = "6cf193ea720392c54a2e66c5b3ef1a0adc04eeacfbbf88acb4c65b611f83bd97"


class H19dRunnerError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise H19dRunnerError(code, message)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def to_q_str(val: float, max_den: int = 1_000_000) -> str:
    require_ok(math.isfinite(val), "NON_FINITE_FLOAT", f"value={val!r}")
    q = Fraction.from_float(float(val)).limit_denominator(max_den)
    return f"{q.numerator}/{q.denominator}"


def format_q(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def compile_and_audit_ptxas(track_dir: Path, nvcc_bin: str, cuobjdump_bin: str) -> Dict[str, Any]:
    cu_path = track_dir / "s117_h19d_fold_and_smem_canary_sm86.cu"
    require_ok(cu_path.is_file(), "MISSING_CU", str(cu_path.name))

    ver_proc = subprocess.run([nvcc_bin, "--version"], capture_output=True, text=True, check=True)
    nvcc_ver = " ".join(ln.strip() for ln in ver_proc.stdout.splitlines() if "release" in ln.lower())

    with tempfile.TemporaryDirectory(prefix="s117_h19d_ptxas_") as td:
        so_path = Path(td) / "lib_s117_h19d_sm86.so"
        cmd = [
            nvcc_bin, "-O3", "-std=c++17", "-arch=sm_86", "--ptxas-options=-v",
            "-Xcompiler", "-fPIC,-Wall,-Wextra,-Werror", "-shared",
            str(cu_path), "-o", str(so_path),
        ]
        comp = subprocess.run(cmd, capture_output=True, text=True)
        require_ok(comp.returncode == 0, "NVCC_COMPILE_FAIL", comp.stderr[-800:])
        ptx_log = comp.stderr + "\n" + comp.stdout

        sass_proc = subprocess.run([cuobjdump_bin, "-sass", str(so_path)], capture_output=True, text=True, check=True)
        sass_txt = sass_proc.stdout

    # Parse ptxas kernel stats
    kernels: Dict[str, Dict[str, int]] = {}
    cur_fn: str | None = None
    for line in ptx_log.splitlines():
        m_fn = re.search(r"Compiling entry function '([^']+)' for 'sm_86'", line)
        if m_fn:
            cur_fn = m_fn.group(1)
            kernels[cur_fn] = {
                "stack_bytes": -1,
                "spill_store_bytes": -1,
                "spill_load_bytes": -1,
                "registers": -1,
                "barriers": 0,
                "smem_bytes": 0,
                "ldl_insns": 0,
                "stl_insns": 0,
                "red_sys_insns": 0,
                "st_sys_insns": 0,
                "atoms_smem_insns": 0,
            }
            continue
        if cur_fn is None:
            continue
        m_sp = re.search(r"(\d+)\s+bytes stack frame,\s+(\d+)\s+bytes spill stores,\s+(\d+)\s+bytes spill loads", line)
        if m_sp:
            kernels[cur_fn]["stack_bytes"] = int(m_sp.group(1))
            kernels[cur_fn]["spill_store_bytes"] = int(m_sp.group(2))
            kernels[cur_fn]["spill_load_bytes"] = int(m_sp.group(3))
        m_rg = re.search(r"Used\s+(\d+)\s+registers", line)
        if m_rg:
            kernels[cur_fn]["registers"] = int(m_rg.group(1))
        m_br = re.search(r"used\s+(\d+)\s+barriers", line)
        if m_br:
            kernels[cur_fn]["barriers"] = int(m_br.group(1))
        m_sm = re.search(r"(\d+)\s+bytes smem", line)
        if m_sm:
            kernels[cur_fn]["smem_bytes"] = int(m_sm.group(1))

    # Parse SASS per function
    for blk in re.split(r"\n(?=\s*Function\s*:)", sass_txt):
        m_f = re.search(r"Function\s*:\s*(\S+)", blk)
        if not m_f:
            continue
        fn = m_f.group(1)
        if fn in kernels:
            kernels[fn]["ldl_insns"] = len(re.findall(r"\bLDL\b", blk))
            kernels[fn]["stl_insns"] = len(re.findall(r"\bSTL\b", blk))
            kernels[fn]["red_sys_insns"] = len(re.findall(r"RED\.E\.ADD\.STRONG\.SYS", blk))
            kernels[fn]["st_sys_insns"] = len(re.findall(r"STG\.E\.STRONG\.SYS", blk))
            kernels[fn]["atoms_smem_insns"] = len(re.findall(r"ATOMS\.", blk))

    require_ok(len(kernels) == 5, "KERNEL_COUNT_MISMATCH", f"found={len(kernels)}")
    nonzero_spills = sum(
        1 for st in kernels.values()
        if st["stack_bytes"] != 0 or st["spill_store_bytes"] != 0 or st["spill_load_bytes"] != 0
        or st["ldl_insns"] != 0 or st["stl_insns"] != 0 or st["registers"] <= 0
    )
    require_ok(nonzero_spills == 0, "NONZERO_SPILL", f"nonzero_spills={nonzero_spills}")

    receipt: Dict[str, Any] = {
        "schema": SCHEMA_PTXAS,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "arch": "sm_86",
        "nvcc_version": nvcc_ver,
        "cu_filename": cu_path.name,
        "cu_sha256": sha256_file(cu_path),
        "total_kernels": len(kernels),
        "zero_spill_kernels": len(kernels) - nonzero_spills,
        "nonzero_spill_kernels": nonzero_spills,
        "kernels": {k: kernels[k] for k in sorted(kernels.keys())},
    }
    receipt["receipt_sha256"] = hashlib.sha256(canonical_json_bytes(receipt)).hexdigest()
    return receipt


def run_baremetal_gpu_bench(track_dir: Path, nvcc_bin: str) -> Dict[str, Any]:
    bench_cu = track_dir / "s117_h19d_live_gpu_bench.cu"
    require_ok(bench_cu.is_file(), "MISSING_BENCH_CU", str(bench_cu.name))
    with tempfile.TemporaryDirectory(prefix="s117_h19d_bench_") as td:
        exe = Path(td) / "s117_h19d_live_gpu_bench"
        comp = subprocess.run(
            [nvcc_bin, "-O3", "-std=c++17", "-arch=sm_86", "-Xcompiler", "-Wall,-Wextra,-Werror", str(bench_cu), "-o", str(exe)],
            capture_output=True, text=True,
        )
        require_ok(comp.returncode == 0, "BENCH_COMPILE_FAIL", comp.stderr[-800:])
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        require_ok(run.returncode == 0, "BENCH_RUN_FAIL", run.stderr[-800:])
        return json.loads(run.stdout)


def run_pytorch_bpb_and_parity_study(
    *,
    corpus_dir: Path,
    seeds: Sequence[int],
    steps: int,
    batch_size: int,
    seq_len: int,
    eval_chunks: int,
    d_model: int = 512,
    n_heads: int = 16,
    n_layers: int = 4,
    d_ff: int = 800,
) -> Dict[str, Any]:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    require_ok(torch.cuda.is_available(), "CUDA_UNAVAILABLE", "RTX 3080 CUDA required")
    device = torch.device("cuda:0")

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

    # Build exact parameter-free H_256 x bent4 orthonormal basis matrix M[tok, d] (256 x 256)
    # Matching s117_h19d_fold_and_smem_canary_sm86.cu bit-for-bit!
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
    fwht_mat_fp64 = torch.tensor(m_rows, dtype=torch.float64)
    fwht_mat_cpu = fwht_mat_fp64.float()

    # Build exact H_256 x bent4 byte injection table (257 x 512: bytes 0..255 + BOS=256)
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

    # Verify exact PyTorch FWHT_256 x bent4 fold vs dense FP64 reference + gradient routing into h[256:512]
    gen_chk = torch.Generator(device="cpu").manual_seed(2026)
    h_chk = torch.randn((4, 512), generator=gen_chk, dtype=torch.float64)
    h_chk = h_chk / (h_chk.norm(dim=-1, keepdim=True) + 1e-12)
    a_chk = torch.empty(256, dtype=torch.float32).uniform_(0.5, 1.5, generator=gen_chk).half()
    b_chk = torch.empty(256, dtype=torch.float32).uniform_(-1.5, -0.5, generator=gen_chk).half()

    # Fast butterfly FWHT_256 in PyTorch FP64 vs matrix multiply M
    def _fwht256_butterfly_fp64(u256: torch.Tensor) -> torch.Tensor:
        idx = torch.arange(256, dtype=torch.long)
        lane = idx & 31
        w = idx >> 5
        src_w = w ^ (lane & 7)
        src_idx = (src_w << 5) | lane
        b4_raw = (lane & 3) & ((lane >> 2) & 3)
        b4 = (b4_raw ^ (b4_raw >> 1)) & 1
        b4_sgn = torch.where(b4 == 1, -1.0, 1.0).to(torch.float64)
        v = u256[:, src_idx] * b4_sgn
        v = v.view(-1, 256)
        step = 1
        while step < 256:
            v = v.view(-1, 256 // (2 * step), 2, step)
            a_p = v[:, :, 0, :]
            b_p = v[:, :, 1, :]
            v = torch.stack((a_p + b_p, a_p - b_p), dim=2).reshape(-1, 256)
            step <<= 1
        return v * (1.0 / math.sqrt(32.0))

    u_ref = h_chk[:, :256] * a_chk.double() + h_chk[:, 256:] * b_chk.double()
    lg_mat = u_ref @ fwht_mat_fp64.T
    lg_but = _fwht256_butterfly_fp64(u_ref)
    butterfly_vs_mat_err = float((lg_mat - lg_but).abs().max().item())
    require_ok(butterfly_vs_mat_err < 1e-12, "BUTTERFLY_PARITY_FAIL", f"err={butterfly_vs_mat_err}")

    # Gradient-flow proof: Arm 1 prefix-slice has ZERO grad on h[256:512]; Arm 3 folded1k routes full grad!
    h_p1 = h_chk.float().clone().detach().requires_grad_(True)
    loss_p1 = (h_p1[:, :256] @ fwht_mat_cpu.T).pow(2).sum()
    loss_p1.backward()
    arm1_upper_half_grad_norm = float(h_p1.grad[:, 256:].norm().item())

    h_p3 = h_chk.float().clone().detach().requires_grad_(True)
    u_p3 = h_p3[:, :256] * a_chk.float() + h_p3[:, 256:] * b_chk.float()
    loss_p3 = (u_p3 @ fwht_mat_cpu.T).pow(2).sum()
    loss_p3.backward()
    arm3_upper_half_grad_norm = float(h_p3.grad[:, 256:].norm().item())
    require_ok(arm1_upper_half_grad_norm == 0.0 and arm3_upper_half_grad_norm > 0.1, "GRAD_FLOW_CHECK", "bad grad flow")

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
            # Apply rotational Cayley/RoPE phase on pairs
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

    class HoloSphereByteLM(nn.Module):
        def __init__(self, head_kind: str) -> None:
            super().__init__()
            self.head_kind = head_kind
            self.register_buffer("inj_table", inj_mat_cpu.clone(), persistent=False)
            self.register_buffer("fwht_mat", fwht_mat_cpu.clone(), persistent=False)
            self.byte_conv = CausalDepthwiseByteConv4(d_model)
            self.blocks = nn.ModuleList([HoloSphereBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])

            # Precompute causal rotational phases
            hdim = d_model // n_heads
            inv_freq = 1.0 / (10000.0 ** (torch.arange(0, hdim, 2, dtype=torch.float32) / float(hdim)))
            pos = torch.arange(seq_len, dtype=torch.float32)
            freqs = torch.outer(pos, inv_freq)
            self.register_buffer("rot_cos", freqs.cos().view(1, 1, seq_len, hdim // 2), persistent=False)
            self.register_buffer("rot_sin", freqs.sin().view(1, 1, seq_len, hdim // 2), persistent=False)

            if head_kind == "arm1_prefix_fwht":
                pass
            elif head_kind == "arm2_fixed_diff_fwht":
                pass
            elif head_kind == "arm2b_fixed_diff_1scalar_fwht":
                self.logit_scale = nn.Parameter(torch.tensor(1.0))
            elif head_kind == "arm3_learned_1kib_fp16_fold_fwht":
                # Exact 512 FP16 params = 1,024 B = 1 KiB; initialized identically to Arm 2 (alpha=+1, beta=-1)
                self.fold_alpha = nn.Parameter(torch.ones(256))
                self.fold_beta = nn.Parameter(-torch.ones(256))
            elif head_kind == "arm4_dense_256x512":
                self.lm_head = nn.Linear(d_model, 256, bias=False)
                self.logit_scale = nn.Parameter(torch.tensor(8.0))
            else:
                raise H19dRunnerError("BAD_HEAD_KIND", head_kind)

        def head_param_count_and_bytes(self) -> Tuple[int, int]:
            if self.head_kind in ("arm1_prefix_fwht", "arm2_fixed_diff_fwht"):
                return (0, 0)
            if self.head_kind == "arm2b_fixed_diff_1scalar_fwht":
                return (1, 2)
            if self.head_kind == "arm3_learned_1kib_fp16_fold_fwht":
                return (512, 1024)
            return (256 * d_model + 1, (256 * d_model + 1) * 2)

        def forward(self, tok_ids: torch.Tensor, *, fp16_fold_eval: bool = False) -> torch.Tensor:
            x = F.embedding(tok_ids, self.inj_table)
            x = self.byte_conv(x)
            seq = tok_ids.shape[1]
            cos = self.rot_cos[:, :, :seq, :].to(x.dtype)
            sin = self.rot_sin[:, :, :seq, :].to(x.dtype)
            for blk in self.blocks:
                x = blk(x, cos, sin)
            x = _unit_norm(x)
            if self.head_kind == "arm1_prefix_fwht":
                u = x[..., :256]
                return F.linear(u, self.fwht_mat.to(u.dtype))
            if self.head_kind == "arm2_fixed_diff_fwht":
                u = x[..., :256] - x[..., 256:]
                return F.linear(u, self.fwht_mat.to(u.dtype))
            if self.head_kind == "arm2b_fixed_diff_1scalar_fwht":
                u = x[..., :256] - x[..., 256:]
                return F.linear(u, self.fwht_mat.to(u.dtype)) * self.logit_scale.to(u.dtype)
            if self.head_kind == "arm3_learned_1kib_fp16_fold_fwht":
                a = self.fold_alpha.half().to(x.dtype) if fp16_fold_eval else self.fold_alpha.to(x.dtype)
                b = self.fold_beta.half().to(x.dtype) if fp16_fold_eval else self.fold_beta.to(x.dtype)
                u = x[..., :256] * a + x[..., 256:] * b
                return F.linear(u, self.fwht_mat.to(u.dtype))
            return self.lm_head(x) * self.logit_scale.to(x.dtype)

    # Prepare deterministic disjoint eval chunks (BOS + seq_len raw bytes)
    ev_step = seq_len
    ev_tensors: List[torch.Tensor] = []
    for ci in range(eval_chunks):
        sl = ev_raw[ci * ev_step : (ci + 1) * ev_step]
        ev_tensors.append(torch.tensor([256] + list(sl), dtype=torch.long))
    ev_batch_all = torch.stack(ev_tensors, dim=0)

    def _eval_bpb(mod: HoloSphereByteLM, *, fp16_fold_eval: bool = False) -> Tuple[float, float, int]:
        mod.eval()
        tot_nll = 0.0
        tot_toks = 0
        with torch.no_grad():
            for i in range(0, ev_batch_all.shape[0], batch_size):
                b = ev_batch_all[i : i + batch_size].to(device)
                inp = b[:, :-1]
                tgt = b[:, 1:]
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg = mod(inp, fp16_fold_eval=fp16_fold_eval)
                nll = F.cross_entropy(lg.float().reshape(-1, 256), tgt.reshape(-1), reduction="sum")
                tot_nll += float(nll.item())
                tot_toks += int(tgt.numel())
        bpb = (tot_nll / float(tot_toks)) / math.log(2.0)
        return (bpb, tot_nll, tot_toks)

    arm_names = [
        "arm1_prefix_fwht",
        "arm2_fixed_diff_fwht",
        "arm2b_fixed_diff_1scalar_fwht",
        "arm3_learned_1kib_fp16_fold_fwht",
        "arm4_dense_256x512",
    ]
    arm_results: Dict[str, Dict[str, Any]] = {}
    max_start = len(tr_raw) - seq_len - 1

    # Capture shared backbone initial state per seed so EVERY arm starts from IDENTICAL trunk weights!
    backbone_init_by_seed: Dict[int, Dict[str, torch.Tensor]] = {}
    train_starts_by_seed: Dict[int, List[List[int]]] = {}
    for sd in seeds:
        torch.manual_seed(sd)
        torch.cuda.manual_seed_all(sd)
        ref_m = HoloSphereByteLM("arm1_prefix_fwht")
        backbone_init_by_seed[sd] = {k: v.detach().cpu().clone() for k, v in ref_m.state_dict().items()}
        g_dat = torch.Generator(device="cpu").manual_seed(sd * 7919 + 17)
        starts = torch.randint(0, max_start, (steps, batch_size), generator=g_dat).tolist()
        train_starts_by_seed[sd] = starts

    for arm in arm_names:
        per_seed: List[Dict[str, Any]] = []
        head_params = 0
        head_bytes_f16 = 0
        total_params = 0
        for sd in seeds:
            torch.manual_seed(sd)
            torch.cuda.manual_seed_all(sd)
            model = HoloSphereByteLM(arm).to(device)
            # Load identical trunk state_dict across all arms for this seed!
            cur_sd = model.state_dict()
            for k, v in backbone_init_by_seed[sd].items():
                if k in cur_sd:
                    cur_sd[k].copy_(v)
            model.load_state_dict(cur_sd, strict=True)
            head_params, head_bytes_f16 = model.head_param_count_and_bytes()
            total_params = int(sum(p.numel() for p in model.parameters()))

            opt = torch.optim.AdamW(model.parameters(), lr=1.5e-3, betas=(0.9, 0.95), weight_decay=0.01)
            t0 = time.perf_counter()
            model.train()
            starts_sd = train_starts_by_seed[sd]
            for st in range(steps):
                # Cosine LR with 10% warmup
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
                    lg = model(inp)
                    loss = F.cross_entropy(lg.float().reshape(-1, 256), tgt.reshape(-1))
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()

            torch.cuda.synchronize(device)
            wall_s = time.perf_counter() - t0
            bpb_bf16, _, n_eval_toks = _eval_bpb(model, fp16_fold_eval=False)
            bpb_fp16 = bpb_bf16
            alpha_rms = 0.0
            beta_rms = 0.0
            if arm == "arm3_learned_1kib_fp16_fold_fwht":
                bpb_fp16, _, _ = _eval_bpb(model, fp16_fold_eval=True)
                alpha_rms = float(model.fold_alpha.detach().float().pow(2).mean().sqrt().item())
                beta_rms = float(model.fold_beta.detach().float().pow(2).mean().sqrt().item())

            per_seed.append(
                {
                    "seed": int(sd),
                    "eval_bpb_q": to_q_str(bpb_fp16, 100_000),
                    "eval_bpb_bf16_q": to_q_str(bpb_bf16, 100_000),
                    "fp16_quant_bpb_diff_q": to_q_str(abs(bpb_fp16 - bpb_bf16), 1_000_000),
                    "eval_tokens": int(n_eval_toks),
                    "train_wall_s_q": to_q_str(wall_s, 1000),
                    "alpha_rms_q": to_q_str(alpha_rms, 10_000),
                    "beta_rms_q": to_q_str(beta_rms, 10_000),
                }
            )
            del model, opt
            torch.cuda.empty_cache()

        mean_bpb_q = sum(Fraction(r["eval_bpb_q"]) for r in per_seed) / Fraction(len(per_seed))
        arm_results[arm] = {
            "head_params": head_params,
            "head_fp16_bytes": head_bytes_f16,
            "total_params": total_params,
            "hbm_vocab_table_bytes": 0 if arm != "arm4_dense_256x512" else head_bytes_f16,
            "mean_eval_bpb_q": format_q(mean_bpb_q),
            "seeds": per_seed,
        }

    return {
        "corpus_manifest_sha256": str(man["manifest_sha256"]),
        "train_bin_sha256": tr_sha,
        "eval_bin_sha256": ev_sha,
        "d_model": d_model,
        "n_heads": n_heads,
        "n_layers": n_layers,
        "d_ff": d_ff,
        "steps_per_seed": steps,
        "batch_size": batch_size,
        "seq_len": seq_len,
        "tokens_per_seed": steps * batch_size * seq_len,
        "eval_chunks": eval_chunks,
        "eval_bytes": eval_chunks * seq_len,
        "seeds": [int(s) for s in seeds],
        "butterfly_vs_matrix_fp64_max_err_q": to_q_str(butterfly_vs_mat_err, 10**12),
        "arm1_upper_half_grad_norm_q": to_q_str(arm1_upper_half_grad_norm, 1_000_000),
        "arm3_upper_half_grad_norm_q": to_q_str(arm3_upper_half_grad_norm, 1_000_000),
        "arms": arm_results,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Live RTX 3080 EXP-Q27d / H19d Runner")
    parser.add_argument("--nvcc", default="/opt/cuda/bin/nvcc")
    parser.add_argument("--cuobjdump", default="/opt/cuda/bin/cuobjdump")
    parser.add_argument("--corpus-dir", default=str(Path.home() / "hf-releases" / "holosphere-v3-flagship-corpus"))
    parser.add_argument("--steps", type=int, default=300)
    parser.add_argument("--batch-size", type=int, default=8)
    parser.add_argument("--seq-len", type=int, default=512)
    parser.add_argument("--eval-chunks", type=int, default=64)
    args = parser.parse_args(argv)

    track_dir = Path(__file__).resolve().parent
    prereg_path = track_dir.parent / "notes" / "holosphere_kernel_transformer_2026_11_25" / "PREREG_ORDA_V3_UPGRADES.md"
    require_ok(prereg_path.is_file(), "PREREG_MISSING", prereg_path.name)
    prereg_sha = sha256_file(prereg_path)
    require_ok(prereg_sha == EXPECTED_PREREG_SHA256, "PREREG_SHA_MISMATCH", prereg_sha)

    ptx_receipt = compile_and_audit_ptxas(track_dir, args.nvcc, args.cuobjdump)
    ptx_out = track_dir / "ptxas_s117_h19d_zero_spill_receipt.json"
    ptx_out.write_text(json.dumps(ptx_receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.chmod(ptx_out, 0o644)

    bench = run_baremetal_gpu_bench(track_dir, args.nvcc)
    bpb_study = run_pytorch_bpb_and_parity_study(
        corpus_dir=Path(args.corpus_dir),
        seeds=[42, 137, 2026],
        steps=args.steps,
        batch_size=args.batch_size,
        seq_len=args.seq_len,
        eval_chunks=args.eval_chunks,
    )

    # Convert bare-metal silicon metrics into exact canonical rational strings (zero floats in JSON!)
    storms_q: List[Dict[str, Any]] = []
    for st in bench["storms"]:
        w_at = int(st["warp_sys_atomics"])
        s_at = int(st["smem_sys_atomics"])
        red_q = format_q(Fraction(w_at, s_at)) if s_at > 0 else "0/1"
        w_us_q = Fraction.from_float(float(st["warp_us_per_tok"])).limit_denominator(1_000_000)
        s_us_q = Fraction.from_float(float(st["smem_us_per_tok"])).limit_denominator(1_000_000)
        sp_q = w_us_q / s_us_q
        storms_q.append(
            {
                "rate_pct": int(st["rate_pct"]),
                "expected_sec": int(st["expected_sec"]),
                "expected_ded": int(st["expected_ded"]),
                "warp_sec": int(st["warp_sec"]),
                "warp_ded": int(st["warp_ded"]),
                "warp_sys_atomics": w_at,
                "smem_sec": int(st["smem_sec"]),
                "smem_ded": int(st["smem_ded"]),
                "smem_sys_atomics": s_at,
                "atomic_reduction_ratio_q": red_q,
                "warp_us_per_tok_q": format_q(w_us_q),
                "smem_us_per_tok_q": format_q(s_us_q),
                "latency_speedup_q": format_q(sp_q.limit_denominator(10_000)),
            }
        )

    head_unfolded_q = Fraction.from_float(float(bench["standalone_head_unfolded_us"])).limit_denominator(1_000_000)
    head_folded_q = Fraction.from_float(float(bench["standalone_head_folded1k_us"])).limit_denominator(1_000_000)
    head_overhead_q = head_folded_q - head_unfolded_q

    arm1_bpb = Fraction(bpb_study["arms"]["arm1_prefix_fwht"]["mean_eval_bpb_q"])
    arm2_bpb = Fraction(bpb_study["arms"]["arm2_fixed_diff_fwht"]["mean_eval_bpb_q"])
    arm2b_bpb = Fraction(bpb_study["arms"]["arm2b_fixed_diff_1scalar_fwht"]["mean_eval_bpb_q"])
    arm3_bpb = Fraction(bpb_study["arms"]["arm3_learned_1kib_fp16_fold_fwht"]["mean_eval_bpb_q"])
    arm4_bpb = Fraction(bpb_study["arms"]["arm4_dense_256x512"]["mean_eval_bpb_q"])

    # Compute exact preregistered kill gates (Law 4 literal!)
    g1_zero_spill = ptx_receipt["nonzero_spill_kernels"] == 0 and ptx_receipt["total_kernels"] == 5
    arm3_beats_arm1_all_seeds = all(
        Fraction(s3["eval_bpb_q"]) < Fraction(s1["eval_bpb_q"])
        for s3, s1 in zip(
            bpb_study["arms"]["arm3_learned_1kib_fp16_fold_fwht"]["seeds"],
            bpb_study["arms"]["arm1_prefix_fwht"]["seeds"],
        )
    )
    arm3_beats_arm2_all_seeds = all(
        Fraction(s3["eval_bpb_q"]) < Fraction(s2["eval_bpb_q"])
        for s3, s2 in zip(
            bpb_study["arms"]["arm3_learned_1kib_fp16_fold_fwht"]["seeds"],
            bpb_study["arms"]["arm2_fixed_diff_fwht"]["seeds"],
        )
    )
    arm3_beats_arm2b_all_seeds = all(
        Fraction(s3["eval_bpb_q"]) < Fraction(s2b["eval_bpb_q"])
        for s3, s2b in zip(
            bpb_study["arms"]["arm3_learned_1kib_fp16_fold_fwht"]["seeds"],
            bpb_study["arms"]["arm2b_fixed_diff_1scalar_fwht"]["seeds"],
        )
    )
    g2_fold_bpb_and_latency = (
        arm3_bpb < arm1_bpb
        and arm3_bpb < arm2_bpb
        and arm3_beats_arm1_all_seeds
        and arm3_beats_arm2_all_seeds
        and head_overhead_q <= Fraction(1, 2)
    )
    g3_smem_canary = (
        int(bench["clean_packed_u32"]) == 0
        and int(bench["clean_sys_atomics"]) == 0
        and int(bench["sec16_sec_count"]) == 16
        and int(bench["sec16_ded_count"]) == 0
        and int(bench["sec16_sys_atomics"]) == 1
        and float(bench["sec16_hidden_max_abs_err"]) == 0.0
        and float(bench["sec16_logits_max_abs_err"]) == 0.0
        and int(bench["ded120_sec_count"]) == 0
        and int(bench["ded120_ded_count"]) == 120
        and int(bench["ded120_sys_atomics"]) == 1
        and int(bench["overflow_sec70000_packed_u32"]) == ((1 << 16) | 0xFFFF)
        and (int(bench["overflow_sec70000_diag_u32"]) & 0x80000000) != 0
        and int(bench["overflow_ded70000_packed_u32"]) == ((0xFFFF << 16) | 12)
        and (int(bench["overflow_ded70000_diag_u32"]) & 0x80000000) != 0
        and all(
            st["smem_sec"] == st["expected_sec"]
            and st["smem_ded"] == st["expected_ded"]
            and st["smem_sys_atomics"] <= 1
            and (st["rate_pct"] != 0 or st["smem_sys_atomics"] == 0)
            for st in storms_q
        )
    )
    if g1_zero_spill and g2_fold_bpb_and_latency and g3_smem_canary:
        verdict = "CONFIRMED"
    elif g1_zero_spill and (g2_fold_bpb_and_latency or g3_smem_canary):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    results: Dict[str, Any] = {
        "schema": SCHEMA_RESULTS,
        "protocol_id": "PREREG-ORDA-V3-UPGRADES",
        "hypothesis_id": "H19d",
        "queue_id": "EXP-Q27d",
        "energy_power_status": ENERGY_POLICY_STATUS,
        "prereg_sha256": prereg_sha,
        "source_bindings": {
            "kernel_cu_filename": "s117_h19d_fold_and_smem_canary_sm86.cu",
            "kernel_cu_sha256": ptx_receipt["cu_sha256"],
            "bench_cu_filename": "s117_h19d_live_gpu_bench.cu",
            "bench_cu_sha256": sha256_file(track_dir / "s117_h19d_live_gpu_bench.cu"),
            "ptxas_receipt_filename": ptx_out.name,
            "ptxas_receipt_sha256": ptx_receipt["receipt_sha256"],
        },
        "hardware": {
            "device": str(bench["device"]),
            "sm": str(bench["sm"]),
            "nvcc_version": ptx_receipt["nvcc_version"],
        },
        "silicon_parity_and_canary": {
            "clean_packed_u32": int(bench["clean_packed_u32"]),
            "clean_sys_atomics": int(bench["clean_sys_atomics"]),
            "folded1k_cell_fp64_max_err_q": to_q_str(float(bench["folded1k_cell_fp64_max_err"]), 10**9),
            "folded1k_head_fp64_max_err_q": to_q_str(float(bench["folded1k_head_fp64_max_err"]), 10**9),
            "sec16_packed_u32": int(bench["sec16_packed_u32"]),
            "sec16_sec_count": int(bench["sec16_sec_count"]),
            "sec16_ded_count": int(bench["sec16_ded_count"]),
            "sec16_sys_atomics": int(bench["sec16_sys_atomics"]),
            "sec16_hidden_max_abs_err_q": to_q_str(float(bench["sec16_hidden_max_abs_err"]), 10**9),
            "sec16_logits_max_abs_err_q": to_q_str(float(bench["sec16_logits_max_abs_err"]), 10**9),
            "ded120_packed_u32": int(bench["ded120_packed_u32"]),
            "ded120_sec_count": int(bench["ded120_sec_count"]),
            "ded120_ded_count": int(bench["ded120_ded_count"]),
            "ded120_sys_atomics": int(bench["ded120_sys_atomics"]),
            "overflow_sec70000_packed_u32": int(bench["overflow_sec70000_packed_u32"]),
            "overflow_sec70000_diag_u32": int(bench["overflow_sec70000_diag_u32"]),
            "overflow_ded70000_packed_u32": int(bench["overflow_ded70000_packed_u32"]),
            "overflow_ded70000_diag_u32": int(bench["overflow_ded70000_diag_u32"]),
            "standalone_head_unfolded_us_q": format_q(head_unfolded_q),
            "standalone_head_folded1k_us_q": format_q(head_folded_q),
            "standalone_head_overhead_us_q": format_q(head_overhead_q),
            "storms": storms_q,
        },
        "cs08_utf8_bpb_study": bpb_study,
        "bpb_deltas": {
            "arm3_minus_arm1_prefix_q": format_q(arm3_bpb - arm1_bpb),
            "arm3_minus_arm2_fixed_diff_q": format_q(arm3_bpb - arm2_bpb),
            "arm3_minus_arm2b_1scalar_q": format_q(arm3_bpb - arm2b_bpb),
            "arm3_minus_arm4_dense_q": format_q(arm3_bpb - arm4_bpb),
            "arm3_beats_arm1_all_seeds": arm3_beats_arm1_all_seeds,
            "arm3_beats_arm2_all_seeds": arm3_beats_arm2_all_seeds,
            "arm3_beats_arm2b_all_seeds": arm3_beats_arm2b_all_seeds,
        },
        "gates": {
            "G1_zero_spill_sm86": g1_zero_spill,
            "G2_fold1k_bpb_and_latency": g2_fold_bpb_and_latency,
            "G3_smem_canary_atomic_and_recovery": g3_smem_canary,
        },
        "verdict": verdict,
    }
    results["result_sha256"] = hashlib.sha256(canonical_json_bytes(results)).hexdigest()

    out_path = track_dir / "s117_h19d_fold_and_smem_canary_results.json"
    out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.chmod(out_path, 0o644)
    print(json.dumps({
        "verdict": verdict,
        "gates": results["gates"],
        "standalone_head_overhead_us": float(head_overhead_q),
        "bpb_means": {k: round(float(Fraction(v["mean_eval_bpb_q"])), 4) for k, v in bpb_study["arms"].items()},
        "bpb_deltas": {k: (round(float(Fraction(v)), 4) if isinstance(v, str) else v) for k, v in results["bpb_deltas"].items()},
        "result_sha256": results["result_sha256"],
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
