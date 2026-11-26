#!/usr/bin/env python3
"""Track S157 (EXP-Q40) Live RTX 3080 Runner: HoloSphere-V4 Zero-HBM-Input & Zero-HBM-Output E2E Showdown.

Executes (STRICT ZERO NVML / POWER / ENERGY POLICY):
  1. Cold nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings
     + cuobjdump -sass on s157_holosphere_v4_e2e_sm86.cu -> ptxas_s157_zero_spill_receipt.json.
  2. Live RTX 3080 fused V3/V4 E2E NaN-safe FP64 parity (< 1e-5), 16/16 SEC heal (0.0 err),
     and P0-warmed 3-trial interleaved CUDA-Graph decode latency (1L & 4L).
  3. Controlled 4-arm x 3-seed ({42, 137, 2026}) CS-08 iso-budget E2E training (T_train=2048,
     B=2, 300 steps, 0 B HBM input embeddings via H_256 x bent4, RoPE base=500000.0) and
     exact FP16-head evaluation across T=512 (128x512), T=2048 (32x2048), and T=8192 (8x8192).
  4. Emits canonical zero-float pure-Q receipt: s157_holosphere_v4_e2e_results.json.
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
PREREG_PATH = TRACK_DIR / "PREREG_S157.md"
KERNEL_CU = TRACK_DIR / "s157_holosphere_v4_e2e_sm86.cu"
BENCH_CU = TRACK_DIR / "s157_holosphere_v4_live_bench.cu"
PTXAS_OUT = TRACK_DIR / "ptxas_s157_zero_spill_receipt.json"
RESULTS_OUT = TRACK_DIR / "s157_holosphere_v4_e2e_results.json"

ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
SCHEMA_PTXAS = "holosphere.track_s157.ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s157.holosphere_v4_e2e_results.v1"
COMPILE_FLAGS = (
    "-O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings "
    "--shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror"
)
EVAL_CONTEXTS: Tuple[Tuple[int, int], ...] = ((512, 128), (2048, 32), (8192, 8))


class S157RunnerError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S157RunnerError(code, message)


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

    with tempfile.TemporaryDirectory(prefix="s157_cuda_") as td:
        tdp = Path(td)
        so_path = tdp / "libs157_holosphere_v4_e2e_sm86.so"
        bin_path = tdp / "s157_holosphere_v4_live_bench"

        c_so = subprocess.run(
            [
                nvcc, "-O3", "-std=c++17", "-arch=sm_86", "--ptxas-options=-v",
                "--Werror", "all-warnings", "--shared", "-Xcompiler", "-fPIC,-Wall,-Wextra,-Werror",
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
                    "atom_cas_sys_insns": 0, "red_or_sys_insns": 0, "atoms_smem_insns": 0,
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

        for blk in re.split(r"Function\s*:\s*", sass_txt)[1:]:
            lines = blk.splitlines()
            name = lines[0].strip()
            body = "\n".join(lines[1:])
            if name in kernels:
                kernels[name]["ldl_insns"] = len(re.findall(r"\bLDL(?:\.|\b)", body))
                kernels[name]["stl_insns"] = len(re.findall(r"\bSTL(?:\.|\b)", body))
                kernels[name]["atom_cas_sys_insns"] = len(re.findall(r"\bATOMG\.E\.CAS\.STRONG\.SYS\b", body))
                kernels[name]["red_or_sys_insns"] = len(re.findall(r"\bRED\.E\.OR\.STRONG\.SYS\b", body))
                kernels[name]["atoms_smem_insns"] = len(re.findall(r"\bATOMS(?:\.|\b)", body))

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
            "compile_flags": COMPILE_FLAGS,
            "cu_filename": KERNEL_CU.name,
            "cu_sha256": sha256_file(KERNEL_CU),
            "total_kernels": len(kernels),
            "zero_spill_kernels": len(kernels) - nonzero,
            "nonzero_spill_kernels": nonzero,
            "kernels": kernels,
        }
        ptx_doc["receipt_sha256"] = canonical_sha256(ptx_doc)
        PTXAS_OUT.write_text(json.dumps(ptx_doc, indent=2, sort_keys=True, ensure_ascii=True) + "\n", encoding="ascii")

        subprocess.run(
            [
                nvcc, "-O3", "-std=c++17", "-arch=sm_86", "--Werror", "all-warnings",
                "-Xcompiler", "-Wall,-Wextra,-Werror",
                str(BENCH_CU), "-o", str(bin_path),
            ],
            capture_output=True, text=True, check=True,
        )
        bench_raw = subprocess.run([str(bin_path)], capture_output=True, text=True, check=True).stdout
        return ptx_doc, json.loads(bench_raw, parse_float=lambda s: Fraction(s))


def run_e2e_bpb_study(
    corpus_dir: Path,
    *,
    steps: int,
    batch_size: int,
    train_seq_len: int,
    seeds: List[int],
) -> Dict[str, Any]:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    require_ok(torch.cuda.is_available(), "NO_CUDA", "CUDA device required")
    device = torch.device("cuda:0")
    d_model, n_heads, d_ff, n_layers = 512, 16, 800, 4
    rope_base = 500_000.0
    max_ctx = max(t for t, _ in EVAL_CONTEXTS)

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

    h256_fp64 = torch.tensor(
        [[(-0.0625 if ((k & j).bit_count() & 1) else 0.0625) for j in range(256)] for k in range(256)],
        dtype=torch.float64,
    )
    h256_cpu = h256_fp64.float()
    h256_ortho_err = float((h256_fp64 @ h256_fp64 - torch.eye(256, dtype=torch.float64)).abs().max().item())
    require_ok(h256_ortho_err < 1e-14, "H256_ORTHO_FAIL", f"err={h256_ortho_err}")

    inv_sqrt32 = 1.0 / math.sqrt(32.0)
    m_rows = []
    for tok in range(256):
        row = []
        for d in range(256):
            lane = d & 31
            db = d ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            par = ((tok & db).bit_count() ^ b4) & 1
            row.append((-1.0 if par else 1.0) * inv_sqrt32)
        m_rows.append(row)
    fwht_bent_cpu = torch.tensor(m_rows, dtype=torch.float64).float()

    inj_rows = []
    for tok in range(257):
        b_u8 = tok & 0xFF
        sp_tag = (tok >> 8) & 3
        row512 = []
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
            out = F.conv1d(F.pad(xt, (3, 0)), self.weight, groups=xt.shape[1]).transpose(1, 2)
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
            q = _unit_norm(torch.stack((q1 * cos - q2 * sin, q1 * sin + q2 * cos), dim=-1).flatten(-2))
            k = _unit_norm(torch.stack((k1 * cos - k2 * sin, k1 * sin + k2 * cos), dim=-1).flatten(-2))
            y = _unit_norm(self.out_proj(F.scaled_dot_product_attention(q, k, v, is_causal=True).transpose(1, 2).contiguous().view(bsz, seq, dim)))
            x = _unit_norm(x + self.alpha_attn.abs().clamp(max=0.95) * (y - x))
            ff = _unit_norm(self.w_down(F.silu(self.w_gate(x)) * self.w_up(x)))
            return _unit_norm(x + self.alpha_ff.abs().clamp(max=0.95) * (ff - x))

    class HoloSphereV4LM(nn.Module):
        def __init__(self, arm_name: str) -> None:
            super().__init__()
            self.arm_name = arm_name
            self.register_buffer("inj_table", inj_mat_cpu.clone(), persistent=False)
            self.register_buffer("h256_mat", h256_cpu.clone(), persistent=False)
            self.register_buffer("fwht_mat", fwht_bent_cpu.clone(), persistent=False)
            self.byte_conv = CausalDepthwiseByteConv4(d_model)
            self.blocks = nn.ModuleList([HoloSphereBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])

            hdim = d_model // n_heads
            inv_freq = 1.0 / (rope_base ** (torch.arange(0, hdim, 2, dtype=torch.float32) / float(hdim)))
            freqs = torch.outer(torch.arange(max_ctx, dtype=torch.float32), inv_freq)
            self.register_buffer("rot_cos", freqs.cos().view(1, 1, max_ctx, hdim // 2), persistent=False)
            self.register_buffer("rot_sin", freqs.sin().view(1, 1, max_ctx, hdim // 2), persistent=False)

            if arm_name == "V3_ScalarFWHT":
                self.logit_scale = nn.Parameter(torch.tensor(1.0))
            elif arm_name == "V4_Monarch2BiasFWHT":
                self.monarch_b1 = nn.Parameter(torch.eye(16).unsqueeze(0).repeat(16, 1, 1).clone())
                self.monarch_b2 = nn.Parameter(torch.eye(16).unsqueeze(0).repeat(16, 1, 1).clone())
                self.byte_bias = nn.Parameter(torch.zeros(256))
            elif arm_name == "V3_LowRank16Bias":
                self.lr_down = nn.Linear(256, 16, bias=False)
                self.lr_up = nn.Linear(16, 256, bias=False)
                self.byte_bias = nn.Parameter(torch.zeros(256))
                with torch.no_grad():
                    self.lr_up.weight.mul_(8.0)
            elif arm_name == "V3_DenseHead":
                self.lm_head = nn.Linear(d_model, 256, bias=False)
                self.logit_scale = nn.Parameter(torch.tensor(8.0))
                self.byte_bias = nn.Parameter(torch.zeros(256))
            else:
                raise S157RunnerError("BAD_ARM", arm_name)

        def head_spec(self) -> Tuple[int, int, int, int]:
            # (head_params, head_fp16_bytes, hbm_input_vocab_bytes, hbm_output_vocab_bytes)
            specs = {
                "V3_ScalarFWHT": (1, 2, 0, 0),
                "V4_Monarch2BiasFWHT": (8448, 16896, 0, 0),
                "V3_LowRank16Bias": (8448, 16896, 0, 16896),
                "V3_DenseHead": (131329, 262658, 0, 262658),
            }
            return specs[self.arm_name]

        def forward(self, tok_ids: torch.Tensor, *, fp16_head_eval: bool = False) -> torch.Tensor:
            x = self.byte_conv(F.embedding(tok_ids, self.inj_table))
            seq = tok_ids.shape[1]
            cos = self.rot_cos[:, :, :seq, :].to(x.dtype)
            sin = self.rot_sin[:, :, :seq, :].to(x.dtype)
            for blk in self.blocks:
                x = blk(x, cos, sin)
            x = _unit_norm(x)

            def _p(t: torch.Tensor) -> torch.Tensor:
                return t.half().to(x.dtype) if fp16_head_eval else t.to(x.dtype)

            if self.arm_name == "V3_ScalarFWHT":
                u = x[..., :256] - x[..., 256:]
                return F.linear(u, self.fwht_mat.to(u.dtype)) * _p(self.logit_scale)

            bias = _p(self.byte_bias)
            if self.arm_name == "V4_Monarch2BiasFWHT":
                bsz, sq, _ = x.shape
                u = x[..., :256] - x[..., 256:]
                z1 = F.linear(u, self.h256_mat.to(u.dtype))
                z2 = z1.view(bsz, sq, 16, 16).transpose(-1, -2).contiguous()
                z3 = torch.einsum("grc,bsgc->bsgr", _p(self.monarch_b1), z2)
                z4 = z3.transpose(-1, -2).contiguous()
                z5 = torch.einsum("grc,bsgc->bsgr", _p(self.monarch_b2), z4).reshape(bsz, sq, 256)
                return F.linear(z5, self.fwht_mat.to(z5.dtype)) + bias

            if self.arm_name == "V3_LowRank16Bias":
                u = x[..., :256] - x[..., 256:]
                return F.linear(F.linear(u, _p(self.lr_down.weight)), _p(self.lr_up.weight)) + bias

            return F.linear(x, _p(self.lm_head.weight)) * _p(self.logit_scale) + bias

    # Pre-build deterministic held-out evaluation batches for T=512, 2048, 8192 (65,536 bytes each)
    eval_tensors: Dict[int, torch.Tensor] = {}
    for ctx_t, n_chunks in EVAL_CONTEXTS:
        eval_tensors[ctx_t] = torch.stack(
            [torch.tensor([256] + list(ev_raw[ci * ctx_t : (ci + 1) * ctx_t]), dtype=torch.long) for ci in range(n_chunks)],
            dim=0,
        )

    def _eval_ctx(mod: HoloSphereV4LM, ctx_t: int, *, fp16_head_eval: bool) -> Tuple[float, int]:
        mod.eval()
        ev_all = eval_tensors[ctx_t]
        eb = 8 if ctx_t == 512 else (2 if ctx_t == 2048 else 1)
        tot_nll, tot_toks = 0.0, 0
        with torch.no_grad():
            for i in range(0, ev_all.shape[0], eb):
                b = ev_all[i : i + eb].to(device)
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg = mod(b[:, :-1], fp16_head_eval=fp16_head_eval)
                tot_nll += float(F.cross_entropy(lg.float().reshape(-1, 256), b[:, 1:].reshape(-1), reduction="sum").item())
                tot_toks += int(b[:, 1:].numel())
        return ((tot_nll / float(tot_toks)) / math.log(2.0), tot_toks)

    arm_names = ["V3_ScalarFWHT", "V4_Monarch2BiasFWHT", "V3_LowRank16Bias", "V3_DenseHead"]
    max_start = len(tr_raw) - train_seq_len - 1
    backbone_init_by_seed: Dict[int, Dict[str, torch.Tensor]] = {}
    train_starts_by_seed: Dict[int, List[List[int]]] = {}
    for sd in seeds:
        torch.manual_seed(sd)
        torch.cuda.manual_seed_all(sd)
        ref_m = HoloSphereV4LM("V3_ScalarFWHT")
        backbone_init_by_seed[sd] = {
            k: v.detach().cpu().clone()
            for k, v in ref_m.state_dict().items()
            if k.startswith("byte_conv.") or k.startswith("blocks.")
        }
        g_dat = torch.Generator(device="cpu").manual_seed(sd * 7919 + 40)
        train_starts_by_seed[sd] = torch.randint(0, max_start, (steps, batch_size), generator=g_dat).tolist()

    arm_results: Dict[str, Dict[str, Any]] = {}
    for arm in arm_names:
        per_seed: List[Dict[str, Any]] = []
        head_params, head_bytes, hbm_in, hbm_out = (0, 0, 0, 0)
        total_params = 0
        for sd in seeds:
            torch.manual_seed(sd)
            torch.cuda.manual_seed_all(sd)
            model = HoloSphereV4LM(arm).to(device)
            cur_sd = model.state_dict()
            for k, v in backbone_init_by_seed[sd].items():
                cur_sd[k].copy_(v)
            model.load_state_dict(cur_sd, strict=True)
            head_params, head_bytes, hbm_in, hbm_out = model.head_spec()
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

                rows = [[256] + list(tr_raw[p : p + train_seq_len]) for p in starts_sd[st]]
                batch = torch.tensor(rows, dtype=torch.long, device=device)
                opt.zero_grad(set_to_none=True)
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg = model(batch[:, :-1], fp16_head_eval=False)
                    loss = F.cross_entropy(lg.float().reshape(-1, 256), batch[:, 1:].reshape(-1))
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()

            torch.cuda.synchronize(device)
            wall_s = time.perf_counter() - t0

            ctx_evals: Dict[str, Dict[str, Any]] = {}
            for ctx_t, _ in EVAL_CONTEXTS:
                bpb_bf16, n_toks = _eval_ctx(model, ctx_t, fp16_head_eval=False)
                bpb_fp16, _ = _eval_ctx(model, ctx_t, fp16_head_eval=True)
                q_fp16 = parse_q(to_q_str(bpb_fp16, 100_000))
                q_bf16 = parse_q(to_q_str(bpb_bf16, 100_000))
                ctx_evals[f"T{ctx_t}"] = {
                    "eval_bpb_q": format_q(q_fp16),
                    "eval_bpb_bf16_q": format_q(q_bf16),
                    "fp16_quant_bpb_diff_q": format_q(abs(q_fp16 - q_bf16)),
                    "eval_tokens": int(n_toks),
                }

            per_seed.append(
                {
                    "seed": int(sd),
                    "train_wall_s_q": to_q_str(wall_s, 1000),
                    "contexts": ctx_evals,
                }
            )
            del model, opt
            torch.cuda.empty_cache()

        mean_by_ctx: Dict[str, str] = {}
        for ctx_t, _ in EVAL_CONTEXTS:
            ck = f"T{ctx_t}"
            mq = sum(parse_q(r["contexts"][ck]["eval_bpb_q"]) for r in per_seed) / Fraction(len(per_seed))
            mean_by_ctx[ck] = format_q(mq)

        arm_results[arm] = {
            "head_params": head_params,
            "head_fp16_bytes": head_bytes,
            "hbm_input_vocab_bytes": hbm_in,
            "hbm_output_vocab_bytes": hbm_out,
            "total_params": total_params,
            "mean_eval_bpb_by_ctx_q": mean_by_ctx,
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
        "rope_base": int(rope_base),
        "batch_size": batch_size,
        "train_seq_len": train_seq_len,
        "steps_per_seed": steps,
        "tokens_per_seed": steps * batch_size * train_seq_len,
        "eval_contexts": [{"seq_len": t, "chunks": c, "eval_bytes": t * c} for t, c in EVAL_CONTEXTS],
        "seeds": seeds,
        "h256_ortho_fp64_max_err_q": to_q_str(h256_ortho_err, 10**12),
        "arms": arm_results,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S157 (HoloSphere-V4 Monarch-2 E2E) Runner")
    parser.add_argument("--nvcc", default="/opt/cuda/bin/nvcc")
    parser.add_argument("--cuobjdump", default="/opt/cuda/bin/cuobjdump")
    parser.add_argument("--corpus-dir", default=str(Path.home() / "hf-releases" / "holosphere-v3-flagship-corpus"))
    parser.add_argument("--steps", type=int, default=300)
    parser.add_argument("--batch-size", type=int, default=2)
    parser.add_argument("--train-seq-len", type=int, default=2048)
    args = parser.parse_args(argv)

    prereg_sha = sha256_file(PREREG_PATH)
    ptx_doc, bench = compile_ptxas_and_run_bench(args.nvcc, args.cuobjdump)
    study = run_e2e_bpb_study(
        Path(args.corpus_dir),
        steps=args.steps,
        batch_size=args.batch_size,
        train_seq_len=args.train_seq_len,
        seeds=[42, 137, 2026],
    )

    arms = study["arms"]
    ctx_summary: Dict[str, Dict[str, Any]] = {}
    g1_all = True
    for ctx_t, _ in EVAL_CONTEXTS:
        ck = f"T{ctx_t}"
        m_sc = parse_q(arms["V3_ScalarFWHT"]["mean_eval_bpb_by_ctx_q"][ck])
        m_v4 = parse_q(arms["V4_Monarch2BiasFWHT"]["mean_eval_bpb_by_ctx_q"][ck])
        m_lr = parse_q(arms["V3_LowRank16Bias"]["mean_eval_bpb_by_ctx_q"][ck])
        m_dn = parse_q(arms["V3_DenseHead"]["mean_eval_bpb_by_ctx_q"][ck])

        s_v4 = [parse_q(r["contexts"][ck]["eval_bpb_q"]) for r in arms["V4_Monarch2BiasFWHT"]["seeds"]]
        s_sc = [parse_q(r["contexts"][ck]["eval_bpb_q"]) for r in arms["V3_ScalarFWHT"]["seeds"]]
        s_lr = [parse_q(r["contexts"][ck]["eval_bpb_q"]) for r in arms["V3_LowRank16Bias"]["seeds"]]

        v4_lt_sc_all = all(a < b for a, b in zip(s_v4, s_sc))
        v4_lt_lr_all = all(a < b for a, b in zip(s_v4, s_lr))
        lift_sc = m_sc - m_v4
        lift_lr = m_lr - m_v4
        gap_dn = m_v4 - m_dn
        dense_span = m_sc - m_dn
        gap_closed = (lift_sc / dense_span) if dense_span > Fraction(0, 1) else Fraction(0, 1)

        ctx_summary[ck] = {
            "v4_lift_over_scalar_q": format_q(lift_sc),
            "v4_lift_over_lowrank16_q": format_q(lift_lr),
            "v4_minus_dense_q": format_q(gap_dn),
            "dense_gap_scalar_minus_dense_q": format_q(dense_span),
            "v4_gap_closed_fraction_q": format_q(gap_closed),
            "v4_lt_scalar_all_seeds": v4_lt_sc_all,
            "v4_lt_lowrank16_all_seeds": v4_lt_lr_all,
        }
        if not (lift_sc >= Fraction(1, 2) and v4_lt_lr_all):
            g1_all = False
        if ctx_t in (2048, 8192) and not (gap_dn <= Fraction(1, 5)):
            g1_all = False

    v3_1l_us = bench["v3_scalar_1l_us_per_tok"]
    v4_1l_us = bench["v4_monarch2_1l_us_per_tok"]
    v3_4l_us = bench["v3_scalar_4l_us_per_tok"]
    v4_4l_us = bench["v4_monarch2_4l_us_per_tok"]
    v4_1l_tps = Fraction(1_000_000, 1) / v4_1l_us
    v4_4l_tps = Fraction(1_000_000, 1) / v4_4l_us

    g2 = (
        ptx_doc["nonzero_spill_kernels"] == 0
        and ptx_doc["total_kernels"] == 2
        and bench["clean_packed_u32"] == 0
        and bench["clean_sys_atomics"] == 0
        and bench["v3_1l_fp64_max_err"] < Fraction(1, 100_000)
        and bench["v4_1l_fp64_max_err"] < Fraction(1, 100_000)
        and bench["v4_4l_fp64_max_err"] < Fraction(1, 100_000)
        and bench["v4_sec16_packed_u32"] == 16
        and bench["v4_sec16_sys_atomics"] == 1
        and bench["v4_sec16_hidden_max_abs_err"] == Fraction(0, 1)
        and bench["v4_sec16_logits_max_abs_err"] == Fraction(0, 1)
        and v4_1l_us <= Fraction(25, 1)
    )
    if g1_all and g2:
        verdict = "CONFIRMED"
    elif g1_all or g2:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    res_doc: Dict[str, Any] = {
        "schema": SCHEMA_RESULTS,
        "protocol_id": "PREREG-S157",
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
        "silicon_e2e_bench": {
            "clean_packed_u32": bench["clean_packed_u32"],
            "clean_sys_atomics": bench["clean_sys_atomics"],
            "v3_1l_fp64_max_err_q": format_q(bench["v3_1l_fp64_max_err"]),
            "v4_1l_fp64_max_err_q": format_q(bench["v4_1l_fp64_max_err"]),
            "v4_4l_fp64_max_err_q": format_q(bench["v4_4l_fp64_max_err"]),
            "v4_sec16_packed_u32": bench["v4_sec16_packed_u32"],
            "v4_sec16_sys_atomics": bench["v4_sec16_sys_atomics"],
            "v4_sec16_hidden_max_abs_err_q": format_q(bench["v4_sec16_hidden_max_abs_err"]),
            "v4_sec16_logits_max_abs_err_q": format_q(bench["v4_sec16_logits_max_abs_err"]),
            "v3_scalar_1l_us_per_tok_q": format_q(v3_1l_us),
            "v4_monarch2_1l_us_per_tok_q": format_q(v4_1l_us),
            "v4_monarch2_1l_tok_per_s_q": format_q(v4_1l_tps),
            "v3_scalar_4l_us_per_tok_q": format_q(v3_4l_us),
            "v4_monarch2_4l_us_per_tok_q": format_q(v4_4l_us),
            "v4_monarch2_4l_tok_per_s_q": format_q(v4_4l_tps),
        },
        "e2e_bpb_study": study,
        "context_summary": ctx_summary,
        "gates": {
            "G1_e2e_multicontext_quality": g1_all,
            "G2_fused_sm86_zero_spill_and_latency": g2,
        },
        "verdict": verdict,
    }
    res_doc["result_sha256"] = canonical_sha256(res_doc)
    RESULTS_OUT.write_text(json.dumps(res_doc, indent=2, sort_keys=True, ensure_ascii=True) + "\n", encoding="ascii")

    sys.stdout.write(
        json.dumps(
            {
                "verdict": verdict,
                "gates": res_doc["gates"],
                "silicon_us": {
                    "v3_1l": round(float(v3_1l_us), 4),
                    "v4_1l": round(float(v4_1l_us), 4),
                    "v4_1l_tok_s": round(float(v4_1l_tps), 1),
                    "v3_4l": round(float(v3_4l_us), 4),
                    "v4_4l": round(float(v4_4l_us), 4),
                    "v4_4l_tok_s": round(float(v4_4l_tps), 1),
                },
                "bpb_means": {
                    arm: {ck: round(float(parse_q(q)), 4) for ck, q in v["mean_eval_bpb_by_ctx_q"].items()}
                    for arm, v in arms.items()
                },
                "gap_closed_pct": {
                    ck: round(100.0 * float(parse_q(v["v4_gap_closed_fraction_q"])), 2)
                    for ck, v in ctx_summary.items()
                },
                "result_sha256": res_doc["result_sha256"],
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
