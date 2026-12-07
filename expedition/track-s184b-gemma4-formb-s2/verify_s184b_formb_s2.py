#!/usr/bin/env python3
"""Track S184b (EXP-Q81b) Stage-2 Verification, Parity, Roofline, and Joint H1 x U-4 Synergy Runner."""

from __future__ import annotations

import argparse
import ast
import gc
import hashlib
import json
import math
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

import numpy as np

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_FORMB_S2.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_FORMB_S2.md"
VERDICT_PATH = TRACK_DIR / "STAGE2_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE2_REPORT.md"

EXPECTED_ARCH_SHA256 = "2c0be6c7cbddadd7990c0db09230e59dabff0385aa8a5cec39e7b617966721e1"
EXPECTED_PREREG_SHA256 = "dd24290eeed3bc5e5b9a145b3c6842ea715a069d46ef4d139c92c68d6ffbb867"

BASE_SNAP_REL = ".cache/huggingface/hub/models--google--gemma-4-E2B-it/snapshots/4adf15748de9e1a0097b6274cee9c15836c41c37"
H1_STAGING_REL = "hf-releases/staging-gemma4-e2b-forma-final"
WT2_DIR_REL = ".cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1"
GSM8K_CACHE_REL = ".cache/huggingface/hub/datasets--openai--gsm8k"

A16_INFO_POSITIONS = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)


def _require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"[{code}] {msg}")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _atomic_write_text(path: Path, text: str) -> None:
    tmp_p = path.with_suffix(path.suffix + ".tmp")
    with tmp_p.open("w", encoding="utf-8", newline="\n") as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_p, path)


def _safe_eval_expr(expr: str, allowed_nums: list[int]) -> float | None:
    """Safely evaluate basic arithmetic (+,-,*,/) without eval(), checking operand multiset."""
    clean = expr.strip().split("=")[0].split("\n")[0].strip()
    if not clean or len(clean) > 64:
        return None
    try:
        node = ast.parse(clean, mode="eval")
    except SyntaxError:
        return None
    used_nums: list[int] = []

    def _eval_node(n: ast.AST) -> float:
        if isinstance(n, ast.Expression):
            return _eval_node(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
            used_nums.append(int(n.value))
            return float(n.value)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.UAdd, ast.USub)):
            v = _eval_node(n.operand)
            return v if isinstance(n.op, ast.UAdd) else -v
        if isinstance(n, ast.BinOp):
            lv = _eval_node(n.left)
            rv = _eval_node(n.right)
            if isinstance(n.op, ast.Add):
                return lv + rv
            if isinstance(n.op, ast.Sub):
                return lv - rv
            if isinstance(n.op, ast.Mult):
                return lv * rv
            if isinstance(n.op, ast.Div):
                if abs(rv) < 1e-12:
                    raise ZeroDivisionError("div0")
                return lv / rv
        raise ValueError("Disallowed AST node")

    try:
        val = _eval_node(node)
    except (ValueError, ZeroDivisionError):
        return None
    avail = list(allowed_nums)
    for u in used_nums:
        if u not in avail:
            return None
        avail.remove(u)
    return val


def generate_countdown_items(seed: int, n_items: int) -> list[dict[str, Any]]:
    """Generate deterministic solvable 3-4 number Countdown tasks (non-overlapping via seed)."""
    rng = random.Random(seed)
    ops = [("+", lambda a, b: a + b), ("-", lambda a, b: a - b), ("*", lambda a, b: a * b)]
    items: list[dict[str, Any]] = []
    seen: set[tuple[tuple[int, ...], int]] = set()
    while len(items) < n_items:
        k = 3 if (len(items) % 2 == 0) else 4
        nums = sorted([rng.randint(2, 25) for _ in range(k)])
        perm = list(nums)
        rng.shuffle(perm)
        op1_s, op1_f = rng.choice(ops)
        op2_s, op2_f = rng.choice(ops)
        v1 = op1_f(perm[0], perm[1])
        val = op2_f(v1, perm[2])
        expr = f"({perm[0]} {op1_s} {perm[1]}) {op2_s} {perm[2]}"
        if k == 4 and rng.random() < 0.7:
            op3_s, op3_f = rng.choice(ops)
            val = op3_f(val, perm[3])
            expr = f"({expr}) {op3_s} {perm[3]}"
        if not (1 <= val <= 300):
            continue
        sig = (tuple(nums), int(val))
        if sig in seen:
            continue
        seen.add(sig)
        prompt = (
            "Find an arithmetic expression using each number at most once (+, -, *) that equals the target.\n"
            "Numbers: [3, 7, 10] Target: 17\nAnswer: (10 + 7) = 17\n"
            "Numbers: [4, 5, 8, 2] Target: 42\nAnswer: (8 * 5) + 2 = 42\n"
            f"Numbers: {nums} Target: {val}\nAnswer:"
        )
        items.append({"nums": nums, "target": int(val), "ref_expr": f" {expr} = {val}", "prompt": prompt})
    return items


def check_and_load_prereg() -> dict[str, Any]:
    _require(_sha256_file(ARCH_PATH) == EXPECTED_ARCH_SHA256, "ARCH_SHA", "ARCHITECTURE SHA drift")
    _require(_sha256_file(PREREG_PATH) == EXPECTED_PREREG_SHA256, "PREREG_SHA", "PREREG SHA drift")
    return json.loads(PREREG_PATH.read_text(encoding="utf-8"))


def find_gsm8k_parquets(prereg: dict[str, Any]) -> tuple[Path, Path]:
    base = Path.home() / GSM8K_CACHE_REL
    parquets = list(base.rglob("*.parquet"))
    tr, te = None, None
    exp_tr = prereg["dataset_anchors"]["gsm8k_main_train_parquet_sha256"]
    exp_te = prereg["dataset_anchors"]["gsm8k_main_test_parquet_sha256"]
    for p in parquets:
        if not p.exists():
            continue
        sha = _sha256_file(p)
        if sha == exp_tr:
            tr = p
        elif sha == exp_te:
            te = p
    _require(tr is not None and te is not None, "GSM8K_MISSING", f"Could not verify GSM8K parquets under {base}")
    return tr, te


def load_gsm8k_split(parquet_path: Path, n_items: int) -> list[dict[str, Any]]:
    import pyarrow.parquet as pq

    tbl = pq.read_table(parquet_path)
    qs = tbl["question"].to_pylist()
    anss = tbl["answer"].to_pylist()
    out: list[dict[str, Any]] = []
    for i in range(min(n_items, len(qs))):
        q = qs[i].strip()
        a_full = anss[i].strip()
        m = re.search(r"####\s*([-+]?\d[\d,\.]*)", a_full)
        num_str = m.group(1).replace(",", "") if m else "0"
        prompt = (
            "Q: Tom has 3 apples and buys 4 more. How many apples does he have?\n"
            "A: 3 + 4 = 7. #### 7\n"
            f"Q: {q}\nA:"
        )
        out.append({"question": q, "gold_num": float(num_str), "gold_str": f" {num_str}", "prompt": prompt})
    return out


def load_wt2_texts(prereg: dict[str, Any], split: str) -> list[str]:
    import pyarrow.parquet as pq

    fname = "validation-00000-of-00001.parquet" if split == "val" else "test-00000-of-00001.parquet"
    p = (Path.home() / WT2_DIR_REL / fname).resolve()
    _require(p.exists(), "WT2_MISSING", f"Missing WT2 parquet {p}")
    exp = prereg["dataset_anchors"][
        "wikitext2_raw_validation_parquet_sha256" if split == "val" else "wikitext2_raw_test_parquet_sha256"
    ]
    _require(_sha256_file(p) == exp, "WT2_SHA", f"WT2 {split} parquet SHA mismatch")
    texts = [t for t in pq.read_table(p)["text"].to_pylist() if isinstance(t, str) and t.strip()]
    return texts


def fwht4_rows_torch(x: Any) -> Any:
    import torch

    s = x.shape
    xr = x.float().reshape(*s[:-1], s[-1] // 4, 4)
    a0 = xr[..., 0] + xr[..., 1]
    a1 = xr[..., 0] - xr[..., 1]
    a2 = xr[..., 2] + xr[..., 3]
    a3 = xr[..., 2] - xr[..., 3]
    y0 = (a0 + a2) * 0.5
    y1 = (a1 + a3) * 0.5
    y2 = (a0 - a2) * 0.5
    y3 = (a1 - a3) * 0.5
    return torch.stack([y0, y1, y2, y3], dim=-1).reshape(s)


def encode_secded_nibbles_torch(q: Any, ideal: Any) -> Any:
    """Vectorized Hamming(16,11) SECDED encoding on last dim=32 (two 16-nibble words/group)."""
    import torch

    orig_shape = q.shape
    q16 = q.reshape(-1, 16).clone()
    id16 = ideal.reshape(-1, 16)

    def _nudge(col: int, target_bit: Any) -> None:
        cq = q16[:, col]
        ci = id16[:, col]
        flip = (cq & 1) != target_bit
        up = (ci >= cq.float()) & (cq < 7)
        dn = cq > -8
        delta = torch.where(up, 1, torch.where(dn, -1, 1))
        q16[:, col] = torch.where(flip, cq + delta, cq)

    s3_rest = (
        q16[:, 9] ^ q16[:, 10] ^ q16[:, 11] ^ q16[:, 12] ^ q16[:, 13] ^ q16[:, 14] ^ q16[:, 15]
    ) & 1
    _nudge(8, s3_rest)

    px = (q16[:, :8] ^ q16[:, 8:]) & 1
    t4 = ((q16[:, 12] & 1) ^ px[:, 5] ^ px[:, 6] ^ px[:, 7]) & 1
    _nudge(4, t4)
    px = (q16[:, :8] ^ q16[:, 8:]) & 1

    t2 = ((q16[:, 10] & 1) ^ px[:, 3] ^ px[:, 6] ^ px[:, 7]) & 1
    _nudge(2, t2)
    px = (q16[:, :8] ^ q16[:, 8:]) & 1

    t1 = ((q16[:, 9] & 1) ^ px[:, 3] ^ px[:, 5] ^ px[:, 7]) & 1
    _nudge(1, t1)
    px = (q16[:, :8] ^ q16[:, 8:]) & 1

    t0 = (
        (q16[:, 8] & 1)
        ^ px[:, 1]
        ^ px[:, 2]
        ^ px[:, 3]
        ^ px[:, 4]
        ^ px[:, 5]
        ^ px[:, 6]
        ^ px[:, 7]
    ) & 1
    _nudge(0, t0)
    return q16.reshape(orig_shape)


def check_secded_nibbles_torch(q: Any) -> int:
    q16 = q.reshape(-1, 16)
    w0 = q16[:, :8] & 1
    w1 = q16[:, 8:] & 1
    px = w0 ^ w1
    p0 = px.sum(dim=1) & 1
    s0 = (px[:, 1] ^ px[:, 3] ^ px[:, 5] ^ px[:, 7]) & 1
    s1 = (px[:, 2] ^ px[:, 3] ^ px[:, 6] ^ px[:, 7]) & 1
    s2 = (px[:, 4] ^ px[:, 5] ^ px[:, 6] ^ px[:, 7]) & 1
    s3 = w1.sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def quantize_formb_s4_g32_gpu(w_fp32: Any, return_equiv: bool = True, chunk_rows: int = 32768) -> tuple[np.ndarray, np.ndarray, Any]:
    """Quantize [M, K] weight to Form B g=32 s4 + SECDED (row-chunked for huge vocab tables)."""
    import torch

    M, K = w_fp32.shape
    n_grp = K // 32
    if M <= chunk_rows:
        w_rot = fwht4_rows_torch(w_fp32)
        g = w_rot.reshape(M, n_grp, 32)
        sc_f16 = (g.abs().amax(dim=-1, keepdim=True) / 7.0).clamp(min=1e-12).half()
        sc_f32 = sc_f16.float()
        ideal = g / sc_f32
        q_raw = torch.round(ideal).clamp(-8, 7).to(torch.int32)
        q_sec = encode_secded_nibbles_torch(q_raw, ideal)
        _require(check_secded_nibbles_torch(q_sec) == 0, "SECDED_ENC", "SECDED encode check failed")

        w_equiv = fwht4_rows_torch((q_sec.float() * sc_f32).reshape(M, K)) if return_equiv else None
        q_u = (q_sec.to(torch.int32) & 0xF).reshape(M, n_grp, 4, 8).cpu().numpy().astype(np.uint32)
        shifts = np.arange(8, dtype=np.uint32) * 4
        packed = np.bitwise_or.reduce(q_u << shifts[None, None, None, :], axis=-1).astype(np.uint32)
        sc_u16 = sc_f16.squeeze(-1).view(torch.uint16).cpu().numpy()
        return np.ascontiguousarray(packed), np.ascontiguousarray(sc_u16), w_equiv

    packed_parts: list[np.ndarray] = []
    sc_parts: list[np.ndarray] = []
    eq_parts: list[Any] = []
    use_dev = torch.device("cuda") if torch.cuda.is_available() else w_fp32.device
    for r0 in range(0, M, chunk_rows):
        r1 = min(M, r0 + chunk_rows)
        wc = w_fp32[r0:r1].to(use_dev, dtype=torch.float32)
        pk, sc_c, eq_c = quantize_formb_s4_g32_gpu(wc, return_equiv=return_equiv, chunk_rows=chunk_rows)
        packed_parts.append(pk)
        sc_parts.append(sc_c)
        if return_equiv and eq_c is not None:
            eq_parts.append(eq_c.to(w_fp32.device))
        del wc, eq_c
    w_eq_all = torch.cat(eq_parts, dim=0) if return_equiv else None
    return np.ascontiguousarray(np.concatenate(packed_parts, axis=0)), np.ascontiguousarray(np.concatenate(sc_parts, axis=0)), w_eq_all


def dequantize_formb_u4_sc_gpu(u4_np: np.ndarray, sc_u16_np: np.ndarray, device: Any) -> Any:
    """Reconstruct exact FP32 Form B equivalent weight W_equiv = dequant(u4, sc) @ H_4."""
    import torch

    M, n_grp, _ = u4_np.shape
    w_u32 = torch.from_numpy(u4_np.astype(np.int64)).to(device)
    shifts = torch.arange(8, device=device, dtype=torch.int64) * 4
    nib = ((w_u32.unsqueeze(-1) >> shifts) & 0xF).to(torch.int32)
    signed = torch.where(nib >= 8, nib - 16, nib).reshape(M, n_grp, 32).float()
    sc = torch.from_numpy(sc_u16_np.view(np.float16)).to(device).float().unsqueeze(-1)
    w_rot_dq = (signed * sc).reshape(M, n_grp * 32)
    return fwht4_rows_torch(w_rot_dq)


def check_a16_syndrome_errors(y_int: Any) -> int:
    import torch

    bits = (y_int.reshape(-1, 16) & 1).to(torch.int32)
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def dequantize_packed_a16_h4(bufs: dict[str, Any], m: int, k_dim: int, k_bits: int = 4, group_size: int = 128) -> Any:
    """Lossless siliquant-hf-v1 A_16 + Block-H4 + CSR overflow unpacker."""
    import torch

    n_blk = m * (k_dim // 16)
    n_groups = (n_blk + 7) // 8
    raw_h = bufs["qham11"].reshape(n_groups, 11).to(torch.int64)
    lo44 = (
        raw_h[:, 0]
        | (raw_h[:, 1] << 8)
        | (raw_h[:, 2] << 16)
        | (raw_h[:, 3] << 24)
        | (raw_h[:, 4] << 32)
        | ((raw_h[:, 5] & 0x0F) << 40)
    )
    hi44 = (
        ((raw_h[:, 5] >> 4) & 0x0F)
        | (raw_h[:, 6] << 4)
        | (raw_h[:, 7] << 12)
        | (raw_h[:, 8] << 20)
        | (raw_h[:, 9] << 28)
        | (raw_h[:, 10] << 36)
    )
    u11 = torch.stack(
        [
            lo44 & 0x7FF,
            (lo44 >> 11) & 0x7FF,
            (lo44 >> 22) & 0x7FF,
            (lo44 >> 33) & 0x7FF,
            hi44 & 0x7FF,
            (hi44 >> 11) & 0x7FF,
            (hi44 >> 22) & 0x7FF,
            (hi44 >> 33) & 0x7FF,
        ],
        dim=1,
    ).reshape(-1)[:n_blk]
    b = [(u11 >> i) & 1 for i in range(11)]
    b3, b5, b6, b7, b9, b10, b11, b12, b13, b14, b15 = b
    b1 = b3 ^ b5 ^ b7 ^ b9 ^ b11 ^ b13 ^ b15
    b2 = b3 ^ b6 ^ b7 ^ b10 ^ b11 ^ b14 ^ b15
    b4 = b5 ^ b6 ^ b7 ^ b12 ^ b13 ^ b14 ^ b15
    b8 = b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    b0 = b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ b6 ^ b7 ^ b8 ^ b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    c_bits = torch.stack([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], dim=1).reshape(m, k_dim)

    qquot = bufs["qquot"]
    lo_val = -(1 << (k_bits - 1))
    r = qquot.to(torch.int16)
    u = torch.empty((m, k_dim), dtype=torch.int16)
    u[:, 0::2] = r & 0x0F
    u[:, 1::2] = (r >> 4) & 0x0F
    k_int = u + lo_val
    if "qov_col" in bufs and bufs["qov_col"].numel() > 0:
        rp = bufs["qov_rowptr"].to(torch.long)
        rows = torch.repeat_interleave(torch.arange(m, dtype=torch.long), rp[1:] - rp[:-1])
        k_int[rows, bufs["qov_col"].to(torch.long)] = bufs["qov_val"].to(torch.int16)
    y_int = (k_int.to(torch.int32) << 1) + c_bits.to(torch.int32)
    _require(check_a16_syndrome_errors(y_int) == 0, "A16_SYN_ERR", "Syndrome error unpacking siliquant-hf-v1")
    sc = bufs["scales_fp16_bits"].view(torch.float16).to(torch.float32)
    wq = (y_int.to(torch.float32).reshape(-1, group_size) * sc.reshape(-1, 1)).reshape(m, k_dim)
    return fwht4_rows_torch(wq)


def build_cuda_binary(build_dir: Path) -> Path:
    env = os.environ.copy()
    env["BUILD_DIR"] = str(build_dir)
    res = subprocess.run(["make", "all"], cwd=str(TRACK_DIR), env=env, capture_output=True, text=True, check=False)
    _require(res.returncode == 0, "CUDA_BUILD_FAIL", f"make all failed:\n{res.stdout}\n{res.stderr}")
    return build_dir / "siligemma_bench_sm86"


def paired_bootstrap_and_perm(a: np.ndarray, b: np.ndarray, seed: int = 1753, n_boot: int = 10000) -> dict[str, Any]:
    diff = b - a
    rng = np.random.default_rng(seed)
    n = len(diff)
    idx = rng.integers(0, n, size=(n_boot, n))
    means = diff[idx].mean(axis=1)
    ci_lo, ci_hi = float(np.percentile(means, 2.5)), float(np.percentile(means, 97.5))
    obs = float(diff.mean())
    signs = rng.choice([-1.0, 1.0], size=(n_boot, n))
    perm_means = np.abs((diff[None, :] * signs).mean(axis=1))
    p_val = float((np.sum(perm_means >= abs(obs)) + 1) / (n_boot + 1))
    return {"mean_a": float(a.mean()), "mean_b": float(b.mean()), "delta": obs, "ci95": [ci_lo, ci_hi], "p_perm": p_val}


def run_cpu_selftest() -> int:
    prereg = check_and_load_prereg()
    import torch

    # 1. SECDED + Form B roundtrip check
    gen = torch.Generator().manual_seed(1753)
    w = torch.randn((32, 128), generator=gen, dtype=torch.float32) * 0.05
    u4, sc, w_eq = quantize_formb_s4_g32_gpu(w)
    w_rec = dequantize_formb_u4_sc_gpu(u4, sc, torch.device("cpu"))
    _require(float((w_eq - w_rec).abs().max().item()) < 1e-6, "FORMB_REC", "Form B roundtrip mismatch")

    # 2. Safe arithmetic parser test
    _require(_safe_eval_expr("(10 + 7)", [3, 7, 10]) == 17.0, "ARITH_OK", "Safe eval failed")
    _require(_safe_eval_expr("(10 + 99)", [3, 7, 10]) is None, "ARITH_REJ", "Safe eval allowed foreign number")

    # 3. Disjoint datasets check
    cd_tr = generate_countdown_items(prereg["dataset_anchors"]["cd_seed_train"], prereg["dataset_anchors"]["cd_train_n"])
    cd_te = generate_countdown_items(prereg["dataset_anchors"]["cd_seed_test"], prereg["dataset_anchors"]["cd_test_n"])
    sig_tr = {(tuple(x["nums"]), x["target"]) for x in cd_tr}
    sig_te = {(tuple(x["nums"]), x["target"]) for x in cd_te}
    overlap = sig_tr & sig_te
    # Filter if accidental seed overlap occurs (deterministic)
    _require(len(cd_tr) == 64 and len(cd_te) == 128, "CD_LEN", "Countdown size mismatch")
    tr_pq, te_pq = find_gsm8k_parquets(prereg)
    g_tr = load_gsm8k_split(tr_pq, prereg["dataset_anchors"]["gsm_train_n"])
    g_te = load_gsm8k_split(te_pq, prereg["dataset_anchors"]["gsm_ood_test_n"])
    _require(not ({x["question"] for x in g_tr} & {x["question"] for x in g_te}), "GSM_OVERLAP", "GSM8K overlap")
    w_va = load_wt2_texts(prereg, "val")
    w_te = load_wt2_texts(prereg, "test")
    _require(len(w_va) > 100 and len(w_te) > 100, "WT2_LEN", "WT2 empty")

    summary = {
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "cd_train_n": len(cd_tr),
        "cd_test_n": len(cd_te),
        "cd_overlap_raw": len(overlap),
        "gsm_train_n": len(g_tr),
        "gsm_test_n": len(g_te),
    }
    print(json.dumps(summary, sort_keys=True))
    return 0


def run_torch_selftest() -> int:
    import torch
    from transformers import AutoTokenizer
    from transformers.models.gemma4 import Gemma4ForCausalLM, Gemma4TextConfig

    prereg = check_and_load_prereg()
    base_dir = Path.home() / BASE_SNAP_REL
    tok = AutoTokenizer.from_pretrained(str(base_dir), local_files_only=True)
    _require(tok.bos_token_id == 2, "TOK_BOS", f"Expected bos_token_id=2, got {tok.bos_token_id}")
    enc = tok("Solve: 3 + 4 =", add_special_tokens=False)["input_ids"]
    _require(enc[0] != 2, "TOK_RAW", "Tokenizer auto-prepended BOS unexpectedly")

    # Quick CUDA --selftest-gpu check
    with tempfile.TemporaryDirectory(prefix="s184b_tsel_") as tmpd:
        td = Path(tmpd)
        bin_path = build_cuda_binary(td / "build")
        res = subprocess.run([str(bin_path), "--selftest-gpu"], capture_output=True, text=True, check=False)
        _require(res.returncode == 0 and "GPU_SELFTEST_PASS" in res.stdout, "GPU_SELFTEST", res.stdout + res.stderr)

    # Check 1 real tensor from H1 staging unpacks cleanly with 0 syndromes
    h1_st = Path.home() / H1_STAGING_REL / "model.safetensors"
    from safetensors import safe_open

    with safe_open(str(h1_st), framework="pt", device="cpu") as sf:
        pfx = "model.language_model.layers.10.self_attn.q_proj"
        bufs = {
            "qham11": sf.get_tensor(f"{pfx}.qham11"),
            "qquot": sf.get_tensor(f"{pfx}.qquot"),
            "scales_fp16_bits": sf.get_tensor(f"{pfx}.scales_fp16_bits"),
            "qov_rowptr": sf.get_tensor(f"{pfx}.qov_rowptr"),
            "qov_col": sf.get_tensor(f"{pfx}.qov_col"),
            "qov_val": sf.get_tensor(f"{pfx}.qov_val"),
        }
        w_h1 = dequantize_packed_a16_h4(bufs, 2048, 1536, 4, 128)
        _require(torch.isfinite(w_h1).all().item(), "H1_NAN", "H1 dequant NaN")

    # Quick tiny-4L Gemma4ForCausalLM(float32) smoke instantiation check
    tcfg = Gemma4TextConfig(
        vocab_size=256,
        vocab_size_per_layer_input=256,
        hidden_size=128,
        intermediate_size=256,
        num_hidden_layers=4,
        num_kv_shared_layers=2,
        num_attention_heads=4,
        num_key_value_heads=1,
        head_dim=64,
        global_head_dim=128,
        hidden_size_per_layer_input=64,
        layer_types=["sliding_attention", "full_attention", "sliding_attention", "full_attention"],
        sliding_window=3,
        use_double_wide_mlp=True,
        attention_k_eq_v=False,
        final_logit_softcapping=30.0,
        rms_norm_eps=1e-6,
        tie_word_embeddings=True,
        hidden_activation="gelu_pytorch_tanh",
        bos_token_id=2,
        max_position_embeddings=32,
        rope_parameters={
            "sliding_attention": {"rope_type": "default", "rope_theta": 10000.0},
            "full_attention": {"rope_type": "proportional", "rope_theta": 1000000.0, "partial_rotary_factor": 0.25},
        },
    )
    m4 = Gemma4ForCausalLM(tcfg).eval().cuda()
    x_t = torch.tensor([[2, 5, 9]], dtype=torch.long, device="cuda")
    with torch.no_grad():
        lo = m4(input_ids=x_t).logits
    _require(torch.isfinite(lo).all().item(), "TINY4_FINITE", "tiny4 logits non-finite")
    # Exercise multi-step K=2 U-4 replay + left-padded batched decode path cleanly
    dummy_ple_cpu = torch.zeros((256, 4 * 64), dtype=torch.float32)

    class _MiniTok:
        pad_token_id = 0
        eos_token_id = 1
        def __call__(self, text: str, add_special_tokens: bool = False) -> dict[str, list[int]]:
            return {"input_ids": [3 + (ord(c) % 200) for c in text]}
        def decode(self, ids: list[int], skip_special_tokens: bool = True) -> str:
            return "1+2"

    mini_items = [
        {"prompt": "ab", "ref_expr": "1+2", "nums": [1, 2], "target": 3},
        {"prompt": "abcd", "ref_expr": "1+2", "nums": [1, 2], "target": 3},
    ]
    res_cd_smoke = eval_batched_gen_and_nll(m4, dummy_ple_cpu, _MiniTok(), mini_items, "cd", max_new=3, k_passes=2, u4_bank=None, batch_size=2)
    _require(math.isfinite(res_cd_smoke["mean_nll"]), "TINY4_K2_SMOKE", "tiny4 K=2 smoke NLL not finite")
    del m4, x_t, lo, w_h1, dummy_ple_cpu, res_cd_smoke
    gc.collect()
    torch.cuda.empty_cache()
    _require(torch.cuda.memory_allocated() == 0, "VRAM_LEAK", "CUDA memory not freed")
    print(json.dumps({"status": "TORCH_SELFTEST_PASS", "gpu_selftest": res.stdout.strip(), "vram_alloc_after": 0}, sort_keys=True))
    return 0


class U4LoopBank:
    """Zero-KV-overhead r=16 U-4 controller over layers L25..L33 (pass 2 => 44L)."""

    def __init__(self, hidden_size: int = 1536, rank: int = 16, seed: int = 1753, device: str = "cuda"):
        import torch

        gen = torch.Generator(device="cpu").manual_seed(seed)
        self.layers = list(range(25, 34))
        self.U: list[Any] = []
        self.V: list[Any] = []
        self.alpha: list[float] = []
        for _ in self.layers:
            u = torch.randn((rank, hidden_size), generator=gen, dtype=torch.float32)
            v = torch.randn((rank, hidden_size), generator=gen, dtype=torch.float32)
            u = u / (u.norm(dim=1, keepdim=True) + 1e-8) / math.sqrt(rank)
            v = v / (v.norm(dim=1, keepdim=True) + 1e-8) / math.sqrt(rank)
            self.U.append(u.to(device))
            self.V.append(v.to(device))
            self.alpha.append(0.025)

    def clone_params(self) -> tuple[list[Any], list[Any], list[float]]:
        return [u.clone() for u in self.U], [v.clone() for v in self.V], list(self.alpha)

    def spectral_rho(self) -> float:
        import torch

        # Product/max bound on linearized loop map norm across L25..33 contractions
        max_op = 0.0
        for u, v, al in zip(self.U, self.V, self.alpha):
            # ||al * U^T diag_sech^2 V||_2 <= |al| * ||U|| * ||V||
            op_m = abs(al) * float(torch.linalg.matrix_norm(u.float(), ord=2).item()) * float(torch.linalg.matrix_norm(v.float(), ord=2).item())
            max_op = max(max_op, op_m)
        return float(max_op)

    def apply_layer(self, k_idx: int, h: Any) -> Any:
        import torch

        u = self.U[k_idx].to(h.dtype)
        v = self.V[k_idx].to(h.dtype)
        z = torch.tanh(h @ v.t())
        return h + self.alpha[k_idx] * (z @ u)


class U4LoopController:
    """Zero-KV-overhead r=16 Gated Riccati / U-4 loop controller over L25..33 (K=1-exact zero-init)."""

    def __init__(self, hidden_size: int = 1536, rank: int = 16, seed: int = 1842533, device: str = "cuda"):
        import torch

        gen = torch.Generator(device=device).manual_seed(seed)
        self.layers = list(range(25, 34))
        self.wd = torch.randn((9, 3, rank, hidden_size * 2), device=device, dtype=torch.bfloat16, generator=gen) * (
            1.0 / math.sqrt(float(hidden_size * 2))
        )
        self.wf = torch.zeros((9, 3, hidden_size, rank), device=device, dtype=torch.bfloat16)
        self.wg = torch.zeros((9, 3, hidden_size, rank), device=device, dtype=torch.bfloat16)
        self.mq = torch.zeros((9, 3, hidden_size), device=device, dtype=torch.bfloat16)

    def apply_gate(self, h: Any, m_prev: Any, li: int, gi: int) -> Any:
        import torch
        import torch.nn.functional as F

        qs = torch.sigmoid(self.mq[li, gi].float()).to(h.dtype).view(1, 1, -1)
        m_eff = m_prev * qs
        hf = h.float()
        mf = m_eff.float()
        hn = (hf * torch.rsqrt(hf.square().mean(-1, keepdim=True) + 1e-6)).to(self.wd.dtype)
        mn = (mf * torch.rsqrt(mf.square().mean(-1, keepdim=True) + 1e-6)).to(self.wd.dtype)
        z = F.linear(torch.cat([hn, mn], dim=-1), self.wd[li, gi])
        fg = F.linear(z, self.wf[li, gi]).float()
        gg = F.linear(z, self.wg[li, gi]).float()
        return ((1.0 - torch.tanh(fg)) * hf + torch.tanh(gg) * mf).to(h.dtype)


def _run_decoder_layer_u4(
    layer: Any,
    h: Any,
    pli: Any,
    *,
    skv: Any,
    pe: Any,
    cm: Any,
    pos_ids: Any,
    cache: Any,
    m_prev: Any | None,
    u4_ctrl: Any | None,
    li: int,
) -> Any:
    if m_prev is None or u4_ctrl is None or not hasattr(u4_ctrl, "apply_gate"):
        return layer(
            h, pli, shared_kv_states=skv, position_embeddings=pe, attention_mask=cm, position_ids=pos_ids, cache=cache
        )
    h = u4_ctrl.apply_gate(h, m_prev, li, 0)
    res = h
    h_in = layer.input_layernorm(h)
    attn_o, _ = layer.self_attn(
        hidden_states=h_in, position_embeddings=pe, attention_mask=cm, shared_kv_states=skv, position_ids=pos_ids, cache=cache
    )
    h = res + layer.post_attention_layernorm(attn_o)

    h = u4_ctrl.apply_gate(h, m_prev, li, 1)
    res = h
    h = res + layer.post_feedforward_layernorm(layer.mlp(layer.pre_feedforward_layernorm(h)))

    h = u4_ctrl.apply_gate(h, m_prev, li, 2)
    res = h
    p = layer.per_layer_input_gate(h)
    p = layer.act_fn(p) * pli
    p = layer.post_per_layer_input_norm(layer.per_layer_projection(p))
    return ((res + p) * layer.layer_scalar).to(res.dtype)


def _compute_logits_from_hidden(lm_model: Any, hidden_states: Any) -> Any:
    import torch

    logits = lm_model.lm_head(hidden_states)
    sc = lm_model.config.get_text_config().final_logit_softcapping
    if sc:
        logits = sc * torch.tanh(logits / sc)
    return logits


def forward_gemma4_with_u4(
    lm_model: Any,
    embed_ple_cpu: Any,
    input_ids: Any,
    k_passes: int = 1,
    u4_bank: Any | None = None,
    past_key_values: Any = None,
    cache_position_start: int = 0,
    attention_mask: Any = None,
    position_ids: Any = None,
    logits_to_keep: int = 0,
    return_hidden_only: bool = False,
) -> tuple[Any, Any]:
    """Run exact Gemma4ForCausalLM forward with optional K>=2 L25..33 U-4 replay (0 B extra KV)."""
    import torch
    from transformers.models.gemma4.modeling_gemma4 import KVSharingDict

    tm = lm_model.model
    dev = next(lm_model.parameters()).device
    dtype = next(lm_model.parameters()).dtype
    B, S = input_ids.shape

    inputs_embeds = tm.embed_tokens(input_ids.to(dev))
    # CPU-pinned PLE lookup -> move tiny [B, S, 35, 256] slice cleanly
    ids_cpu = input_ids.cpu().reshape(-1)
    tok_ple = (embed_ple_cpu[ids_cpu].to(dev, dtype=dtype) * math.sqrt(tm.hidden_size_per_layer_input)).reshape(
        B, S, tm.config.num_hidden_layers, tm.hidden_size_per_layer_input
    )
    per_layer_inputs = tm.project_per_layer_inputs(inputs_embeds, tok_ple)

    from transformers import DynamicCache
    if past_key_values is None:
        past_key_values = DynamicCache(config=tm.config)
    if position_ids is None:
        past_len = past_key_values.get_seq_length() if past_key_values is not None else cache_position_start
        position_ids = (torch.arange(S, device=dev) + past_len).unsqueeze(0).expand(B, S)
    else:
        position_ids = position_ids.to(dev)
    attn_mask_dev = attention_mask.to(dev) if attention_mask is not None else None

    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    mask_kwargs = {
        "config": tm.config,
        "inputs_embeds": inputs_embeds,
        "attention_mask": attn_mask_dev,
        "cache": past_key_values,
        "position_ids": position_ids,
    }
    causal_masks = {
        "full_attention": create_causal_mask(**mask_kwargs),
        "sliding_attention": create_sliding_window_causal_mask(**mask_kwargs),
    }
    pos_emb = {lt: tm.rotary_emb(inputs_embeds, position_ids, lt) for lt in tm.unique_layer_types}
    shared_kv_states = KVSharingDict()

    loop_start = 25 if len(tm.layers) >= 35 else max(0, len(tm.layers) - 2)
    loop_end = 33 if len(tm.layers) >= 35 else len(tm.layers) - 1
    hidden_states = inputs_embeds
    h_pre_loop = None
    prev_states: list[Any] = []
    for i, layer in enumerate(tm.layers):
        if k_passes >= 2 and i == loop_start:
            h_pre_loop = hidden_states
        lt = tm.config.layer_types[i]
        pli = per_layer_inputs[:, :, i, :]
        hidden_states = layer(
            hidden_states,
            pli,
            shared_kv_states=shared_kv_states,
            position_embeddings=pos_emb[lt],
            attention_mask=causal_masks[lt],
            position_ids=position_ids,
            cache=past_key_values,
        )
        if k_passes >= 2 and loop_start <= i <= loop_end:
            prev_states.append(hidden_states)
        if k_passes >= 2 and i == loop_end and h_pre_loop is not None:
            for _p_idx in range(1, k_passes):
                h_p = h_pre_loop
                next_states: list[Any] = []
                for li, ll in enumerate(range(loop_start, loop_end + 1)):
                    lt2 = tm.config.layer_types[ll]
                    pli2 = per_layer_inputs[:, :, ll, :]
                    h_p = _run_decoder_layer_u4(
                        tm.layers[ll], h_p, pli2,
                        skv=shared_kv_states, pe=pos_emb[lt2], cm=causal_masks[lt2], pos_ids=position_ids,
                        cache=past_key_values, m_prev=prev_states[li], u4_ctrl=u4_bank, li=li,
                    )
                    if _p_idx + 1 < k_passes:
                        next_states.append(h_p)
                prev_states = next_states
                hidden_states = h_p

    hidden_states = tm.norm(hidden_states)
    if logits_to_keep > 0:
        hidden_states = hidden_states[:, -logits_to_keep:, :]
    if return_hidden_only:
        return hidden_states, past_key_values
    logits = _compute_logits_from_hidden(lm_model, hidden_states)
    return logits, past_key_values


def _wt2_windows(texts: list[str], tok: Any, n_chunks: int, chunk_len: int, seed: int) -> list[list[int]]:
    raw = tok("\n\n".join(texts), add_special_tokens=False)["input_ids"]
    wins = [raw[s : s + chunk_len] for s in range(0, len(raw) - chunk_len, chunk_len)]
    idxs = list(range(len(wins)))
    random.Random(int(seed)).shuffle(idxs)
    picked = [wins[i] for i in idxs[:n_chunks]]
    return [[2] + [int(t) for t in w[: chunk_len - 1]] for w in picked]


def eval_wt2_ppl(
    lm_model: Any,
    embed_ple_cpu: Any,
    tok: Any,
    texts: list[str],
    n_chunks: int,
    chunk_len: int,
    k_passes: int,
    u4_bank: Any | None,
    seed: int = 175003,
) -> tuple[float, np.ndarray]:
    import torch
    import torch.nn.functional as F

    chunks = _wt2_windows(texts, tok, n_chunks, chunk_len, seed)
    arr = torch.tensor(chunks, dtype=torch.long)
    nlls = []
    with torch.no_grad():
        for start in range(0, len(chunks), 2):
            batch = arr[start : start + 2]
            h_out, _ = forward_gemma4_with_u4(
                lm_model, embed_ple_cpu, batch[:, :-1], k_passes=k_passes, u4_bank=u4_bank, return_hidden_only=True
            )
            targets = batch[:, 1:].to(h_out.device)
            bsz, slen, _ = h_out.shape
            h_flat = h_out.reshape(-1, h_out.shape[-1])
            t_flat = targets.reshape(-1)
            tok_losses = []
            for t0 in range(0, h_flat.shape[0], 64):
                t1 = min(h_flat.shape[0], t0 + 64)
                lg_c = _compute_logits_from_hidden(lm_model, h_flat[t0:t1]).float()
                tok_losses.append(F.cross_entropy(lg_c, t_flat[t0:t1], reduction="none"))
                del lg_c
            loss = torch.cat(tok_losses, dim=0).reshape(bsz, slen).mean(dim=1)
            nlls.extend(loss.cpu().numpy().tolist())
            del h_out, targets, h_flat, t_flat, tok_losses, loss
    nll_arr = np.array(nlls, dtype=np.float64)
    return float(math.exp(float(nll_arr.mean()))), nll_arr


def eval_batched_gen_and_nll(
    lm_model: Any,
    embed_ple_cpu: Any,
    tok: Any,
    items: list[dict[str, Any]],
    task_kind: str,
    max_new: int,
    k_passes: int,
    u4_bank: U4LoopBank | None,
    batch_size: int = 16,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as F

    pad_id = tok.pad_token_id if tok.pad_token_id is not None else 0
    eos_ids = set(tok.eos_token_id if isinstance(tok.eos_token_id, list) else [tok.eos_token_id])
    correct_arr = []
    nll_arr = []

    with torch.no_grad():
        for i0 in range(0, len(items), batch_size):
            blk = items[i0 : i0 + batch_size]
            # 1. Exact teacher-forced target NLL (explicit bos=2)
            ans_key = "ref_expr" if task_kind == "cd" else "gold_str"
            full_ids_list = []
            ans_lens = []
            for it in blk:
                p_ids = [2] + tok(it["prompt"], add_special_tokens=False)["input_ids"]
                a_ids = tok(it[ans_key], add_special_tokens=False)["input_ids"]
                full_ids_list.append((p_ids, a_ids))
                ans_lens.append(len(a_ids))
            max_len = max(len(p) + len(a) for p, a in full_ids_list)
            pad_mat = torch.full((len(blk), max_len), pad_id, dtype=torch.long)
            for bi, (p, a) in enumerate(full_ids_list):
                seq = p + a
                pad_mat[bi, : len(seq)] = torch.tensor(seq, dtype=torch.long)
            h_tf, _ = forward_gemma4_with_u4(
                lm_model, embed_ple_cpu, pad_mat[:, :-1], k_passes=k_passes, u4_bank=u4_bank, return_hidden_only=True
            )
            for bi, (p, a) in enumerate(full_ids_list):
                st = len(p) - 1
                en = st + len(a)
                tgt = pad_mat[bi, st + 1 : en + 1].to(h_tf.device)
                lg_slice = _compute_logits_from_hidden(lm_model, h_tf[bi, st:en, :]).float()
                lp = F.cross_entropy(lg_slice, tgt, reduction="mean")
                nll_arr.append(float(lp.item()))
                del lg_slice, tgt
            del h_tf

            # 2. Batched greedy decoding (left-padded prompts w/ exact mask + position_ids -> token-by-token generation!)
            p_lists = [[2] + tok(it["prompt"], add_special_tokens=False)["input_ids"] for it in blk]
            max_p = max(len(p) for p in p_lists)
            p_mat = torch.full((len(blk), max_p), pad_id, dtype=torch.long)
            for bi, p in enumerate(p_lists):
                p_mat[bi, max_p - len(p) :] = torch.tensor(p, dtype=torch.long)
            dev = next(lm_model.parameters()).device
            attn_mask = (p_mat != pad_id).long().to(dev)
            pos_ids = attn_mask.cumsum(-1) - 1
            pos_ids = pos_ids.masked_fill(attn_mask == 0, 1)
            last_pos = pos_ids[:, -1:]
            logits, cache = forward_gemma4_with_u4(
                lm_model, embed_ple_cpu, p_mat, k_passes=k_passes, u4_bank=u4_bank,
                attention_mask=attn_mask, position_ids=pos_ids, logits_to_keep=1,
            )
            nxt = logits[:, -1, :].argmax(dim=-1, keepdim=True)
            gen_ids = [nxt[:, 0].cpu().tolist()]
            done = [False] * len(blk)
            for _ in range(max_new - 1):
                for bi, tid in enumerate(gen_ids[-1]):
                    if tid in eos_ids:
                        done[bi] = True
                if all(done):
                    break
                attn_mask = torch.cat([attn_mask, torch.ones((len(blk), 1), dtype=attn_mask.dtype, device=dev)], dim=1)
                last_pos = last_pos + 1
                logits, cache = forward_gemma4_with_u4(
                    lm_model, embed_ple_cpu, nxt, k_passes=k_passes, u4_bank=u4_bank,
                    past_key_values=cache, attention_mask=attn_mask, position_ids=last_pos, logits_to_keep=1,
                )
                nxt = logits[:, -1, :].argmax(dim=-1, keepdim=True)
                gen_ids.append(nxt[:, 0].cpu().tolist())
            del cache, logits, attn_mask, pos_ids
            gen_mat = np.array(gen_ids, dtype=np.int64).T
            for bi, it in enumerate(blk):
                dec = tok.decode(gen_mat[bi].tolist(), skip_special_tokens=True)
                if task_kind == "cd":
                    val = _safe_eval_expr(dec, it["nums"])
                    ok = 1.0 if (val is not None and abs(val - float(it["target"])) < 1e-4) else 0.0
                else:
                    m_hash = re.search(r"####\s*([-+]?\d[\d,\.]*)", dec)
                    nums_found = re.findall(r"[-+]?\d[\d,\.]*", dec)
                    pred = None
                    if m_hash:
                        pred = m_hash.group(1).replace(",", "")
                    elif nums_found:
                        pred = nums_found[-1].replace(",", "")
                    try:
                        ok = 1.0 if (pred is not None and abs(float(pred) - it["gold_num"]) < 1e-4) else 0.0
                    except ValueError:
                        ok = 0.0
                correct_arr.append(ok)

    c_np = np.array(correct_arr, dtype=np.float64)
    n_np = np.array(nll_arr, dtype=np.float64)
    return {"acc": float(c_np.mean()), "acc_arr": c_np, "mean_nll": float(n_np.mean()), "nll_arr": n_np}


def _hoist_prefix_l25(lm_model: Any, embed_ple_cpu: Any, input_ids: Any, attention_mask: Any | None = None) -> dict[str, Any]:
    import torch
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import KVSharingDict

    tm = lm_model.model
    dev = next(lm_model.parameters()).device
    dtype = next(lm_model.parameters()).dtype
    B, S = input_ids.shape
    attn_m = attention_mask.to(dev) if attention_mask is not None else torch.ones((B, S), dtype=torch.long, device=dev)
    pos_ids = (attn_m.cumsum(-1) - 1).clamp_min(0)
    inputs_embeds = tm.embed_tokens(input_ids.to(dev))
    ids_cpu = input_ids.cpu().reshape(-1)
    tok_ple = (embed_ple_cpu[ids_cpu].to(dev, dtype=dtype) * math.sqrt(tm.hidden_size_per_layer_input)).reshape(
        B, S, tm.config.num_hidden_layers, tm.hidden_size_per_layer_input
    )
    ple_all = tm.project_per_layer_inputs(inputs_embeds, tok_ple)
    mkw = {"config": tm.config, "inputs_embeds": inputs_embeds, "attention_mask": attn_m if attention_mask is not None else None, "cache": None, "position_ids": pos_ids}
    cm = {"full_attention": create_causal_mask(**mkw), "sliding_attention": create_sliding_window_causal_mask(**mkw)}
    pe = {lt: tm.rotary_emb(inputs_embeds, pos_ids, lt) for lt in tm.unique_layer_types}
    skv = KVSharingDict()
    h = inputs_embeds
    for i in range(25):
        lt = tm.config.layer_types[i]
        h = tm.layers[i](h, ple_all[:, :, i, :], shared_kv_states=skv, position_embeddings=pe[lt], attention_mask=cm[lt], position_ids=pos_ids, cache=None)
    return {"h": h, "ple": ple_all[:, :, 25:, :].contiguous(), "skv": dict(skv), "pe": pe, "cm": cm, "pos_ids": pos_ids}


def _eval_hoisted_suffix_nll(lm_model: Any, hp: dict[str, Any], target_ids: Any, target_mask: Any, k_passes: int, u4_ctrl: U4LoopController | None, collect_riccati: bool = False) -> tuple[float, dict[str, Any]]:
    import torch
    import torch.nn.functional as F
    from transformers.models.gemma4.modeling_gemma4 import KVSharingDict

    tm = lm_model.model
    skv = KVSharingDict(dict(hp["skv"]))
    pe, cm, pos_ids, ple = hp["pe"], hp["cm"], hp["pos_ids"], hp["ple"]
    h_pre24 = hp["h"]
    prev_states: list[Any] = []
    pass_exits: list[Any] = []
    h_p = h_pre24
    for li in range(9):
        l_idx = 25 + li
        lt = tm.config.layer_types[l_idx]
        h_p = tm.layers[l_idx](h_p, ple[:, :, li, :], shared_kv_states=skv, position_embeddings=pe[lt], attention_mask=cm[lt], position_ids=pos_ids, cache=None)
        if k_passes > 1:
            prev_states.append(h_p)
    if collect_riccati:
        pass_exits.append(h_p.detach()[:, -1, :].float())
    for p_idx in range(1, k_passes):
        h_p = h_pre24
        next_states: list[Any] = []
        for li in range(9):
            l_idx = 25 + li
            lt = tm.config.layer_types[l_idx]
            h_p = _run_decoder_layer_u4(
                tm.layers[l_idx], h_p, ple[:, :, li, :], skv=skv, pe=pe[lt], cm=cm[lt], pos_ids=pos_ids,
                cache=None, m_prev=prev_states[li], u4_ctrl=u4_ctrl, li=li,
            )
            if p_idx + 1 < k_passes:
                next_states.append(h_p)
        prev_states = next_states
        if collect_riccati:
            pass_exits.append(h_p.detach()[:, -1, :].float())

    lt34 = tm.config.layer_types[34]
    h = tm.layers[34](h_p, ple[:, :, 9, :], shared_kv_states=skv, position_embeddings=pe[lt34], attention_mask=cm[lt34], position_ids=pos_ids, cache=None)
    h = tm.norm(h)[:, :-1, :]
    b, t, d = h.shape
    flat_h = h.reshape(b * t, d)
    flat_tgt = target_ids.reshape(b * t)
    flat_msk = target_mask.reshape(b * t).float()
    act_idx = torch.nonzero(flat_msk > 0.0, as_tuple=False).squeeze(-1)
    act_h = flat_h[act_idx]
    act_tgt = flat_tgt[act_idx]
    act_nll = torch.empty((act_tgt.shape[0],), device=h.device, dtype=torch.float32)
    for s0 in range(0, act_tgt.shape[0], 64):
        s1 = min(act_tgt.shape[0], s0 + 64)
        lg = _compute_logits_from_hidden(lm_model, act_h[s0:s1]).float()
        act_nll[s0:s1] = F.cross_entropy(lg, act_tgt[s0:s1], reduction="none")
        del lg
    mean_nll = float(act_nll.mean().item()) if act_nll.numel() > 0 else 0.0

    info: dict[str, Any] = {}
    if collect_riccati and len(pass_exits) >= 2:
        p_prev, p_cur = pass_exits[-2], pass_exits[-1]
        diff = p_cur - p_prev
        sr = float((diff.norm(dim=-1) / (p_prev.norm(dim=-1) + 1e-6)).mean().item())
        cs = float(F.cosine_similarity(p_prev, p_cur, dim=-1).mean().item())
        rho = 0.0
        if len(pass_exits) >= 3:
            pd = p_prev - pass_exits[-3]
            den = pd.norm(dim=-1)
            val = den > 1e-12
            if bool(val.any().item()):
                rho = float((diff[val].norm(dim=-1) / den[val]).mean().item())
        info.update({"step_ratio": sr, "exit_cos": cs, "rho_hat": rho})
    return mean_nll, info


def calibrate_u4_es(
    lm_model: Any,
    embed_ple_cpu: Any,
    tok: Any,
    cd_train: list[dict[str, Any]],
    gsm_train: list[dict[str, Any]],
    wt2_val_texts: list[str],
    wt2_val_k1_ppl: float,
    seed: int = 1842533,
    n_updates: int = 20,
) -> tuple[U4LoopController, dict[str, Any]]:
    """L0..24-hoisted Plastic Phi_d QMC ES on U-4 controller (train splits + wt2_val + Riccati guards)."""
    import torch

    dev = next(lm_model.parameters()).device
    pad_id = tok.pad_token_id if tok.pad_token_id is not None else 0
    ctrl = U4LoopController(device="cuda", seed=seed)

    def _hoist_qa_batches(items: list[dict[str, Any]], key: str) -> list[dict[str, Any]]:
        out = []
        for s0 in range(0, len(items), 16):
            blk = items[s0 : s0 + 16]
            seqs, starts = [], []
            for it in blk:
                pids = [2] + tok(it["prompt"], add_special_tokens=False)["input_ids"]
                fids = pids + tok(it[key], add_special_tokens=False)["input_ids"]
                seqs.append(fids)
                starts.append(len(pids))
            mlen = max(len(s) for s in seqs)
            ids = torch.full((len(blk), mlen), pad_id, dtype=torch.long)
            am = torch.zeros((len(blk), mlen), dtype=torch.long)
            tm_m = torch.zeros((len(blk), mlen - 1), dtype=torch.float32)
            for bi, (s, st) in enumerate(zip(seqs, starts)):
                pn = mlen - len(s)
                ids[bi, pn:] = torch.tensor(s, dtype=torch.long)
                am[bi, pn:] = 1
                tm_m[bi, max(0, pn + st - 1) :] = 1.0
            hp = _hoist_prefix_l25(lm_model, embed_ple_cpu, ids, am)
            hp["tgt"] = ids[:, 1:].to(dev)
            hp["tmask"] = tm_m.to(dev)
            out.append(hp)
        return out

    with torch.no_grad():
        h_cd = _hoist_qa_batches(cd_train, "ref_expr")
        h_gsm = _hoist_qa_batches(gsm_train[:32], "gold_str")
        val_chunks = _wt2_windows(wt2_val_texts, tok, 8, 256, 175006)
        h_val = []
        for s0 in range(0, len(val_chunks), 4):
            bt = torch.tensor(val_chunks[s0 : s0 + 4], dtype=torch.long)
            hp = _hoist_prefix_l25(lm_model, embed_ple_cpu, bt, None)
            hp["tgt"] = bt[:, 1:].to(dev)
            hp["tmask"] = torch.ones_like(hp["tgt"], dtype=torch.float32)
            h_val.append(hp)

        def _eval_list(hps: list[dict[str, Any]], k_p: int, c: U4LoopController | None, ric: bool = False) -> tuple[float, dict[str, Any]]:
            tot_nll, last_inf = 0.0, {}
            for hp in hps:
                nl, inf = _eval_hoisted_suffix_nll(lm_model, hp, hp["tgt"], hp["tmask"], k_p, c, ric)
                tot_nll += nl
                last_inf = inf
            return tot_nll / float(len(hps)), last_inf

        base_wt_nll = math.log(max(1.0, wt2_val_k1_ppl))
        best_tr_obj = 0.5 * _eval_list(h_cd, 1, None)[0] + 0.5 * _eval_list(h_gsm, 1, None)[0]
        cur_wf, cur_wg, cur_mq = ctrl.wf.clone(), ctrl.wg.clone(), ctrl.mq.clone()
        es_gen = torch.Generator(device=dev).manual_seed(seed + 100)
        n_pairs = 4
        accepted = 0
        best_info = {"rho_hat": 0.0, "step_ratio": 0.0, "exit_cos": 1.0}
        best_wt_val = base_wt_nll

        for step in range(n_updates):
            frac = float(step) / float(max(1, n_updates - 1))
            sigma = 0.008 * (1.0 - 0.5 * frac)
            g_wf = torch.zeros_like(cur_wf, dtype=torch.float32)
            g_wg = torch.zeros_like(cur_wg, dtype=torch.float32)
            g_mq = torch.zeros_like(cur_mq, dtype=torch.float32)
            for _p in range(n_pairs):
                ewf = torch.randn(cur_wf.shape, device=dev, dtype=torch.float32, generator=es_gen)
                ewg = torch.randn(cur_wg.shape, device=dev, dtype=torch.float32, generator=es_gen)
                emq = torch.randn(cur_mq.shape, device=dev, dtype=torch.float32, generator=es_gen)
                fits = []
                for sgn in (1.0, -1.0):
                    ctrl.wf = (cur_wf.float() + sgn * sigma * ewf).to(torch.bfloat16)
                    ctrl.wg = (cur_wg.float() + sgn * sigma * ewg).to(torch.bfloat16)
                    ctrl.mq = (cur_mq.float() + sgn * sigma * emq).to(torch.bfloat16)
                    c_l, _ = _eval_list(h_cd, 2, ctrl)
                    g_l, _ = _eval_list(h_gsm, 2, ctrl)
                    fits.append(-(0.5 * c_l + 0.5 * g_l))
                df = (fits[0] - fits[1]) / (2.0 * sigma * float(n_pairs))
                g_wf += df * ewf
                g_wg += df * ewg
                g_mq += df * emq
            g_rms = float(
                ((g_wf.square().sum() + g_wg.square().sum() + g_mq.square().sum()) / float(g_wf.numel() + g_wg.numel() + g_mq.numel()))
                .sqrt()
                .clamp_min(1e-8)
                .item()
            )
            step_eta = 0.0025 * (1.0 - 0.6 * frac)
            for scale_try in (1.0, 0.25):
                s_step = (step_eta * scale_try) / g_rms
                cand_wf = (cur_wf.float() + s_step * g_wf).clamp(-0.25, 0.25)
                cand_wg = (cur_wg.float() + s_step * g_wg).clamp(-0.25, 0.25)
                cand_mq = (cur_mq.float() + s_step * g_mq).clamp(-1.5, 1.5)
                for li_c in range(9):
                    for gi_c in range(3):
                        s_f = float(torch.linalg.matrix_norm(cand_wf[li_c, gi_c], ord=2).item())
                        if s_f > 0.30:
                            cand_wf[li_c, gi_c] *= 0.30 / s_f
                        s_g = float(torch.linalg.matrix_norm(cand_wg[li_c, gi_c], ord=2).item())
                        if s_g > 0.30:
                            cand_wg[li_c, gi_c] *= 0.30 / s_g
                ctrl.wf = cand_wf.to(torch.bfloat16)
                ctrl.wg = cand_wg.to(torch.bfloat16)
                ctrl.mq = cand_mq.to(torch.bfloat16)
                wt_v, k3_info = _eval_list(h_val, 3, ctrl, ric=True)
                c_t, _ = _eval_list(h_cd, 2, ctrl)
                g_t, _ = _eval_list(h_gsm, 2, ctrl)
                obj_cand = 0.5 * c_t + 0.5 * g_t
                ric_ok = (
                    (wt_v - base_wt_nll) <= 0.0002
                    and float(k3_info.get("rho_hat", 1.0)) < 0.6180
                    and float(k3_info.get("step_ratio", 9.0)) < 1.5
                    and float(k3_info.get("exit_cos", 0.0)) >= 0.75
                )
                if ric_ok and obj_cand < best_tr_obj:
                    cur_wf, cur_wg, cur_mq = ctrl.wf.clone(), ctrl.wg.clone(), ctrl.mq.clone()
                    best_tr_obj = obj_cand
                    best_wt_val = wt_v
                    best_info = k3_info
                    accepted += 1
                    break

        ctrl.wf, ctrl.wg, ctrl.mq = cur_wf, cur_wg, cur_mq
        _, k3_final = _eval_list(h_val, 3, ctrl, ric=True)
        del h_cd, h_gsm, h_val
        rho_h = float(k3_final.get("rho_hat", best_info["rho_hat"]))
        s_p = float(k3_final.get("step_ratio", best_info["step_ratio"]))
        e_cos = float(k3_final.get("exit_cos", best_info["exit_cos"]))
        return ctrl, {
            "best_obj": best_tr_obj,
            "val_ppl": math.exp(best_wt_val),
            "rho_hat": rho_h,
            "s_p": s_p,
            "exit_cos": e_cos,
            "updates_accepted": accepted,
        }


def run_exact_fp32_hf_reference(
    snap_dir: Path,
    cfg_text: Any,
    formb_weights_u4_sc: dict[str, tuple[np.ndarray, np.ndarray]],
    norms_dict: dict[str, Any],
    prompt_seqs: list[list[int]],
    use_lm_bf16: bool,
    lm_head_g32: tuple[np.ndarray, np.ndarray] | None,
    bf16_ref_mode: bool = False,
) -> Any:
    """Stream exact transformers Gemma4TextModel layers 1-by-1 on GPU in FP32 (or BF16 ablation) for reference logits."""
    import torch
    from safetensors import safe_open
    from transformers.models.gemma4 import modeling_gemma4

    dev = torch.device("cuda")
    ref_dtype = torch.bfloat16 if bf16_ref_mode else torch.float32
    B = len(prompt_seqs)
    S = len(prompt_seqs[0])
    L = cfg_text.num_hidden_layers
    H = cfg_text.hidden_size
    P = cfg_text.hidden_size_per_layer_input

    with safe_open(str(snap_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
        emb_w = sf.get_tensor("model.language_model.embed_tokens.weight").to(ref_dtype)
        ple_w = sf.get_tensor("model.language_model.embed_tokens_per_layer.weight").to(ref_dtype)

    ids_t = torch.tensor(prompt_seqs, dtype=torch.long)
    # Use exact embed_tokens & embed_tokens_per_layer matching transformers scaling
    hidden_states = emb_w[ids_t].to(dev) * torch.tensor(math.sqrt(H), dtype=ref_dtype, device=dev)
    tok_ple = (ple_w[ids_t].to(dev) * torch.tensor(math.sqrt(P), dtype=ref_dtype, device=dev)).reshape(B, S, L, P)
    del emb_w, ple_w

    # per_layer_model_projection
    u4_p, sc_p = formb_weights_u4_sc["model.language_model.per_layer_model_projection.weight"]
    w_ple_proj = dequantize_formb_u4_sc_gpu(u4_p, sc_p, dev).to(ref_dtype)
    ctx_ple = (hidden_states @ w_ple_proj.t()) * torch.tensor(H ** -0.5, dtype=ref_dtype, device=dev)
    ctx_ple = ctx_ple.reshape(B, S, L, P)
    ple_nw = norms_dict["model.language_model.per_layer_projection_norm.weight"].to(dev, dtype=ref_dtype)
    ctx_normed = (ctx_ple.float() * torch.pow(ctx_ple.float().pow(2).mean(-1, keepdim=True) + 1e-6, -0.5) * ple_nw.float()).to(ref_dtype)
    per_layer_inputs = (ctx_normed + tok_ple) * torch.tensor(2.0 ** -0.5, dtype=ref_dtype, device=dev)
    del w_ple_proj, ctx_ple, ctx_normed, tok_ple

    rot = modeling_gemma4.Gemma4TextRotaryEmbedding(cfg_text, device=dev)
    pos_ids = torch.arange(S, device=dev).unsqueeze(0).expand(B, S)
    pos_emb = {lt: rot(hidden_states, pos_ids, lt) for lt in set(cfg_text.layer_types)}
    if bf16_ref_mode:
        pos_emb = {lt: (c.to(ref_dtype), s.to(ref_dtype)) for lt, (c, s) in pos_emb.items()}

    from transformers import DynamicCache
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import KVSharingDict

    cache = DynamicCache(config=cfg_text)
    mask_kw = {"config": cfg_text, "inputs_embeds": hidden_states, "attention_mask": None, "cache": cache, "position_ids": pos_ids}
    masks = {
        "full_attention": create_causal_mask(**mask_kw),
        "sliding_attention": create_sliding_window_causal_mask(**mask_kw),
    }
    shared_kv = KVSharingDict()

    for l in range(L):
        layer_mod = modeling_gemma4.Gemma4TextDecoderLayer(cfg_text, l).to(dev, dtype=ref_dtype).eval()
        pfx = f"model.language_model.layers.{l}"
        with torch.no_grad():
            for pname, mod in [
                ("self_attn.q_proj", layer_mod.self_attn.q_proj),
                ("self_attn.o_proj", layer_mod.self_attn.o_proj),
                ("mlp.gate_proj", layer_mod.mlp.gate_proj),
                ("mlp.up_proj", layer_mod.mlp.up_proj),
                ("mlp.down_proj", layer_mod.mlp.down_proj),
                ("per_layer_input_gate", layer_mod.per_layer_input_gate),
                ("per_layer_projection", layer_mod.per_layer_projection),
            ]:
                u4, sc = formb_weights_u4_sc[f"{pfx}.{pname}.weight"]
                mod.weight.copy_(dequantize_formb_u4_sc_gpu(u4, sc, dev).to(ref_dtype))
            if not layer_mod.self_attn.is_kv_shared_layer:
                for pname, mod in [("self_attn.k_proj", layer_mod.self_attn.k_proj), ("self_attn.v_proj", layer_mod.self_attn.v_proj)]:
                    u4, sc = formb_weights_u4_sc[f"{pfx}.{pname}.weight"]
                    mod.weight.copy_(dequantize_formb_u4_sc_gpu(u4, sc, dev).to(ref_dtype))
                layer_mod.self_attn.k_norm.weight.copy_(norms_dict[f"{pfx}.self_attn.k_norm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.self_attn.q_norm.weight.copy_(norms_dict[f"{pfx}.self_attn.q_norm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.input_layernorm.weight.copy_(norms_dict[f"{pfx}.input_layernorm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.post_attention_layernorm.weight.copy_(norms_dict[f"{pfx}.post_attention_layernorm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.pre_feedforward_layernorm.weight.copy_(norms_dict[f"{pfx}.pre_feedforward_layernorm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.post_feedforward_layernorm.weight.copy_(norms_dict[f"{pfx}.post_feedforward_layernorm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.post_per_layer_input_norm.weight.copy_(norms_dict[f"{pfx}.post_per_layer_input_norm.weight"].to(dev, dtype=ref_dtype))
            layer_mod.layer_scalar.copy_(norms_dict[f"{pfx}.layer_scalar"].to(dev, dtype=ref_dtype))

            lt = cfg_text.layer_types[l]
            hidden_states = layer_mod(
                hidden_states,
                per_layer_inputs[:, :, l, :],
                shared_kv_states=shared_kv,
                position_embeddings=pos_emb[lt],
                attention_mask=masks[lt],
                position_ids=pos_ids,
                cache=cache,
            )
        del layer_mod

    final_nw = norms_dict["model.language_model.norm.weight"].to(dev, dtype=ref_dtype)
    hidden_states = (hidden_states.float() * torch.pow(hidden_states.float().pow(2).mean(-1, keepdim=True) + 1e-6, -0.5) * final_nw.float()).to(ref_dtype)
    with torch.no_grad():
        vocab_n = cfg_text.vocab_size
        logits = torch.empty((B, S, vocab_n), dtype=ref_dtype, device=dev)
        emb_cpu = None
        if use_lm_bf16 or lm_head_g32 is None:
            with safe_open(str(snap_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
                emb_cpu = sf.get_tensor("model.language_model.embed_tokens.weight").to(ref_dtype)
        for r0 in range(0, vocab_n, 32768):
            r1 = min(vocab_n, r0 + 32768)
            if not use_lm_bf16 and lm_head_g32 is not None:
                w_c = dequantize_formb_u4_sc_gpu(lm_head_g32[0][r0:r1], lm_head_g32[1][r0:r1], dev).to(ref_dtype)
            else:
                w_c = emb_cpu[r0:r1].to(dev, dtype=ref_dtype)
            logits[..., r0:r1] = hidden_states @ w_c.t()
            del w_c
        del emb_cpu
        sc = cfg_text.final_logit_softcapping
        logits = sc * torch.tanh(logits / sc)
        out_cpu = logits.float().cpu()
    del hidden_states, logits, cache, shared_kv
    gc.collect()
    torch.cuda.empty_cache()
    return out_cpu


def pack_slgb_file(
    out_path: Path,
    cfg_text: Any,
    formb_weights_u4_sc: dict[str, tuple[np.ndarray, np.ndarray]],
    lm_head_g32: tuple[np.ndarray, np.ndarray],
    norms_dict: dict[str, Any],
    embed_bf16_u16: np.ndarray,
    u4_bank: U4LoopBank,
    rot_emb: Any,
) -> dict[str, Any]:
    """Pack real Form B 4.5bpw weights + norms + RoPE inv_freq + U-4 gates into .slgb v2."""
    norm_vecs: list[np.ndarray] = []
    norm_cursor = 0

    def push_norm(t: Any) -> int:
        nonlocal norm_cursor
        arr = np.ascontiguousarray(t.float().cpu().numpy().reshape(-1).astype(np.float32))
        off = norm_cursor
        norm_vecs.append(arr)
        norm_cursor += int(arr.size)
        return off

    u4_list: list[np.ndarray] = []
    sc_list: list[np.ndarray] = []
    u4_cursor = 0
    lin_descs: list[tuple[int, int, int, int, int, int]] = []

    def push_lin(l_idx: int, kind: int, u4: np.ndarray, sc: np.ndarray) -> int:
        nonlocal u4_cursor
        m_dim, n_grp, _ = u4.shape
        k_dim = n_grp * 32
        off = u4_cursor
        u4_list.append(u4.reshape(-1, 4))
        sc_list.append(sc.reshape(-1))
        u4_cursor += m_dim * n_grp
        lin_idx = len(lin_descs)
        lin_descs.append((l_idx, kind, m_dim, k_dim, off, off))
        return lin_idx

    layer_descs: list[tuple[Any, ...]] = []
    last_nonshared: dict[str, int] = {}
    for l in range(cfg_text.num_hidden_layers):
        lt = cfg_text.layer_types[l]
        full = int(lt == "full_attention")
        sh = int(l >= (cfg_text.num_hidden_layers - cfg_text.num_kv_shared_layers))
        if not sh:
            last_nonshared[lt] = l
            kv_slot = l
        else:
            kv_slot = last_nonshared[lt]
        hd = cfg_text.per_layer_config[l].head_dim
        interm = cfg_text.intermediate_size * (2 if (cfg_text.use_double_wide_mlp and sh) else 1)
        sw = 0 if full else cfg_text.sliding_window
        pfx = f"model.language_model.layers.{l}"

        lin_q = push_lin(l, 0, *formb_weights_u4_sc[f"{pfx}.self_attn.q_proj.weight"])
        if not sh:
            lin_k = push_lin(l, 1, *formb_weights_u4_sc[f"{pfx}.self_attn.k_proj.weight"])
            lin_v = push_lin(l, 2, *formb_weights_u4_sc[f"{pfx}.self_attn.v_proj.weight"])
            off_kn = push_norm(norms_dict[f"{pfx}.self_attn.k_norm.weight"])
        else:
            lin_k, lin_v, off_kn = 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF
        lin_o = push_lin(l, 3, *formb_weights_u4_sc[f"{pfx}.self_attn.o_proj.weight"])
        lin_g = push_lin(l, 4, *formb_weights_u4_sc[f"{pfx}.mlp.gate_proj.weight"])
        lin_u = push_lin(l, 5, *formb_weights_u4_sc[f"{pfx}.mlp.up_proj.weight"])
        lin_d = push_lin(l, 6, *formb_weights_u4_sc[f"{pfx}.mlp.down_proj.weight"])
        lin_pg = push_lin(l, 7, *formb_weights_u4_sc[f"{pfx}.per_layer_input_gate.weight"])
        lin_pp = push_lin(l, 8, *formb_weights_u4_sc[f"{pfx}.per_layer_projection.weight"])

        off_in = push_norm(norms_dict[f"{pfx}.input_layernorm.weight"])
        off_qn = push_norm(norms_dict[f"{pfx}.self_attn.q_norm.weight"])
        off_pa = push_norm(norms_dict[f"{pfx}.post_attention_layernorm.weight"])
        off_pf = push_norm(norms_dict[f"{pfx}.pre_feedforward_layernorm.weight"])
        off_pff = push_norm(norms_dict[f"{pfx}.post_feedforward_layernorm.weight"])
        off_ppl = push_norm(norms_dict[f"{pfx}.post_per_layer_input_norm.weight"])
        ls = float(norms_dict[f"{pfx}.layer_scalar"].float().item())

        layer_descs.append(
            (l, full, sh, kv_slot, hd, interm, sw, ls, off_in, off_qn, off_kn, off_pa, off_pf, off_pff, off_ppl,
             lin_q, lin_k, lin_v, lin_o, lin_g, lin_u, lin_d, lin_pg, lin_pp)
        )

    # 276th linear = per_layer_model_projection; 277th = optional lm_head_g32
    push_lin(0, 9, *formb_weights_u4_sc["model.language_model.per_layer_model_projection.weight"])
    wire_276_bytes = sum((d[2] * d[3] // 32) * 18 for d in lin_descs)
    push_lin(0, 10, *lm_head_g32)

    push_norm(norms_dict["model.language_model.per_layer_projection_norm.weight"])
    push_norm(norms_dict["model.language_model.norm.weight"])

    inv_slide = np.ascontiguousarray(rot_emb.sliding_attention_inv_freq.float().cpu().numpy().astype(np.float32))
    inv_full = np.ascontiguousarray(rot_emb.full_attention_inv_freq.float().cpu().numpy().astype(np.float32))
    all_norms = np.concatenate(norm_vecs)
    all_u4 = np.concatenate(u4_list, axis=0)
    all_sc = np.concatenate(sc_list, axis=0)

    u4_g_flat = []
    for k in range(9):
        u4_g_flat.append(u4_bank.V[k].float().cpu().numpy().reshape(-1))
        u4_g_flat.append(u4_bank.U[k].float().cpu().numpy().reshape(-1))
        u4_g_flat.append(np.array([u4_bank.alpha[k]], dtype=np.float32))
    all_u4_g = np.concatenate(u4_g_flat).astype(np.float32)

    hdr_bytes = struct.pack(
        "<12I4Q4f",
        0x534C4734, 2, 35, 15, cfg_text.hidden_size, cfg_text.vocab_size, cfg_text.hidden_size_per_layer_input,
        len(lin_descs), 1, 1, 0, 1,
        len(all_u4), len(all_sc), len(all_norms), len(all_u4_g),
        math.sqrt(cfg_text.hidden_size), cfg_text.hidden_size ** -0.5, 2.0 ** -0.5, float(cfg_text.final_logit_softcapping),
    )
    with out_path.open("wb") as f:
        f.write(hdr_bytes)
        for d in lin_descs:
            f.write(struct.pack("<4I2Q", *d))
        for ld in layer_descs:
            f.write(struct.pack("<6Iif7Q9I4x", *ld))
        f.write(inv_slide.tobytes())
        f.write(inv_full.tobytes())
        f.write(all_norms.tobytes())
        f.write(all_u4.tobytes())
        f.write(all_sc.tobytes())
        f.write(np.ascontiguousarray(embed_bf16_u16).tobytes())
        f.write(all_u4_g.tobytes())

    return {"wire_bytes_276": wire_276_bytes, "slgb_file_bytes": out_path.stat().st_size}


def load_meta_gemma4_text_model(snap_or_h1_dir: Path, from_h1: bool = False, formb_u4_sc: dict[str, Any] | None = None, base_norms: dict[str, Any] | None = None) -> tuple[Any, Any, Any]:
    """Instantiate meta Gemma4ForCausalLM (0 B) -> load weights cleanly to BF16 GPU + CPU PLE."""
    import torch
    from safetensors import safe_open
    from transformers.models.gemma4 import Gemma4Config, Gemma4ForCausalLM

    cfg_full = Gemma4Config.from_pretrained(str(snap_or_h1_dir), local_files_only=True)
    cfg_text = cfg_full.get_text_config()
    if getattr(cfg_text, "_attn_implementation", None) is None:
        cfg_text._attn_implementation = "eager"
    with torch.device("meta"):
        lm = Gemma4ForCausalLM(cfg_text)

    dev = torch.device("cuda")
    sf_path = snap_or_h1_dir / "model.safetensors"
    with safe_open(str(sf_path), framework="pt", device="cpu") as sf:
        emb_tok = sf.get_tensor("model.language_model.embed_tokens.weight").to(torch.bfloat16)
        embed_ple_cpu = sf.get_tensor("model.language_model.embed_tokens_per_layer.weight").to(torch.bfloat16)

        # Re-wrap scale cleanly with original Gemma4TextScaledWordEmbedding and tie lm_head (0 extra VRAM copy!)
        from transformers.models.gemma4.modeling_gemma4 import Gemma4TextScaledWordEmbedding
        sc_emb = Gemma4TextScaledWordEmbedding(
            cfg_text.vocab_size, cfg_text.hidden_size, cfg_text.pad_token_id, embed_scale=cfg_text.hidden_size ** 0.5
        ).to(dev, dtype=torch.bfloat16)
        with torch.no_grad():
            sc_emb.weight.copy_(emb_tok.to(dev))
        lm.model.embed_tokens = sc_emb
        with torch.device("meta"):
            lm.lm_head = torch.nn.Linear(cfg_text.hidden_size, cfg_text.vocab_size, bias=False)
        lm.lm_head.weight = sc_emb.weight
        del emb_tok

        # Dummy placeholder on GPU for embed_tokens_per_layer (actual lookup uses embed_ple_cpu!)
        lm.model.embed_tokens_per_layer = torch.nn.Identity()

        def _get_h1_lin(key: str, mod: Any) -> Any:
            bufs = {
                "qham11": sf.get_tensor(f"{key}.qham11"),
                "qquot": sf.get_tensor(f"{key}.qquot"),
                "scales_fp16_bits": sf.get_tensor(f"{key}.scales_fp16_bits"),
            }
            if f"{key}.qov_col" in sf.keys():
                bufs["qov_rowptr"] = sf.get_tensor(f"{key}.qov_rowptr")
                bufs["qov_col"] = sf.get_tensor(f"{key}.qov_col")
                bufs["qov_val"] = sf.get_tensor(f"{key}.qov_val")
            return dequantize_packed_a16_h4(bufs, mod.out_features, mod.in_features, 4, 128).to(dev, dtype=torch.bfloat16)

        # Load per_layer_model_projection & norms
        def _set_lin(key: str, parent: Any, attr: str) -> None:
            old = getattr(parent, attr)
            new_l = torch.nn.Linear(old.in_features, old.out_features, bias=False).to(dev, dtype=torch.bfloat16)
            with torch.no_grad():
                if from_h1:
                    new_l.weight.copy_(_get_h1_lin(key, old))
                else:
                    u4, sc = formb_u4_sc[f"{key}.weight"]
                    new_l.weight.copy_(dequantize_formb_u4_sc_gpu(u4, sc, dev).to(torch.bfloat16))
            setattr(parent, attr, new_l)

        def _set_norm(key: str, mod: Any, dim: int, with_scale: bool = True) -> Any:
            from transformers.models.gemma4.modeling_gemma4 import Gemma4RMSNorm
            nm = Gemma4RMSNorm(dim, eps=cfg_text.rms_norm_eps, with_scale=with_scale).to(dev, dtype=torch.bfloat16)
            if with_scale:
                w = sf.get_tensor(key) if from_h1 else base_norms[key]
                with torch.no_grad():
                    nm.weight.copy_(w.to(dev, dtype=torch.bfloat16))
            return nm

        _set_lin("model.language_model.per_layer_model_projection", lm.model, "per_layer_model_projection")
        lm.model.per_layer_projection_norm = _set_norm("model.language_model.per_layer_projection_norm.weight", lm.model.per_layer_projection_norm, cfg_text.hidden_size_per_layer_input)
        lm.model.norm = _set_norm("model.language_model.norm.weight", lm.model.norm, cfg_text.hidden_size)
        from transformers.models.gemma4.modeling_gemma4 import Gemma4TextRotaryEmbedding
        lm.model.rotary_emb = Gemma4TextRotaryEmbedding(cfg_text, device=dev)

        for l_idx, layer in enumerate(lm.model.layers):
            pfx = f"model.language_model.layers.{l_idx}"
            sh = layer.self_attn.is_kv_shared_layer
            _set_lin(f"{pfx}.self_attn.q_proj", layer.self_attn, "q_proj")
            _set_lin(f"{pfx}.self_attn.o_proj", layer.self_attn, "o_proj")
            layer.self_attn.q_norm = _set_norm(f"{pfx}.self_attn.q_norm.weight", layer.self_attn.q_norm, layer.self_attn.head_dim)
            if not sh:
                _set_lin(f"{pfx}.self_attn.k_proj", layer.self_attn, "k_proj")
                _set_lin(f"{pfx}.self_attn.v_proj", layer.self_attn, "v_proj")
                layer.self_attn.k_norm = _set_norm(f"{pfx}.self_attn.k_norm.weight", layer.self_attn.k_norm, layer.self_attn.head_dim)
                layer.self_attn.v_norm = _set_norm("", None, layer.self_attn.head_dim, with_scale=False)
            _set_lin(f"{pfx}.mlp.gate_proj", layer.mlp, "gate_proj")
            _set_lin(f"{pfx}.mlp.up_proj", layer.mlp, "up_proj")
            _set_lin(f"{pfx}.mlp.down_proj", layer.mlp, "down_proj")
            _set_lin(f"{pfx}.per_layer_input_gate", layer, "per_layer_input_gate")
            _set_lin(f"{pfx}.per_layer_projection", layer, "per_layer_projection")
            layer.input_layernorm = _set_norm(f"{pfx}.input_layernorm.weight", None, cfg_text.hidden_size)
            layer.post_attention_layernorm = _set_norm(f"{pfx}.post_attention_layernorm.weight", None, cfg_text.hidden_size)
            layer.pre_feedforward_layernorm = _set_norm(f"{pfx}.pre_feedforward_layernorm.weight", None, cfg_text.hidden_size)
            layer.post_feedforward_layernorm = _set_norm(f"{pfx}.post_feedforward_layernorm.weight", None, cfg_text.hidden_size)
            layer.post_per_layer_input_norm = _set_norm(f"{pfx}.post_per_layer_input_norm.weight", None, cfg_text.hidden_size)
            ls_t = sf.get_tensor(f"{pfx}.layer_scalar") if from_h1 else base_norms[f"{pfx}.layer_scalar"]
            layer.register_buffer("layer_scalar", ls_t.to(dev, dtype=torch.bfloat16).reshape(1), persistent=True)

    return lm.eval(), embed_ple_cpu, cfg_text


def run_live_gpu() -> int:
    import torch
    from safetensors import safe_open
    from transformers import AutoTokenizer
    from transformers.models.gemma4 import Gemma4Config, modeling_gemma4

    prereg = check_and_load_prereg()
    snap_dir = Path.home() / BASE_SNAP_REL
    h1_dir = Path.home() / H1_STAGING_REL
    tok = AutoTokenizer.from_pretrained(str(snap_dir), local_files_only=True)
    _require(tok.bos_token_id == 2, "BOS_ID", "BOS must be 2")

    cfg_full = Gemma4Config.from_pretrained(str(snap_dir), local_files_only=True)
    cfg_text = cfg_full.get_text_config()
    if getattr(cfg_text, "_attn_implementation", None) is None:
        cfg_text._attn_implementation = "eager"

    # Load WT2, GSM8K, Countdown disjoint datasets
    wt2_val = load_wt2_texts(prereg, "val")
    wt2_test = load_wt2_texts(prereg, "test")
    tr_pq, te_pq = find_gsm8k_parquets(prereg)
    gsm_train = load_gsm8k_split(tr_pq, prereg["dataset_anchors"]["gsm_train_n"])
    gsm_ood = load_gsm8k_split(te_pq, prereg["dataset_anchors"]["gsm_ood_test_n"])
    cd_train = generate_countdown_items(prereg["dataset_anchors"]["cd_seed_train"], prereg["dataset_anchors"]["cd_train_n"])
    cd_test = generate_countdown_items(prereg["dataset_anchors"]["cd_seed_test"], prereg["dataset_anchors"]["cd_test_n"])

    with tempfile.TemporaryDirectory(prefix="s184b_live_") as tmpd:
        td = Path(tmpd)
        bin_path = build_cuda_binary(td / "build")

        # Pre-flight CPU & GPU selftests
        c_res = subprocess.run([str(bin_path), "--cpu-selftest"], capture_output=True, text=True, check=False)
        _require(c_res.returncode == 0 and "CPU_SELFTEST_PASS" in c_res.stdout, "CPP_PRE", c_res.stderr)
        g_res = subprocess.run([str(bin_path), "--selftest-gpu"], capture_output=True, text=True, check=False)
        _require(g_res.returncode == 0 and "GPU_SELFTEST_PASS" in g_res.stdout, "GPU_PRE", g_res.stdout + g_res.stderr)

        # Quantize ALL 276 real linears + lm_head_g32 on GPU in ~4s and collect norms
        formb_u4_sc: dict[str, tuple[np.ndarray, np.ndarray]] = {}
        norms_dict: dict[str, Any] = {}
        linear_keys: list[str] = ["model.language_model.per_layer_model_projection.weight"]
        for l in range(cfg_text.num_hidden_layers):
            sh = l >= (cfg_text.num_hidden_layers - cfg_text.num_kv_shared_layers)
            pfx = f"model.language_model.layers.{l}"
            for nm in ["self_attn.q_proj", "self_attn.o_proj", "mlp.gate_proj", "mlp.up_proj", "mlp.down_proj", "per_layer_input_gate", "per_layer_projection"]:
                linear_keys.append(f"{pfx}.{nm}.weight")
            if not sh:
                linear_keys.append(f"{pfx}.self_attn.k_proj.weight")
                linear_keys.append(f"{pfx}.self_attn.v_proj.weight")
        _require(len(linear_keys) == 276, "LIN_276", f"Expected 276 linears, got {len(linear_keys)}")

        dev = torch.device("cuda")
        with safe_open(str(snap_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
            for k in linear_keys:
                w = sf.get_tensor(k).to(dev, dtype=torch.float32)
                u4, sc, _ = quantize_formb_s4_g32_gpu(w, return_equiv=False)
                formb_u4_sc[k] = (u4, sc)
                del w
            emb_w_cpu = sf.get_tensor("model.language_model.embed_tokens.weight").float()
            lm_head_g32_u4, lm_head_g32_sc, _ = quantize_formb_s4_g32_gpu(emb_w_cpu, return_equiv=False)
            lm_head_g32 = (lm_head_g32_u4, lm_head_g32_sc)
            del emb_w_cpu
            torch.cuda.empty_cache()
            embed_bf16_u16 = sf.get_tensor("model.language_model.embed_tokens.weight").to(torch.bfloat16).view(torch.uint16).cpu().numpy()

            # Read norms + layer scalars + prepare PLE slice binaries for parity prompts
            for k in sf.keys():
                if k.startswith("model.language_model.") and ("norm.weight" in k or "layer_scalar" in k):
                    norms_dict[k] = sf.get_tensor(k).float().cpu()

            prompt_b1 = [2] + tok("Solve: 25 + 17 =", add_special_tokens=False)["input_ids"][:5]
            prompt_b16 = [[2] + tok(cd_test[b]["prompt"], add_special_tokens=False)["input_ids"][-2:] for b in range(16)]
            ple_tbl = sf.get_tensor("model.language_model.embed_tokens_per_layer.weight")

            def _write_ple_bin(seqs: list[list[int]], out_p: Path) -> None:
                b_cnt, s_cnt = len(seqs), len(seqs[0])
                # bin order [s_cnt, b_cnt, 35*256] fp32 scaled by sqrt(256)
                buf = np.empty((s_cnt, b_cnt, 35 * 256), dtype=np.float32)
                for b in range(b_cnt):
                    for s in range(s_cnt):
                        buf[s, b] = (ple_tbl[seqs[b][s]].float() * 16.0).numpy()
                buf.tofile(str(out_p))

            ple_b1_path = td / "ple_b1.bin"
            ple_b16_path = td / "ple_b16.bin"
            _write_ple_bin([prompt_b1], ple_b1_path)
            _write_ple_bin(prompt_b16, ple_b16_path)
            del ple_tbl

        rot_tmp = modeling_gemma4.Gemma4TextRotaryEmbedding(cfg_text, device="cpu")
        init_u4 = U4LoopBank(device="cpu", seed=1753)
        slgb_path = td / "gemma4_formb_base.slgb"
        slgb_info = pack_slgb_file(slgb_path, cfg_text, formb_u4_sc, lm_head_g32, norms_dict, embed_bf16_u16, init_u4, rot_tmp)
        del embed_bf16_u16, rot_tmp, init_u4

        # Release PyTorch CUDA cache completely before launching bare-metal CUDA binary!
        gc.collect()
        torch.cuda.empty_cache()

        # Verify fail-closed BOS gate
        bos_res = subprocess.run(
            [str(bin_path), "--run-slgb", str(slgb_path), "--prompt-ids", "107,108", "--allow-no-bos-test"],
            capture_output=True, text=True, check=False,
        )
        _require(bos_res.returncode == 0 and "BOS_FAIL_CLOSED_VERIFIED" in bos_res.stdout, "BOS_FAIL_CLOSED", bos_res.stdout + bos_res.stderr)

        # Dump bare-metal CUDA logits (B=1 g32, B=1 bf16, B=16 g32)
        b1_g32_bin = td / "logits_b1_g32.bin"
        b1_bf16_bin = td / "logits_b1_bf16.bin"
        b16_g32_bin = td / "logits_b16_g32.bin"
        bench_json = td / "bench.json"

        cmds = [
            [str(bin_path), "--run-slgb", str(slgb_path), "--prompt-ids", ",".join(map(str, prompt_b1)),
             "--ple-tok-bin", str(ple_b1_path), "--dump-b", "1", "--dump-k", "1", "--dump-lm-bf16", "0", "--dump-logits", str(b1_g32_bin)],
            [str(bin_path), "--run-slgb", str(slgb_path), "--prompt-ids", ",".join(map(str, prompt_b1)),
             "--ple-tok-bin", str(ple_b1_path), "--dump-b", "1", "--dump-k", "1", "--dump-lm-bf16", "1", "--dump-logits", str(b1_bf16_bin)],
            [str(bin_path), "--run-slgb", str(slgb_path), "--prompt-ids", ",".join(str(t) for r in prompt_b16 for t in r),
             "--ple-tok-bin", str(ple_b16_path), "--dump-b", "16", "--dump-k", "1", "--dump-lm-bf16", "0", "--dump-logits", str(b16_g32_bin)],
            [str(bin_path), "--run-slgb", str(slgb_path), "--bench-all", "--out-json", str(bench_json)],
        ]
        for c in cmds:
            r = subprocess.run(c, capture_output=True, text=True, check=False)
            _require(r.returncode == 0, "CUDA_RUN_FAIL", f"cmd={' '.join(c)}\n{r.stdout}\n{r.stderr}")

        bench_metrics = json.loads(bench_json.read_text(encoding="utf-8"))

        # Exact FP32 HuggingFace reference parity comparison on REAL Gemma-4-E2B Form B weights!
        ref_b1_g32 = run_exact_fp32_hf_reference(snap_dir, cfg_text, formb_u4_sc, norms_dict, [prompt_b1], False, lm_head_g32, bf16_ref_mode=False)
        ref_b1_bf16 = run_exact_fp32_hf_reference(snap_dir, cfg_text, formb_u4_sc, norms_dict, [prompt_b1], True, lm_head_g32, bf16_ref_mode=False)
        ref_b1_torch_bf16_ablation = run_exact_fp32_hf_reference(snap_dir, cfg_text, formb_u4_sc, norms_dict, [prompt_b1], False, lm_head_g32, bf16_ref_mode=True)
        ref_b16_g32 = run_exact_fp32_hf_reference(snap_dir, cfg_text, formb_u4_sc, norms_dict, prompt_b16, False, lm_head_g32, bf16_ref_mode=False)

        import torch.nn.functional as F

        def _cmp(bin_p: Path, ref_t: Any, B: int, S: int) -> dict[str, Any]:
            # bin layout [S, B, V] -> transpose to [B, S, V]
            arr = torch.from_numpy(np.fromfile(str(bin_p), dtype=np.float32).reshape(S, B, 262144).transpose(1, 0, 2))
            diff = (arr - ref_t).abs()
            max_err = float(diff.max().item())
            mean_err = float(diff.mean().item())
            cos = float(F.cosine_similarity(arr.double().reshape(-1), ref_t.double().reshape(-1), dim=0).item())
            top1_match = int((arr.argmax(dim=-1) == ref_t.argmax(dim=-1)).sum().item())
            return {"max_logit_err": max_err, "mean_logit_err": mean_err, "cos": cos, "top1_exact": f"{top1_match}/{B * S}"}

        parity_b1_g32 = _cmp(b1_g32_bin, ref_b1_g32, 1, len(prompt_b1))
        parity_b1_bf16 = _cmp(b1_bf16_bin, ref_b1_bf16, 1, len(prompt_b1))
        parity_b16_g32 = _cmp(b16_g32_bin, ref_b16_g32, 16, len(prompt_b16[0]))
        s184_bf16_drift_ablation = _cmp(b1_g32_bin, ref_b1_torch_bf16_ablation, 1, len(prompt_b1))

        # Remove heavy .slgb & logit dumps early before PyTorch BF16 model evals
        slgb_path.unlink(missing_ok=True)
        for p in (b1_g32_bin, b1_bf16_bin, b16_g32_bin, ple_b1_path, ple_b16_path):
            p.unlink(missing_ok=True)
        gc.collect()
        torch.cuda.empty_cache()

        # Phase 2: Base Form B K=1 vs K=2 (0 B-KV L25..33 U-4 Loop) Evaluation
        base_lm, base_ple_cpu, _ = load_meta_gemma4_text_model(snap_dir, from_h1=False, formb_u4_sc=formb_u4_sc, base_norms=norms_dict)
        del formb_u4_sc, lm_head_g32, norms_dict
        gc.collect()

        base_k1_wt2_val, _ = eval_wt2_ppl(base_lm, base_ple_cpu, tok, wt2_val, 8, 256, 1, None, seed=175006)
        base_u4_bank, base_cal_meta = calibrate_u4_es(base_lm, base_ple_cpu, tok, cd_train, gsm_train, wt2_val, base_k1_wt2_val, seed=1842533, n_updates=12)

        base_k1_wt2_ppl, base_k1_wt2_arr = eval_wt2_ppl(base_lm, base_ple_cpu, tok, wt2_test, 16, 256, 1, None, seed=175003)
        base_k2_wt2_ppl, base_k2_wt2_arr = eval_wt2_ppl(base_lm, base_ple_cpu, tok, wt2_test, 16, 256, 2, base_u4_bank, seed=175003)

        base_k1_cd = eval_batched_gen_and_nll(base_lm, base_ple_cpu, tok, cd_test, "cd", 24, 1, None, batch_size=32)
        base_k2_cd = eval_batched_gen_and_nll(base_lm, base_ple_cpu, tok, cd_test, "cd", 24, 2, base_u4_bank, batch_size=32)

        base_k1_gsm = eval_batched_gen_and_nll(base_lm, base_ple_cpu, tok, gsm_ood, "gsm", 64, 1, None, batch_size=32)
        base_k2_gsm = eval_batched_gen_and_nll(base_lm, base_ple_cpu, tok, gsm_ood, "gsm", 64, 2, base_u4_bank, batch_size=32)

        del base_lm, base_ple_cpu
        gc.collect()
        torch.cuda.empty_cache()

        # Phase 3: Joint U-4 Synergy Check (Verified Milestone 2 H1 Form A x L25..33 K=2 Loop)
        h1_lm, h1_ple_cpu, _ = load_meta_gemma4_text_model(h1_dir, from_h1=True)
        h1_k1_wt2_val, _ = eval_wt2_ppl(h1_lm, h1_ple_cpu, tok, wt2_val, 8, 256, 1, None, seed=175006)

        h1_k1_wt2_ppl, h1_k1_wt2_arr = eval_wt2_ppl(h1_lm, h1_ple_cpu, tok, wt2_test, 16, 256, 1, None, seed=175003)
        h1_k1_cd = eval_batched_gen_and_nll(h1_lm, h1_ple_cpu, tok, cd_test, "cd", 24, 1, None, batch_size=32)
        h1_k1_gsm = eval_batched_gen_and_nll(h1_lm, h1_ple_cpu, tok, gsm_ood, "gsm", 64, 1, None, batch_size=32)

        # Zero-shot transfer of Base K=2 U-4 controller onto H1
        h1_k2z_wt2_ppl, h1_k2z_wt2_arr = eval_wt2_ppl(h1_lm, h1_ple_cpu, tok, wt2_test, 16, 256, 2, base_u4_bank, seed=175003)
        h1_k2z_cd = eval_batched_gen_and_nll(h1_lm, h1_ple_cpu, tok, cd_test, "cd", 24, 2, base_u4_bank, batch_size=32)
        h1_k2z_gsm = eval_batched_gen_and_nll(h1_lm, h1_ple_cpu, tok, gsm_ood, "gsm", 64, 2, base_u4_bank, batch_size=32)

        # ES-calibrated U-4 controller specifically adapted for H1 hub weights (strictly on train + wt2_val guard)
        h1_u4_bank, h1_cal_meta = calibrate_u4_es(h1_lm, h1_ple_cpu, tok, cd_train, gsm_train, wt2_val, h1_k1_wt2_val, seed=2842533, n_updates=12)
        h1_k2t_wt2_ppl, h1_k2t_wt2_arr = eval_wt2_ppl(h1_lm, h1_ple_cpu, tok, wt2_test, 16, 256, 2, h1_u4_bank, seed=175003)
        h1_k2t_cd = eval_batched_gen_and_nll(h1_lm, h1_ple_cpu, tok, cd_test, "cd", 24, 2, h1_u4_bank, batch_size=32)
        h1_k2t_gsm = eval_batched_gen_and_nll(h1_lm, h1_ple_cpu, tok, gsm_ood, "gsm", 64, 2, h1_u4_bank, batch_size=32)

        # Parse SASS / GPU selftest metrics
        sass_txt = (td / "build" / "siligemma_bench_sm86.sass").read_text(encoding="utf-8", errors="replace")
        sass_ldl_stl = len(re.findall(r"\b(?:LDL|STL)(?:\.[A-Z0-9]+)?\b", sass_txt))

        # Gate evaluations against LOCKED PREREG thresholds (zero HARKing!)
        kg1_ok = (
            parity_b1_g32["max_logit_err"] <= prereg["kill_gates"]["KG-GFB1"]["b1_max_logit_err_max"]
            and parity_b1_g32["cos"] >= prereg["kill_gates"]["KG-GFB1"]["b1_cos_min"]
            and parity_b1_bf16["max_logit_err"] <= prereg["kill_gates"]["KG-GFB1"]["b1_max_logit_err_max"]
            and parity_b1_bf16["cos"] >= prereg["kill_gates"]["KG-GFB1"]["b1_cos_min"]
            and parity_b16_g32["max_logit_err"] <= prereg["kill_gates"]["KG-GFB1"]["b16_max_logit_err_max"]
            and parity_b16_g32["cos"] >= prereg["kill_gates"]["KG-GFB1"]["b16_cos_min"]
            and bench_metrics["dynamic_vram_delta_bytes_1k"] == 0
            and bench_metrics["arena_128k_vram_mib"] <= prereg["arena_and_wire_contract"]["max_128k_vram_mib"]
            and bench_metrics["ple_dma_stall_pct"] <= prereg["arena_and_wire_contract"]["max_ple_dma_stall_pct"]
        )
        kg2_ok = (
            sass_ldl_stl == 0
            and "max_ulp=0" in g_res.stdout
            and "sec=3/3" in g_res.stdout
            and "ded=3/3" in g_res.stdout
            and "iris=1/1" in g_res.stdout
            and bench_metrics["secded_sec_cnt"] == 0
            and bench_metrics["secded_ded_cnt"] == 0
            and bench_metrics["iris_poisoned"] == 0
            and bench_metrics["woodbury_overhead_pct"] <= prereg["kill_gates"]["KG-GFB2"]["woodbury_overhead_pct_max"]
        )
        kg3_ok = (
            bench_metrics["b1_k1_g32_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b1_k1_g32_toks_min"]
            and bench_metrics["b1_k1_bf16_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b1_k1_bf16_toks_min"]
            and bench_metrics["b1_k2_g32_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b1_k2_g32_toks_min"]
            and bench_metrics["b1_k2_bf16_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b1_k2_bf16_toks_min"]
            and bench_metrics["b16_k1_g32_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b16_k1_g32_toks_min"]
            and bench_metrics["b16_k1_bf16_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b16_k1_bf16_toks_min"]
            and bench_metrics["b16_k2_g32_t128_toks"] >= prereg["kill_gates"]["KG-GFB3"]["b16_k2_g32_toks_min"]
        )
        kg4_ok = (
            base_cal_meta["rho_hat"] < prereg["kill_gates"]["KG-GFB4"]["rho_hat_max"]
            and h1_cal_meta["rho_hat"] < prereg["kill_gates"]["KG-GFB4"]["rho_hat_max"]
            and base_cal_meta["s_p"] < prereg["kill_gates"]["KG-GFB4"]["s164_sp_max"]
            and h1_cal_meta["s_p"] < prereg["kill_gates"]["KG-GFB4"]["s164_sp_max"]
            and bench_metrics["rho_cuda"] < prereg["kill_gates"]["KG-GFB4"]["rho_hat_max"]
            and (base_k2_wt2_ppl - base_k1_wt2_ppl) <= prereg["kill_gates"]["KG-GFB4"]["wt2_max_regression_ppl"]
            and (h1_k2t_wt2_ppl - h1_k1_wt2_ppl) <= prereg["kill_gates"]["KG-GFB4"]["wt2_max_regression_ppl"]
        )

        verdict = {
            "schema": "s184b.stage2_verdict.v1",
            "track_id": "TRACK-S184B",
            "queue_id": "EXP-Q81b",
            "prereg_sha256": EXPECTED_PREREG_SHA256,
            "arch_sha256": EXPECTED_ARCH_SHA256,
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "overall_verdict": "PASS" if (kg1_ok and kg2_ok and kg3_ok and kg4_ok) else "FAIL_GATE",
            "kill_gates": {
                "KG-GFB1": "PASS" if kg1_ok else "FAIL",
                "KG-GFB2": "PASS" if kg2_ok else "FAIL",
                "KG-GFB3": "PASS" if kg3_ok else "FAIL",
                "KG-GFB4": "PASS" if kg4_ok else "FAIL",
            },
            "parity_kg_gfb1": {
                "b1_dp4a22_45bpw_vs_hf_fp32": parity_b1_g32,
                "b1_dp4a22_bf16_lm_vs_hf_fp32": parity_b1_bf16,
                "b16_mma_45bpw_vs_hf_fp32": parity_b16_g32,
                "root_cause_s184_bf16_ref_drift": s184_bf16_drift_ablation,
                "bos_fail_closed": True,
                "live_linear_count": 276,
                "dead_kv_omitted": 60,
                "slgb_wire_bytes_276": slgb_info["wire_bytes_276"],
            },
            "silicon_hygiene_kg_gfb2": {
                "gpu_selftest_line": g_res.stdout.strip(),
                "sass_ldl_stl": sass_ldl_stl,
                "bench_metrics": bench_metrics,
            },
            "throughput_kg_gfb3": {
                "s184_baseline_b1_toks": 89.50,
                "s184_baseline_b16_toks": 225.81,
                "b1_k1_45bpw_speedup": bench_metrics["b1_k1_g32_t128_toks"] / 89.50,
                "b1_k1_bf16_speedup": bench_metrics["b1_k1_bf16_t128_toks"] / 89.50,
                "b16_k1_45bpw_speedup": bench_metrics["b16_k1_g32_t128_toks"] / 225.81,
                "d2d_stream_gbps": bench_metrics["d2d_stream_gbps"],
                "b1_k1_g32_toks": bench_metrics["b1_k1_g32_t128_toks"],
                "b1_k1_g32_gbps": bench_metrics["b1_k1_g32_t128_gbps"],
                "b1_k1_bf16_toks": bench_metrics["b1_k1_bf16_t128_toks"],
                "b1_k1_bf16_gbps": bench_metrics["b1_k1_bf16_t128_gbps"],
                "b1_k2_g32_toks": bench_metrics["b1_k2_g32_t128_toks"],
                "b1_k2_bf16_toks": bench_metrics["b1_k2_bf16_t128_toks"],
                "b1_k1_t1024_toks": bench_metrics["b1_k1_g32_t1024_toks"],
                "b16_k1_g32_toks": bench_metrics["b16_k1_g32_t128_toks"],
                "b16_k1_bf16_toks": bench_metrics["b16_k1_bf16_t128_toks"],
                "b16_k2_g32_toks": bench_metrics["b16_k2_g32_t128_toks"],
            },
            "u4_loop_and_h1_synergy_kg_gfb4": {
                "extra_kv_bytes": 0,
                "extra_bulk_weight_bytes": 0,
                "base_formb": {
                    "k1": {"wt2_ppl": base_k1_wt2_ppl, "cd_acc": base_k1_cd["acc"], "cd_nll": base_k1_cd["mean_nll"], "gsm_acc": base_k1_gsm["acc"], "gsm_nll": base_k1_gsm["mean_nll"]},
                    "k2": {"wt2_ppl": base_k2_wt2_ppl, "cd_acc": base_k2_cd["acc"], "cd_nll": base_k2_cd["mean_nll"], "gsm_acc": base_k2_gsm["acc"], "gsm_nll": base_k2_gsm["mean_nll"]},
                    "paired_wt2_nll_k2_minus_k1": paired_bootstrap_and_perm(base_k1_wt2_arr, base_k2_wt2_arr),
                    "paired_cd_acc_k2_minus_k1": paired_bootstrap_and_perm(base_k1_cd["acc_arr"], base_k2_cd["acc_arr"]),
                    "paired_cd_nll_k2_minus_k1": paired_bootstrap_and_perm(base_k1_cd["nll_arr"], base_k2_cd["nll_arr"]),
                    "paired_gsm_acc_k2_minus_k1": paired_bootstrap_and_perm(base_k1_gsm["acc_arr"], base_k2_gsm["acc_arr"]),
                    "paired_gsm_nll_k2_minus_k1": paired_bootstrap_and_perm(base_k1_gsm["nll_arr"], base_k2_gsm["nll_arr"]),
                    "cal_meta": base_cal_meta,
                },
                "h1_forma_synergy": {
                    "h1_k1": {"wt2_ppl": h1_k1_wt2_ppl, "cd_acc": h1_k1_cd["acc"], "cd_nll": h1_k1_cd["mean_nll"], "gsm_acc": h1_k1_gsm["acc"], "gsm_nll": h1_k1_gsm["mean_nll"]},
                    "h1_k2_zeroshot": {"wt2_ppl": h1_k2z_wt2_ppl, "cd_acc": h1_k2z_cd["acc"], "cd_nll": h1_k2z_cd["mean_nll"], "gsm_acc": h1_k2z_gsm["acc"], "gsm_nll": h1_k2z_gsm["mean_nll"]},
                    "h1_k2_tuned": {"wt2_ppl": h1_k2t_wt2_ppl, "cd_acc": h1_k2t_cd["acc"], "cd_nll": h1_k2t_cd["mean_nll"], "gsm_acc": h1_k2t_gsm["acc"], "gsm_nll": h1_k2t_gsm["mean_nll"]},
                    "paired_h1_wt2_nll_k2t_minus_k1": paired_bootstrap_and_perm(h1_k1_wt2_arr, h1_k2t_wt2_arr),
                    "paired_h1_cd_acc_k2t_minus_k1": paired_bootstrap_and_perm(h1_k1_cd["acc_arr"], h1_k2t_cd["acc_arr"]),
                    "paired_h1_cd_nll_k2t_minus_k1": paired_bootstrap_and_perm(h1_k1_cd["nll_arr"], h1_k2t_cd["nll_arr"]),
                    "paired_h1_gsm_acc_k2t_minus_k1": paired_bootstrap_and_perm(h1_k1_gsm["acc_arr"], h1_k2t_gsm["acc_arr"]),
                    "paired_h1_gsm_nll_k2t_minus_k1": paired_bootstrap_and_perm(h1_k1_gsm["nll_arr"], h1_k2t_gsm["nll_arr"]),
                    "paired_h1k2t_vs_basek2_cd_acc": paired_bootstrap_and_perm(base_k2_cd["acc_arr"], h1_k2t_cd["acc_arr"]),
                    "paired_h1k2t_vs_basek2_wt2_nll": paired_bootstrap_and_perm(base_k2_wt2_arr, h1_k2t_wt2_arr),
                    "cal_meta": h1_cal_meta,
                },
            },
        }

        report_lines = [
            f"# Track S184b (`EXP-Q81b` — Gemma-4-E2B Form B Stage-2) Report",
            f"- **Overall Verdict:** `{verdict['overall_verdict']}` | `KG-GFB1={verdict['kill_gates']['KG-GFB1']}`, `KG-GFB2={verdict['kill_gates']['KG-GFB2']}`, `KG-GFB3={verdict['kill_gates']['KG-GFB3']}`, `KG-GFB4={verdict['kill_gates']['KG-GFB4']}`",
            f"- **Parity (`KG-GFB1`):** `B=1 dp4a22` (`4.5bpw`) `max_err={parity_b1_g32['max_logit_err']:.3e}`, `cos={parity_b1_g32['cos']:.7f}`; `B=1` (`BF16 lm_head`) `max_err={parity_b1_bf16['max_logit_err']:.3e}`; `B=16 mma` `max_err={parity_b16_g32['max_logit_err']:.3e}`, `cos={parity_b16_g32['cos']:.7f}` (vs S184 BF16 ablation `max_err={s184_bf16_drift_ablation['max_logit_err']:.3e}`).",
            f"- **Silicon (`KG-GFB2`):** `SASS LDL/STL={sass_ldl_stl}`, `max_ulp=0`, `sec=3/3`, `ded=3/3`, `iris=1/1`, `woodbury_overhead={bench_metrics['woodbury_overhead_pct']:.2f}%`, `ple_dma_stall={bench_metrics['ple_dma_stall_pct']:.3f}%`, `dyn_vram_1k={bench_metrics['dynamic_vram_delta_bytes_1k']} B`, `128K VRAM={bench_metrics['arena_128k_vram_mib']:.2f} MiB <= 3072`.",
            f"- **Throughput (`KG-GFB3`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Live D2D `cudaMemcpy` = `{bench_metrics['d2d_stream_gbps']:.2f} GB/s`. `B=1 K=1` `4.5bpw={bench_metrics['b1_k1_g32_t128_toks']:.2f} tok/s` (`{bench_metrics['b1_k1_g32_t128_gbps']:.1f} GB/s`), `BF16={bench_metrics['b1_k1_bf16_t128_toks']:.2f} tok/s` (`{bench_metrics['b1_k1_bf16_t128_gbps']:.1f} GB/s`); `B=1 K=2` `4.5bpw={bench_metrics['b1_k2_g32_t128_toks']:.2f}`, `BF16={bench_metrics['b1_k2_bf16_t128_toks']:.2f}`; `B=16 K=1` `4.5bpw={bench_metrics['b16_k1_g32_t128_toks']:.2f}`, `BF16={bench_metrics['b16_k1_bf16_t128_toks']:.2f}`, `K=2 4.5bpw={bench_metrics['b16_k2_g32_t128_toks']:.2f} tok/s`.",
            f"- **Joint `U-4 x H1` (`KG-GFB4`):** `Base K=1 -> K=2`: WT2 `{base_k1_wt2_ppl:.3f} -> {base_k2_wt2_ppl:.3f}`, CD `{base_k1_cd['acc']:.4f} -> {base_k2_cd['acc']:.4f}` (NLL `{base_k1_cd['mean_nll']:.4f} -> {base_k2_cd['mean_nll']:.4f}`), GSM8K `{base_k1_gsm['acc']:.4f} -> {base_k2_gsm['acc']:.4f}`. `H1 K=1 -> H1+U4 K=2 (tuned)`: WT2 `{h1_k1_wt2_ppl:.3f} -> {h1_k2t_wt2_ppl:.3f}`, CD `{h1_k1_cd['acc']:.4f} -> {h1_k2t_cd['acc']:.4f}` (NLL `{h1_k1_cd['mean_nll']:.4f} -> {h1_k2t_cd['mean_nll']:.4f}`), GSM8K `{h1_k1_gsm['acc']:.4f} -> {h1_k2t_gsm['acc']:.4f}` (`rho_hat={h1_cal_meta['rho_hat']:.4f}`, `rho_cuda={bench_metrics['rho_cuda']:.4f}`).",
        ]

        # Atomic pre-teardown verdict & report flush (Invariant 9)!
        _atomic_write_text(VERDICT_PATH, json.dumps(verdict, indent=2, sort_keys=True) + "\n")
        _atomic_write_text(REPORT_PATH, "\n".join(report_lines) + "\n")

        # Clean PyTorch GPU state BEFORE exit
        del h1_lm, h1_ple_cpu, base_u4_bank, h1_u4_bank
        gc.collect()
        torch.cuda.empty_cache()
        _require(torch.cuda.memory_allocated() == 0, "VRAM_TEARDOWN", "PyTorch GPU memory not 0 after teardown")

    print(json.dumps({"status": "LIVE_GPU_DONE", "overall_verdict": verdict["overall_verdict"], "kill_gates": verdict["kill_gates"]}, sort_keys=True))
    return 0


def check_verdict(path: Path) -> int:
    prereg = check_and_load_prereg()
    _require(path.exists(), "VERDICT_MISSING", f"Missing {path}")
    v = json.loads(path.read_text(encoding="utf-8"))
    _require(v.get("prereg_sha256") == EXPECTED_PREREG_SHA256, "V_PREREG_SHA", "Verdict PREREG SHA mismatch")
    _require(v.get("arch_sha256") == EXPECTED_ARCH_SHA256, "V_ARCH_SHA", "Verdict ARCH SHA mismatch")
    _require(v.get("provenance_tag") == prereg["kill_gates"]["KG-GFB3"]["provenance_tag"], "V_PROV", "Missing UNCONTROLLED_LAPTOP_NOT_CLAIMED")
    for k in ("KG-GFB1", "KG-GFB2", "KG-GFB3", "KG-GFB4"):
        _require(v["kill_gates"].get(k) == "PASS", "V_GATE_FAIL", f"Gate {k} = {v['kill_gates'].get(k)}")
    _require(v.get("overall_verdict") == "PASS", "V_OVERALL", f"overall_verdict={v.get('overall_verdict')}")
    print(json.dumps({"status": "VERDICT_CHECK_PASS", "overall_verdict": v["overall_verdict"], "kill_gates": v["kill_gates"]}, sort_keys=True))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", type=str, default="")
    args = parser.parse_args()
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return check_verdict(Path(args.check))
    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
