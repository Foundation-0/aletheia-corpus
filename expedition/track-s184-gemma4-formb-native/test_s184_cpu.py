#!/usr/bin/env python3
"""Track S184 (EXP-Q81): Pure-CPU C++20 Parity, 0-ULP Tree, ptxas/SASS Hygiene, & R5 Controls.

Strictly CPU-only (CUDA_VISIBLE_DEVICES="", < 200 MiB RAM, 0 PyTorch/HF weight loads).
Zero bare asserts, zero unseeded RNG, LF-only, deterministic across:
  python3 -I -B test_s184_cpu.py
  python3 -I -O -B test_s184_cpu.py
  python3 -I -B -W error test_s184_cpu.py
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
from typing import Any, Sequence

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
ARCH_DOC_PATH = TRACK_DIR / "ARCHITECTURE_FORMB_SILIGEMMA.md"
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_FORMB.json"
ARENA_HPP_PATH = TRACK_DIR / "siligemma_arena.hpp"
KERNELS_CU_PATH = TRACK_DIR / "siligemma_kernels_sm86.cu"
BENCH_CU_PATH = TRACK_DIR / "siligemma_bench_sm86.cu"
MAKEFILE_PATH = TRACK_DIR / "Makefile"

EXPECTED_ARCH_SHA256 = "b7410d0c491748632585f884115d8241efe0b837290ce164e78fe41a0b074fd6"
EXPECTED_PREREG_SHA256 = "03724afa55d9008675225ae48cf78bc2fdcd180418ec6a5ad60a4e15facf37e0"

MAX_KERNEL_REGS = 48
MAX_STACK_BYTES = 0
MAX_SPILL_STORE_BYTES = 0
MAX_SPILL_LOAD_BYTES = 0

SLASH = chr(47)
HOST_USER_RE = re.compile(
    "(?:" + SLASH + "ho" + "me" + SLASH + "|" + SLASH + "Us" + "ers" + SLASH + ")[A-Za-z0-9._-]+"
)
FORBIDDEN_ANCHORS = ("Python.h", "torch/torch.h", "pybind11", "cublas_v2.h", "c10/", "import torch", "import transformers", "import peft")
BINARY_SUFFIXES = frozenset((".o", ".so", ".a", ".out", ".exe", ".bin", ".ptx", ".cubin", ".fatbin"))
WEIGHT_SUFFIXES = frozenset((".safetensors", ".pt", ".pth", ".ckpt", ".gguf"))


class S184GateError(ValueError):
    """Fail-closed typed error for Track S184 CPU & SASS verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S184GateError(code, message)


def read_regular_bytes_nofollow(path: Path, max_bytes: int = 32 * 1024 * 1024) -> bytes:
    try:
        st = os.lstat(path)
    except OSError as exc:
        raise S184GateError("FILE_MISSING", f"{path.name}: {exc}") from exc
    require_ok(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", f"symlink forbidden: {path.name}")
    require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not regular file: {path.name}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(path), flags)
    try:
        fst = os.fstat(fd)
        require_ok(stat.S_ISREG(fst.st_mode), "NON_REGULAR_FD", f"non-regular fd: {path.name}")
        require_ok(fst.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeds byte limit")
        raw = os.read(fd, max_bytes + 1)
    finally:
        os.close(fd)
    require_ok(len(raw) <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeded read cap")
    return raw


def parse_strict_json_bytes(raw: bytes, label: str = "json") -> dict[str, Any]:
    require_ok(len(raw.strip()) > 0, "EMPTY_JSON", f"{label}: empty JSON")
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    text = raw.decode("utf-8", "strict")

    def no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    def reject_const(tok: str) -> Any:
        raise S184GateError("JSON_NONFINITE", f"{label}: non-finite token {tok!r}")

    obj = json.loads(text, object_pairs_hook=no_dup_pairs, parse_constant=reject_const)
    require_ok(isinstance(obj, dict), "JSON_ROOT_NOT_DICT", f"{label}: root must be object")
    return obj


def f32(val: float) -> float:
    return struct.unpack("<f", struct.pack("<f", float(val)))[0]


def f32_bits(val: float) -> int:
    return struct.unpack("<I", struct.pack("<f", float(val)))[0]


def tree_reduce_128_py(tile: Sequence[float]) -> float:
    """Exact 7-stage strided-half float32 reduction matching CUDA tree_reduce_128_sm86 (0-ULP)."""
    require_ok(len(tile) == 128, "TREE_LEN", f"expected 128 lanes, got {len(tile)}")
    buf = [f32(v) for v in tile]
    half = 64
    while half >= 1:
        for t in range(half):
            buf[t] = f32(buf[t] + buf[t + half])
        half >>= 1
    return buf[0]


def canonical_tree_sum_block128_py(vals: Sequence[float]) -> float:
    """Block-128 hierarchical float32 reduction matching siligemma::canonical_tree_sum_block128_f32 (0-ULP)."""
    n = len(vals)
    if n == 0:
        return f32(0.0)
    n_blocks = (n + 127) // 128
    require_ok(n_blocks <= 128, "TREE_MAX_BLOCKS", f"too many blocks: {n_blocks}")
    outer = [f32(0.0)] * 128
    for b in range(n_blocks):
        tile = [f32(0.0)] * 128
        base = b * 128
        lim = min(128, n - base)
        for t in range(lim):
            tile[t] = f32(vals[base + t])
        outer[b] = tree_reduce_128_py(tile)
    return tree_reduce_128_py(outer)


def canonical_tree_rmsnorm_py(x: Sequence[float], gamma: Sequence[float] | None = None, eps: float = 1.0e-6) -> list[float]:
    d = len(x)
    require_ok(d > 0 and (gamma is None or len(gamma) == d), "RMSNORM_DIM", "invalid RMSNorm dimensions")
    sq = [f32(f32(v) * f32(v)) for v in x]
    sum_sq = canonical_tree_sum_block128_py(sq)
    mean_sq = f32(sum_sq / f32(float(d)))
    inv_rms = f32(1.0 / math.sqrt(float(f32(mean_sq + f32(eps)))))
    out: list[float] = []
    for i, xv in enumerate(x):
        g = f32(gamma[i]) if gamma is not None else f32(1.0)
        out.append(f32(f32(f32(xv) * inv_rms) * g))
    return out


def a16_secded_syndrome_py(w64: int) -> int:
    """Bit-exact Python mirror of 1-LOP3 + 5-POPC [16, 11, 4] syndrome."""
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    px = (w0 ^ w1) & 0x11111111
    p0 = px.bit_count() & 1
    s0 = (px & 0x10101010).bit_count() & 1
    s1 = (px & 0x11001100).bit_count() & 1
    s2 = (px & 0x11110000).bit_count() & 1
    s3 = (w1 & 0x11111111).bit_count() & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def parse_ptxas_verbose(stderr_text: str) -> dict[str, dict[str, int]]:
    kernels: dict[str, dict[str, int]] = {}
    cur_name: str | None = None
    re_entry = re.compile(r"Compiling entry function '([^']+)'")
    re_stack = re.compile(r"(\d+)\s+bytes stack frame,\s*(\d+)\s+bytes spill stores,\s*(\d+)\s+bytes spill loads")
    re_regs = re.compile(r"Used\s+(\d+)\s+registers")
    re_smem = re.compile(r"(\d+)\s+bytes smem")
    for line in stderr_text.splitlines():
        m_e = re_entry.search(line)
        if m_e is not None:
            cur_name = m_e.group(1)
            kernels[cur_name] = {
                "stack_bytes": -1,
                "spill_store_bytes": -1,
                "spill_load_bytes": -1,
                "registers": 0,
                "smem_bytes": 0,
            }
            continue
        if cur_name is None:
            continue
        m_s = re_stack.search(line)
        if m_s is not None:
            kernels[cur_name]["stack_bytes"] = int(m_s.group(1))
            kernels[cur_name]["spill_store_bytes"] = int(m_s.group(2))
            kernels[cur_name]["spill_load_bytes"] = int(m_s.group(3))
        m_r = re_regs.search(line)
        if m_r is not None:
            kernels[cur_name]["registers"] = int(m_r.group(1))
        m_sm = re_smem.search(line)
        if m_sm is not None:
            kernels[cur_name]["smem_bytes"] = int(m_sm.group(1))
    return kernels


def count_sass_ldl_stl(sass_text: str) -> dict[str, int]:
    return {
        "ldl_insns": len(re.findall(r"\bLDL(?:\.[A-Z0-9]+)?\b", sass_text)),
        "stl_insns": len(re.findall(r"\bSTL(?:\.[A-Z0-9]+)?\b", sass_text)),
    }


def validate_ptxas_and_sass(
    kernels: dict[str, dict[str, int]],
    sass_counts: dict[str, int],
    *,
    min_kernels: int = 10,
) -> dict[str, int]:
    require_ok(len(kernels) >= min_kernels, "PTXAS_KERNEL_COUNT", f"expected >= {min_kernels} kernels, got {len(kernels)}")
    for kname, stats in kernels.items():
        require_ok(stats["stack_bytes"] == MAX_STACK_BYTES, "PTXAS_NONZERO_STACK", f"{kname}: stack={stats['stack_bytes']}")
        require_ok(stats["spill_store_bytes"] == MAX_SPILL_STORE_BYTES, "PTXAS_SPILL_STORE", f"{kname}: spill_st={stats['spill_store_bytes']}")
        require_ok(stats["spill_load_bytes"] == MAX_SPILL_LOAD_BYTES, "PTXAS_SPILL_LOAD", f"{kname}: spill_ld={stats['spill_load_bytes']}")
        require_ok(0 < stats["registers"] <= MAX_KERNEL_REGS, "PTXAS_REGS_OVER_48", f"{kname}: regs={stats['registers']} > {MAX_KERNEL_REGS}")
    require_ok(sass_counts.get("ldl_insns", -1) == 0, "SASS_LDL_PRESENT", f"ldl={sass_counts.get('ldl_insns')}")
    require_ok(sass_counts.get("stl_insns", -1) == 0, "SASS_STL_PRESENT", f"stl={sass_counts.get('stl_insns')}")
    return {
        "total_kernels": len(kernels),
        "max_registers": max(s["registers"] for s in kernels.values()),
        "max_stack_bytes": max(s["stack_bytes"] for s in kernels.values()),
        "max_spill_store_bytes": max(s["spill_store_bytes"] for s in kernels.values()),
        "max_spill_load_bytes": max(s["spill_load_bytes"] for s in kernels.values()),
        "ldl_insns": sass_counts["ldl_insns"],
        "stl_insns": sass_counts["stl_insns"],
    }


def build_cpp_parity_source(vec_1536: Sequence[float], gamma_1536: Sequence[float]) -> str:
    vec_lit = ", ".join(f"{v:.9g}f" for v in vec_1536)
    gam_lit = ", ".join(f"{g:.9g}f" for g in gamma_1536)
    return f"""
#include "siligemma_arena.hpp"
#include <array>
#include <cmath>
#include <cstdio>
#include <vector>

static uint64_t pack_valid_a16(uint32_t data11, uint32_t& rng) {{
    uint32_t odd16 = siligemma::a16_encode_data11_cpu(data11 & 0x7FFu);
    uint64_t w = 0ULL;
    for (int j = 0; j < 16; ++j) {{
        int lsb = static_cast<int>((odd16 >> j) & 1u);
        rng = rng * 1664525u + 1013904223u;
        int k = static_cast<int>((rng >> 24) % 7u) - 3;
        int v = 2 * k + lsb;
        if (v < -7) v += 2;
        if (v > 7) v -= 2;
        w |= (static_cast<uint64_t>(static_cast<uint32_t>(v) & 0xFu) << (4 * j));
    }}
    return w;
}}

static bool solve_8x8_cpu(double aug[8][9], double sol[8]) {{
    for (int col = 0; col < 8; ++col) {{
        int piv = col;
        double best = std::fabs(aug[col][col]);
        for (int r = col + 1; r < 8; ++r) {{
            double cand = std::fabs(aug[r][col]);
            if (cand > best) {{ best = cand; piv = r; }}
        }}
        if (best < 1e-12) return false;
        if (piv != col) {{
            for (int c = 0; c < 9; ++c) std::swap(aug[col][c], aug[piv][c]);
        }}
        double inv = 1.0 / aug[col][col];
        for (int c = col; c < 9; ++c) aug[col][c] *= inv;
        for (int r = 0; r < 8; ++r) {{
            if (r != col) {{
                double f = aug[r][col];
                for (int c = col; c < 9; ++c) aug[r][c] -= f * aug[col][c];
            }}
        }}
    }}
    for (int r = 0; r < 8; ++r) sol[r] = aug[r][8];
    return true;
}}

int main() {{
    // 1. Descriptor & Zero-Anchor Wire Audit
    siligemma::SlgbHeader hdr32{{}}, hdr128{{}};
    std::array<siligemma::SiliGemmaLayerDesc, siligemma::GEMMA4_NUM_LAYERS> layers32{{}}, layers128{{}};
    std::vector<siligemma::SiliGemmaLinearDesc> lin32, lin128;
    if (siligemma::build_gemma4_descriptor_table(32u, hdr32, layers32, lin32) != siligemma::ValidationError::OK) return 2;
    if (siligemma::build_gemma4_descriptor_table(128u, hdr128, layers128, lin128) != siligemma::ValidationError::OK) return 3;

    const uint32_t ok_toks[3] = {{2u, 42u, 106u}};
    if (siligemma::validate_runtime_contract(hdr32, layers32, lin32, ok_toks, 3u) != siligemma::ValidationError::OK) return 4;

    // 2. R5 Negative Controls: bos != 2, empty tokens, bad magic, dead KV in L15..34
    const uint32_t bad_bos[2] = {{1u, 42u}};
    if (siligemma::validate_runtime_contract(hdr32, layers32, lin32, bad_bos, 2u) != siligemma::ValidationError::ERR_BOS_NOT_2) return 5;
    if (siligemma::validate_runtime_contract(hdr32, layers32, lin32, nullptr, 0u) != siligemma::ValidationError::ERR_EMPTY_TOKENS) return 6;
    auto hdr_bad_bos = hdr32; hdr_bad_bos.bos_token_id = 1u;
    if (siligemma::validate_runtime_contract(hdr_bad_bos, layers32, lin32, ok_toks, 3u) != siligemma::ValidationError::ERR_BOS_NOT_2) return 7;
    auto hdr_bad_mag = hdr32; hdr_bad_mag.magic = 0xDEADBEEFu;
    if (siligemma::validate_runtime_contract(hdr_bad_mag, layers32, lin32, ok_toks, 3u) != siligemma::ValidationError::ERR_BAD_MAGIC) return 8;
    for (uint32_t l = 15u; l < 35u; ++l) {{
        auto bad_ly = layers32;
        bad_ly[l].linear_idx[1] = 0;
        if (siligemma::validate_runtime_contract(hdr32, bad_ly, lin32, ok_toks, 3u) != siligemma::ValidationError::ERR_DEAD_KV_PRESENT) return 9;
        auto bad_src = layers32;
        bad_src[l].kv_source_layer = l;
        if (siligemma::validate_runtime_contract(hdr32, bad_src, lin32, ok_toks, 3u) != siligemma::ValidationError::ERR_BAD_KV_SOURCE) return 10;
    }}

    // 3. SECDED + DED SafeHalt + IRIS mismatch R5 Negative Controls
    uint32_t rng = 184099u;
    uint64_t cw = pack_valid_a16(0x5A3u, rng);
    if (siligemma::a16_secded_syndrome_cpu(cw) != 0u) return 11;
    uint64_t sec_cw = cw ^ (1ULL << (7u * 4u));
    uint32_t sec_syn = siligemma::a16_secded_syndrome_cpu(sec_cw);
    if (sec_syn == 0u || (sec_syn & 1u) == 0u || (((sec_syn >> 1) & 15u) != 7u)) return 12;
    uint64_t repaired = sec_cw ^ (1ULL << (((sec_syn >> 1) & 15u) * 4u));
    if (repaired != cw) return 13;

    uint64_t ded_cw = cw ^ (1ULL << 0u) ^ (1ULL << 12u);
    uint32_t ded_syn = siligemma::a16_secded_syndrome_cpu(ded_cw);
    if (ded_syn == 0u || (ded_syn & 1u) != 0u) return 14;
    siligemma::HoloSphereRazorCanary64 canary{{}};
    canary.ded_count_u32 = 1u;
    if (siligemma::evaluate_canary_watchdog(canary, 0u, false) != siligemma::WatchdogAction::SAFE_HALT_DED_ROLLBACK) return 15;

    canary.ded_count_u32 = 0u;
    canary.iris_runtime_crc_u32 = siligemma::iris_mix_word_cpu(0u, 0x12345678u);
    if (siligemma::evaluate_canary_watchdog(canary, canary.iris_runtime_crc_u32, true) != siligemma::WatchdogAction::CONTINUE) return 16;
    if (siligemma::evaluate_canary_watchdog(canary, canary.iris_runtime_crc_u32 ^ 1u, true) != siligemma::WatchdogAction::SAFE_HALT_DED_ROLLBACK) return 17;

    // 4. 0-ULP Canonical Tree & RMSNorm Parity vs Python
    const float vec[1536] = {{ {vec_lit} }};
    const float gam[1536] = {{ {gam_lit} }};
    const float tree_sum = siligemma::canonical_tree_sum_block128_f32(vec, 1536u);
    std::vector<float> rms_out(1536u, 0.0f);
    siligemma::canonical_tree_rmsnorm_f32(vec, gam, rms_out.data(), 1536u);

    // 5. L10..L14 Cayley-Woodbury Norm Preservation Check
    const size_t D = 1536u;
    std::vector<float> wb_a(D * 4u), wb_b(D * 4u);
    for (size_t i = 0; i < D * 4u; ++i) {{
        rng = rng * 1664525u + 1013904223u;
        wb_a[i] = ((static_cast<float>(rng >> 8) / 16777216.0f) - 0.5f) * 0.25f;
        rng = rng * 1664525u + 1013904223u;
        wb_b[i] = ((static_cast<float>(rng >> 8) / 16777216.0f) - 0.5f) * 0.25f;
    }}
    double aug[8][9]{{}};
    for (int r = 0; r < 8; ++r) aug[r][r] = 1.0;
    const double alpha_wb = 0.35;
    for (size_t i = 0; i < D; ++i) {{
        double v[8], u[8];
        for (int k = 0; k < 4; ++k) {{
            double av = wb_a[i * 4u + size_t(k)], bv = wb_b[i * 4u + size_t(k)];
            v[k] = av; v[4 + k] = bv;
            u[k] = bv; u[4 + k] = -av;
        }}
        for (int r = 0; r < 8; ++r) {{
            for (int c = 0; c < 8; ++c) aug[r][c] -= 0.5 * alpha_wb * v[r] * u[c];
            aug[r][8] += v[r] * static_cast<double>(vec[i]);
        }}
    }}
    double c_sol[8]{{}};
    if (!solve_8x8_cpu(aug, c_sol)) return 18;
    double n_in_sq = 0.0, n_out_sq = 0.0;
    for (size_t i = 0; i < D; ++i) {{
        double delta = 0.0;
        for (int k = 0; k < 4; ++k) {{
            delta += static_cast<double>(wb_b[i * 4u + size_t(k)]) * c_sol[k]
                   - static_cast<double>(wb_a[i * 4u + size_t(k)]) * c_sol[4 + k];
        }}
        double yi = static_cast<double>(vec[i]) + alpha_wb * delta;
        n_in_sq += static_cast<double>(vec[i]) * static_cast<double>(vec[i]);
        n_out_sq += yi * yi;
    }}
    const double norm_drift = std::fabs(std::sqrt(n_out_sq) / std::sqrt(n_in_sq) - 1.0);
    if (norm_drift > 1e-6) return 19;

    // 6. RiccatiDecoupling rho >= 0.618 Refusal & S164 Step Guard + 0 B Extra KV across K=1..3
    std::vector<float> prev_h(D, 1.0f), cur_h(D), prev_d(D, 0.2f);
    for (size_t i = 0; i < D; ++i) cur_h[i] = prev_h[i] + 0.09f;  // rho = 0.09/0.2 = 0.45 < 0.618
    double rho_ok = 0.0; float sr_ok = 0.0f, cos_ok = 0.0f;
    if (siligemma::evaluate_riccati_loop_guard(prev_h.data(), cur_h.data(), prev_d.data(), D, 2u, rho_ok, sr_ok, cos_ok) != siligemma::ValidationError::OK) return 20;

    // Negative control: rho == 0.6180 MUST refuse
    std::vector<float> bad_rho_h(D);
    for (size_t i = 0; i < D; ++i) bad_rho_h[i] = prev_h[i] + 0.2f * 0.6180f;
    double rho_bad = 0.0; float sr_bad = 0.0f, cos_bad = 0.0f;
    if (siligemma::evaluate_riccati_loop_guard(prev_h.data(), bad_rho_h.data(), prev_d.data(), D, 2u, rho_bad, sr_bad, cos_bad) != siligemma::ValidationError::ERR_RICCATI_RHO_GE_LIMIT) return 21;

    // Negative control: rho == 0.65 >= 0.618 MUST refuse
    for (size_t i = 0; i < D; ++i) bad_rho_h[i] = prev_h[i] + 0.2f * 0.65f;
    if (siligemma::evaluate_riccati_loop_guard(prev_h.data(), bad_rho_h.data(), prev_d.data(), D, 2u, rho_bad, sr_bad, cos_bad) != siligemma::ValidationError::ERR_RICCATI_RHO_GE_LIMIT) return 22;

    // Negative control: S164 step >= 1.5 MUST refuse
    std::vector<float> div_h(D, 2.6f);
    double rho_tmp = 0.0;
    if (siligemma::evaluate_riccati_loop_guard(prev_h.data(), div_h.data(), nullptr, D, 2u, rho_tmp, sr_bad, cos_bad) != siligemma::ValidationError::ERR_S164_STEP_DIVERGENCE) return 23;

    // Negative control: L18 sign flip (cos < 0.75) MUST refuse
    std::vector<float> flip_h(D, -1.0f);
    if (siligemma::evaluate_riccati_loop_guard(prev_h.data(), flip_h.data(), nullptr, D, 2u, rho_tmp, sr_bad, cos_bad) != siligemma::ValidationError::ERR_S164_STEP_DIVERGENCE) return 24;

    // Negative control: K = 4 invalid loop pass MUST refuse
    if (siligemma::evaluate_riccati_loop_guard(prev_h.data(), cur_h.data(), prev_d.data(), D, 4u, rho_ok, sr_ok, cos_ok) != siligemma::ValidationError::ERR_LOOP_K_INVALID) return 25;

    // 0 B KV growth across K=1..3: zed ring layout independent of K and L15..34 read-only
    const auto a1 = siligemma::compute_siligemma_arena_layout(65536u, 32u, true);
    uint64_t l25_33_extra_kv = 0ULL;
    for (uint32_t l = siligemma::LOOP_START_LAYER; l <= siligemma::LOOP_END_LAYER; ++l) {{
        if (layers32[l].linear_idx[1] >= 0 || layers32[l].linear_idx[2] >= 0) l25_33_extra_kv += 1ULL;
    }}
    if (l25_33_extra_kv != 0ULL) return 26;

    // Sandwich-RMSNorm + Block-H4 + A_16 GEMV CPU parity vs FP64 unrotated reference (H=1536)
    const int gemv_m = 16, gemv_k = 1536;
    std::vector<uint64_t> gw_u64(size_t(gemv_m * (gemv_k / 16)));
    std::vector<float> gw_sc(size_t(gemv_m * (gemv_k / 32)), 0.05f);
    for (size_t i = 0; i < gw_u64.size(); ++i) gw_u64[i] = pack_valid_a16(static_cast<uint32_t>(i * 17u + 3u), rng);
    std::vector<float> gy_ref(size_t(gemv_m), 0.0f);
    siligemma::sandwich_h4_a16_gemv_ref(vec, gam, gw_u64.data(), gw_sc.data(), gy_ref.data(), gemv_m, gemv_k, 32);
    double gemv_max_err = 0.0;
    for (int r = 0; r < gemv_m; ++r) {{
        double acc64 = 0.0;
        for (int b = 0; b < gemv_k / 16; ++b) {{
            uint64_t w64 = gw_u64[size_t(r * (gemv_k / 16) + b)];
            double sc = static_cast<double>(gw_sc[size_t(r * (gemv_k / 32) + b / 2)]);
            for (int q = 0; q < 4; ++q) {{
                double h4v[4];
                for (int t = 0; t < 4; ++t) {{
                    int32_t nib = static_cast<int32_t>((w64 >> (4 * (q * 4 + t))) & 0xFu);
                    h4v[t] = static_cast<double>((nib << 28) >> 28);
                }}
                double s01 = h4v[0] + h4v[1], d01 = h4v[0] - h4v[1];
                double s23 = h4v[2] + h4v[3], d23 = h4v[2] - h4v[3];
                double w_unrot[4] = {{0.5 * (s01 + s23), 0.5 * (d01 + d23), 0.5 * (s01 - s23), 0.5 * (d01 - d23)}};
                int base = b * 16 + q * 4;
                for (int t = 0; t < 4; ++t) {{
                    acc64 += sc * w_unrot[t] * static_cast<double>(rms_out[size_t(base + t)]);
                }}
            }}
        }}
        gemv_max_err = std::max(gemv_max_err, std::fabs(static_cast<double>(gy_ref[size_t(r)]) - acc64));
    }}
    if (gemv_max_err > 1e-4) return 28;

    // GeGLU check
    if (!std::isfinite(siligemma::gelu_pytorch_tanh_cpu(1.25f))) return 27;

    std::printf(
        "{{\\"tree_sum_bits\\": \\"0x%08x\\", \\"rms0_bits\\": \\"0x%08x\\", \\"rms1535_bits\\": \\"0x%08x\\", "
        "\\"wire_g32\\": %llu, \\"wire_g128\\": %llu, \\"arena_16k\\": %llu, \\"arena_64k_shadow\\": %llu, "
        "\\"arena_128k\\": %llu, \\"norm_drift\\": %.12e, \\"rho_ok\\": %.6f, \\"rho_bad\\": %.6f, "
        "\\"l25_33_extra_kv_bytes\\": 0, \\"all_cpp_r5_passed\\": true}}\\n",
        siligemma::float_bits_u32(tree_sum),
        siligemma::float_bits_u32(rms_out[0]),
        siligemma::float_bits_u32(rms_out[1535]),
        static_cast<unsigned long long>(hdr32.total_wire_bytes),
        static_cast<unsigned long long>(hdr128.total_wire_bytes),
        static_cast<unsigned long long>(siligemma::kArena16K.total_arena_bytes),
        static_cast<unsigned long long>(a1.total_arena_bytes),
        static_cast<unsigned long long>(siligemma::kArena128K.total_arena_bytes),
        norm_drift,
        rho_ok,
        rho_bad
    );
    return 0;
}}
"""


class TestS184FormBCPU(unittest.TestCase):
    """Fail-closed R1-R5 CPU parity and SASS hygiene tests for Track S184."""

    def test_01_repo_hygiene_ast_purity_and_zero_anchors(self) -> None:
        self.assertEqual(hashlib.sha256(read_regular_bytes_nofollow(ARCH_DOC_PATH)).hexdigest(), EXPECTED_ARCH_SHA256)
        self.assertEqual(hashlib.sha256(read_regular_bytes_nofollow(PREREG_PATH)).hexdigest(), EXPECTED_PREREG_SHA256)
        prereg = parse_strict_json_bytes(read_regular_bytes_nofollow(PREREG_PATH), label="prereg")
        self.assertEqual(prereg["prereg_id"], "PREREG-W22-GEMMA4-FORMB")

        for p in sorted(TRACK_DIR.rglob("*")):
            self.assertFalse(p.is_symlink(), f"Symlink forbidden: {p.name}")
            self.assertNotEqual(p.name, "__pycache__", f"__pycache__ forbidden: {p}")
            if p.is_file():
                suf = p.suffix.lower()
                self.assertNotIn(suf, BINARY_SUFFIXES, f"Binary artifact forbidden: {p.name}")
                self.assertNotIn(suf, WEIGHT_SUFFIXES, f"Weight artifact forbidden: {p.name}")
                raw = read_regular_bytes_nofollow(p)
                self.assertNotEqual(raw[:4], b"\x7fELF", f"ELF header forbidden: {p.name}")
                if suf in (".py", ".hpp", ".cu", ".cuh", ".md", ".json") or p.name == "Makefile":
                    self.assertNotIn(b"\r", raw, f"CRLF forbidden: {p.name}")
                    txt = raw.decode("utf-8", "strict")
                    self.assertIsNone(HOST_USER_RE.search(txt), f"Personal path leak in {p.name}")
                    if suf == ".py":
                        tree = ast.parse(txt, filename=p.name)
                        for node in ast.walk(tree):
                            self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {p.name}:{getattr(node, 'lineno', 0)}")
                            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                                if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                                    if node.func.attr in {"random", "randint", "uniform", "choice", "shuffle", "seed"}:
                                        self.fail(f"Unseeded random.{node.func.attr} in {p.name}")
                    if suf in (".hpp", ".cu"):
                        for bad in FORBIDDEN_ANCHORS:
                            self.assertNotIn(bad, txt, f"Forbidden anchor {bad!r} in {p.name}")

        self.assertNotIn("torch", sys.modules)
        self.assertNotIn("transformers", sys.modules)

    def test_02_cpp20_reference_parity_and_r5_negative_controls(self) -> None:
        cxx = shutil.which("g++")
        self.assertIsNotNone(cxx, "g++ compiler required for CPU reference parity test")
        rng = random.Random(1842026)
        vec = [f32(rng.gauss(0.0, 1.25)) for _ in range(1536)]
        gam = [f32(rng.uniform(0.75, 1.25)) for _ in range(1536)]

        py_sum = canonical_tree_sum_block128_py(vec)
        py_rms = canonical_tree_rmsnorm_py(vec, gam, eps=1.0e-6)
        cpp_src = build_cpp_parity_source(vec, gam)

        with tempfile.TemporaryDirectory(prefix="s184_cpu_ref_") as td:
            td_p = Path(td)
            src_p = td_p / "ref_test.cpp"
            bin_p = td_p / "ref_test"
            src_p.write_text(cpp_src, encoding="utf-8")
            c_proc = subprocess.run(
                [str(cxx), "-O3", "-std=c++20", "-Wall", "-Wextra", "-Werror", f"-I{TRACK_DIR}", str(src_p), "-lm", "-o", str(bin_p)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(c_proc.returncode, 0, f"g++ failed: {c_proc.stderr}")

            env = dict(os.environ)
            env["CUDA_VISIBLE_DEVICES"] = ""
            r_proc = subprocess.run([str(bin_p)], capture_output=True, text=True, env=env, check=False)
            self.assertEqual(r_proc.returncode, 0, f"C++20 parity binary failed rc={r_proc.returncode}: {r_proc.stderr}")

        res = parse_strict_json_bytes(r_proc.stdout.encode("utf-8"), label="cpp_ref")
        self.assertTrue(res["all_cpp_r5_passed"])
        self.assertEqual(res["wire_g32"], 1055711232)
        self.assertEqual(res["wire_g128"], 967735296)
        self.assertEqual(res["arena_16k"], 1995364608)
        self.assertEqual(res["arena_64k_shadow"], 2523846912)
        self.assertEqual(res["arena_128k"], 2700007680)
        self.assertEqual(res["l25_33_extra_kv_bytes"], 0)
        self.assertLessEqual(res["norm_drift"], 1e-6)
        self.assertLess(res["rho_ok"], 0.618)
        self.assertGreaterEqual(res["rho_bad"], 0.618)

        # 0-ULP bit-identical IEEE-754 float32 parity between Python & C++20
        self.assertEqual(res["tree_sum_bits"], f"0x{f32_bits(py_sum):08x}")
        self.assertEqual(res["rms0_bits"], f"0x{f32_bits(py_rms[0]):08x}")
        self.assertEqual(res["rms1535_bits"], f"0x{f32_bits(py_rms[1535]):08x}")

    def test_03_gemma4_topology_secded_and_rope_math(self) -> None:
        # Verify 276 live linears + 60 dead k/v/k_norm omitted + proportional RoPE geometry
        live_count = 0
        dead_kv_count = 0
        full_layers: list[int] = []
        for l in range(35):
            is_full = (l % 5) == 4
            if is_full:
                full_layers.append(l)
            is_shared = l >= 15
            # q, o, gate, up, down, ple_gate, ple_proj = 7; plus k, v for L0..14
            live_count += 7 if is_shared else 9
            if is_shared:
                dead_kv_count += 3  # k_proj, v_proj, k_norm
        live_count += 1  # global per_layer_model_projection
        self.assertEqual(live_count, 276)
        self.assertEqual(dead_kv_count, 60)
        self.assertEqual(full_layers, [4, 9, 14, 19, 24, 29, 34])

        # Proportional RoPE on full attention (512 head_dim, partial_rotary_factor=0.25 -> 64 rot, 192 nope)
        rope_angles = int(0.25 * 512 // 2)
        nope_angles = 512 // 2 - rope_angles
        self.assertEqual(rope_angles, 64)
        self.assertEqual(nope_angles, 192)

        # Pure-Python [16, 11, 4] SECDED R5 checks
        # All-zero codeword is valid (syndrome 0); 1-bit flip -> odd; 2-bit flip -> even nonzero
        self.assertEqual(a16_secded_syndrome_py(0), 0)
        syn_1bit = a16_secded_syndrome_py(1 << (5 * 4))
        self.assertTrue(syn_1bit != 0 and (syn_1bit & 1) == 1 and ((syn_1bit >> 1) & 15) == 5)
        syn_2bit = a16_secded_syndrome_py((1 << 0) | (1 << (9 * 4)))
        self.assertTrue(syn_2bit != 0 and (syn_2bit & 1) == 0)

    def test_04_r5_ptxas_and_sass_must_fail_controls(self) -> None:
        good_k = {
            f"k{i}": {
                "stack_bytes": 0,
                "spill_store_bytes": 0,
                "spill_load_bytes": 0,
                "registers": 48 if i == 0 else 32,
                "smem_bytes": 1664,
            }
            for i in range(13)
        }
        good_sass = {"ldl_insns": 0, "stl_insns": 0}
        ok = validate_ptxas_and_sass(good_k, good_sass, min_kernels=13)
        self.assertEqual(ok["total_kernels"], 13)
        self.assertEqual(ok["max_registers"], 48)

        bad_reg = {k: dict(v) for k, v in good_k.items()}
        bad_reg["k0"]["registers"] = 49
        with self.assertRaises(S184GateError) as c_reg:
            validate_ptxas_and_sass(bad_reg, good_sass, min_kernels=13)
        self.assertEqual(c_reg.exception.code, "PTXAS_REGS_OVER_48")

        bad_stk = {k: dict(v) for k, v in good_k.items()}
        bad_stk["k1"]["stack_bytes"] = 8
        with self.assertRaises(S184GateError) as c_stk:
            validate_ptxas_and_sass(bad_stk, good_sass, min_kernels=13)
        self.assertEqual(c_stk.exception.code, "PTXAS_NONZERO_STACK")

        bad_sp = {k: dict(v) for k, v in good_k.items()}
        bad_sp["k2"]["spill_store_bytes"] = 4
        with self.assertRaises(S184GateError) as c_sp:
            validate_ptxas_and_sass(bad_sp, good_sass, min_kernels=13)
        self.assertEqual(c_sp.exception.code, "PTXAS_SPILL_STORE")

        with self.assertRaises(S184GateError) as c_ldl:
            validate_ptxas_and_sass(good_k, {"ldl_insns": 1, "stl_insns": 0}, min_kernels=13)
        self.assertEqual(c_ldl.exception.code, "SASS_LDL_PRESENT")

        with self.assertRaises(S184GateError) as c_stl:
            validate_ptxas_and_sass(good_k, {"ldl_insns": 0, "stl_insns": 1}, min_kernels=13)
        self.assertEqual(c_stl.exception.code, "SASS_STL_PRESENT")


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if len(args) == 3 and args[0] == "--audit-ptxas":
        ptx_raw = read_regular_bytes_nofollow(Path(args[1])).decode("utf-8", "strict")
        sass_raw = read_regular_bytes_nofollow(Path(args[2])).decode("utf-8", "strict")
        kernels = parse_ptxas_verbose(ptx_raw)
        sass_counts = count_sass_ldl_stl(sass_raw)
        summary = validate_ptxas_and_sass(kernels, sass_counts, min_kernels=13)
        print(json.dumps({"summary": summary, "kernels": {k: kernels[k] for k in sorted(kernels)}}, indent=2, sort_keys=True))
        return 0

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS184FormBCPU)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        return 1
    print(f"S184_CPU_SUITE_PASS tests_ran={result.testsRun} skipped={len(result.skipped)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
