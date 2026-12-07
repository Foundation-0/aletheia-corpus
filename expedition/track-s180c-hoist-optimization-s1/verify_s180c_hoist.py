#!/usr/bin/env python3
"""Track S180c (EXP-Q74e): Live RTX 3080 sm_86 Runner & R1-R5 Verifier.

Zero bare asserts, zero unseeded RNG, LF-only, deterministic across
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import argparse
import ast
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

try:
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer
    from transformers.masking_utils import create_causal_mask

    _HAS_TORCH = True
except ModuleNotFoundError:
    torch = None  # type: ignore[assignment]
    AutoModelForCausalLM = None  # type: ignore[assignment]
    AutoTokenizer = None  # type: ignore[assignment]
    create_causal_mask = None  # type: ignore[assignment]
    _HAS_TORCH = False


SCHEMA_VERDICT = "aletheia.s180c.stage1_verdict.v1"
SCHEMA_PTXAS = "silinative.s180c.ptxas_zero_spill_receipt.v1"
ENERGY_POLICY = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
PREREG_PATH = TRACK_DIR.joinpath("PREREG_W22_HOIST_OPT.json")
CU_PATH = TRACK_DIR.joinpath("s180c_hoist_bench.cu")
VERDICT_PATH = TRACK_DIR.joinpath("STAGE1_VERDICT.json")
TMP_BIN_PATH = Path("/tmp/s180c_bench")

MAX_STACK_BYTES = 0
MAX_SPILL_STORE_BYTES = 0
MAX_SPILL_LOAD_BYTES = 0
MAX_SMEM_BYTES = 20480
MAX_HOISTED_A16_REGS = 48
EXPECTED_KERNEL_COUNT = 25

_BINARY_SUFFIXES: frozenset[str] = frozenset((".o", ".so", ".a", ".out", ".exe", ".bin", ".ptx", ".cubin", ".fatbin"))
_WEIGHT_SUFFIXES: frozenset[str] = frozenset((".safetensors", ".pt", ".pth", ".ckpt", ".gguf"))


class S180cGateError(ValueError):
    """Fail-closed typed error for Track S180c verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S180cGateError(code, message)


def is_exact_int(v: Any) -> bool:
    return type(v) is int


def is_finite_number(v: Any) -> bool:
    if type(v) is int:
        return True
    if type(v) is float:
        return math.isfinite(v)
    return False


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_regular_bytes_nofollow(path: Path, max_bytes: int = 16 * 1024 * 1024) -> bytes:
    try:
        st = os.lstat(path)
    except OSError as exc:
        raise S180cGateError("FILE_MISSING", f"{path.name}: {exc}") from exc
    require_ok(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", f"symlink forbidden: {path.name}")
    require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not regular file: {path.name}")
    require_ok(st.st_nlink == 1, "HARDLINK_FORBIDDEN", f"hardlink forbidden: {path.name}")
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
        raise S180cGateError("JSON_NONFINITE", f"{label}: non-finite token {tok!r}")

    def finite_float(tok: str) -> float:
        val = float(tok)
        require_ok(math.isfinite(val), "JSON_NONFINITE_FLOAT", f"{label}: non-finite float {tok!r}")
        return val

    try:
        obj = json.loads(
            text,
            object_pairs_hook=no_dup_pairs,
            parse_constant=reject_const,
            parse_float=finite_float,
        )
    except S180cGateError:
        raise
    except (ValueError, UnicodeDecodeError, RecursionError) as exc:
        raise S180cGateError("JSON_PARSE_ERR", f"{label}: {exc}") from exc
    require_ok(isinstance(obj, dict), "JSON_ROOT_NOT_DICT", f"{label}: root must be object")
    return obj


# ----------------------------------------------------------------------------
# Static Purity, Hygiene & CUDA Source Verification
# ----------------------------------------------------------------------------


def verify_python_ast_no_assert_no_unseeded(py_path: Path) -> dict[str, int]:
    raw = read_regular_bytes_nofollow(py_path)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{py_path.name}: CRLF forbidden")
    src = raw.decode("utf-8", "strict")
    tree = ast.parse(src, filename=py_path.name)
    bare_asserts = 0
    unseeded_rng = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                if node.func.attr in {"random", "randint", "uniform", "choice", "shuffle", "seed"}:
                    unseeded_rng += 1
    require_ok(bare_asserts == 0, "BARE_ASSERT_FORBIDDEN", f"{py_path.name}: {bare_asserts} bare asserts")
    require_ok(unseeded_rng == 0, "UNSEEDED_RNG_FORBIDDEN", f"{py_path.name}: {unseeded_rng} unseeded RNG")
    return {"bare_asserts": bare_asserts, "unseeded_rng": unseeded_rng}


def check_clean_dir_hygiene(target_dir: Path) -> dict[str, int]:
    require_ok(target_dir.is_dir() and not target_dir.is_symlink(), "DIR_INVALID", f"invalid dir: {target_dir.name}")
    elf_count = 0
    weight_count = 0
    pycache_count = 0
    symlink_count = 0
    for root, dirs, files in os.walk(target_dir, followlinks=False):
        if "__pycache__" in dirs:
            pycache_count += 1
        for d in dirs:
            if Path(root).joinpath(d).is_symlink():
                symlink_count += 1
        for fn in files:
            fp = Path(root).joinpath(fn)
            if fp.is_symlink():
                symlink_count += 1
                continue
            suf = fp.suffix.lower()
            if suf in _BINARY_SUFFIXES:
                elf_count += 1
            if suf in _WEIGHT_SUFFIXES:
                weight_count += 1
            raw_head = read_regular_bytes_nofollow(fp, max_bytes=32 * 1024 * 1024)[:4]
            if raw_head == b"\x7fELF":
                elf_count += 1
    require_ok(elf_count == 0, "ELF_PRESENT", f"found {elf_count} ELF/binary files")
    require_ok(weight_count == 0, "WEIGHTS_PRESENT", f"found {weight_count} weight files")
    require_ok(pycache_count == 0, "PYCACHE_PRESENT", f"found {pycache_count} __pycache__ dirs")
    require_ok(symlink_count == 0, "SYMLINK_PRESENT", f"found {symlink_count} symlinks")
    return {
        "elf_count": elf_count,
        "weight_count": weight_count,
        "pycache_count": pycache_count,
        "symlink_count": symlink_count,
    }


def verify_cuda_bench_static_invariants(cu_path: Path) -> dict[str, Any]:
    raw = read_regular_bytes_nofollow(cu_path)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{cu_path.name}: CRLF forbidden")
    text = raw.decode("utf-8", "strict")
    for forbidden_py in ("Python.h", "torch/torch.h", "pybind11", "c10/"):
        require_ok(forbidden_py not in text, "PYTHON_TORCH_FORBIDDEN", f"found forbidden include {forbidden_py!r}")
    require_ok(
        '#include "../track-s180-silinative-holosphere-s1/silinative_a16_lora4_sm86.cu"' in text,
        "S180_INCLUDE_MISSING",
        "must directly include unmodified S180 kernel source",
    )
    require_ok(
        '#include "../track-s159-holosphere-v4-15m-flagship/s159_monarch2_head_launcher_sm86.cu"' in text,
        "S159_INCLUDE_MISSING",
        "must directly include unmodified S159 Monarch-2 head source",
    )
    require_ok(
        "__constant__ float c_wb_inv_256b[64];" in text,
        "WB_256B_CONST_MISSING",
        "missing 256 B constant buffer c_wb_inv_256b[64]",
    )
    require_ok(
        "silinative_a16_h4_hoisted_u4_fp32_gemv_sm86" in text,
        "HOISTED_A16_MISSING",
        "missing hoisted u[4] A_16 FP32 kernel",
    )
    return {
        "cu_sha256": sha256_bytes(raw),
        "zero_python_pytorch_verified": True,
        "direct_s180_s159_include_verified": True,
        "wb_256b_const_verified": True,
    }


def verify_pinned_anchors() -> dict[str, Any]:
    prereg_raw = read_regular_bytes_nofollow(PREREG_PATH)
    prereg = parse_strict_json_bytes(prereg_raw, label=PREREG_PATH.name)
    require_ok(prereg.get("prereg_id") == "PREREG-W22-HOIST-OPT", "BAD_PREREG_ID", "unexpected prereg_id")
    anchors = prereg.get("pinned_anchors_sha256", {})
    require_ok(isinstance(anchors, dict) and len(anchors) >= 5, "BAD_ANCHORS", "missing pinned_anchors_sha256")
    verified = 0
    for key, entry in anchors.items():
        require_ok(isinstance(entry, dict), "BAD_ANCHOR_ENTRY", f"bad anchor {key}")
        rel = entry.get("path")
        exp_sha = entry.get("sha256")
        require_ok(isinstance(rel, str) and isinstance(exp_sha, str), "BAD_ANCHOR_FIELDS", f"bad anchor fields {key}")
        fpath = EXPEDITION_DIR.joinpath(rel)
        actual_sha = sha256_bytes(read_regular_bytes_nofollow(fpath, max_bytes=32 * 1024 * 1024))
        require_ok(actual_sha == exp_sha, "ANCHOR_SHA_MISMATCH", f"{rel}: expected {exp_sha}, got {actual_sha}")
        verified += 1
    return {
        "prereg": prereg,
        "prereg_id": prereg["prereg_id"],
        "prereg_sha256": sha256_bytes(prereg_raw),
        "verified_anchor_files": verified,
    }


# ----------------------------------------------------------------------------
# nvcc Compile + ptxas + cuobjdump SASS Gate
# ----------------------------------------------------------------------------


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
    expected_kernels: int = EXPECTED_KERNEL_COUNT,
) -> dict[str, Any]:
    require_ok(len(kernels) == expected_kernels, "PTXAS_KERNEL_COUNT", f"expected {expected_kernels} kernels, got {len(kernels)}")
    hoisted_fp32_regs = -1
    hoisted_dp4a_regs = -1
    for kname, stats in kernels.items():
        require_ok(stats["stack_bytes"] == MAX_STACK_BYTES, "PTXAS_NONZERO_STACK", f"{kname}: stack={stats['stack_bytes']}")
        require_ok(stats["spill_store_bytes"] == MAX_SPILL_STORE_BYTES, "PTXAS_SPILL_STORE", f"{kname}: spill_st={stats['spill_store_bytes']}")
        require_ok(stats["spill_load_bytes"] == MAX_SPILL_LOAD_BYTES, "PTXAS_SPILL_LOAD", f"{kname}: spill_ld={stats['spill_load_bytes']}")
        require_ok(0 < stats["registers"] <= 255, "PTXAS_BAD_REGS", f"{kname}: regs={stats['registers']}")
        require_ok(0 <= stats["smem_bytes"] <= MAX_SMEM_BYTES, "PTXAS_SMEM_OVERFLOW", f"{kname}: smem={stats['smem_bytes']} > {MAX_SMEM_BYTES}")
        if "hoisted_u4_fp32_gemv_sm86" in kname:
            hoisted_fp32_regs = stats["registers"]
        if "hoisted_u4_dp4a_gemv_sm86" in kname:
            hoisted_dp4a_regs = stats["registers"]
    require_ok(0 < hoisted_fp32_regs <= MAX_HOISTED_A16_REGS, "PTXAS_HOISTED_REGS", f"hoisted fp32 regs={hoisted_fp32_regs} > {MAX_HOISTED_A16_REGS}")
    require_ok(sass_counts.get("ldl_insns", -1) == 0, "SASS_LDL_PRESENT", f"ldl={sass_counts.get('ldl_insns')}")
    require_ok(sass_counts.get("stl_insns", -1) == 0, "SASS_STL_PRESENT", f"stl={sass_counts.get('stl_insns')}")
    return {
        "total_kernels": len(kernels),
        "zero_spill_kernels": len(kernels),
        "hoisted_a16_fp32_registers": hoisted_fp32_regs,
        "hoisted_a16_dp4a_registers": hoisted_dp4a_regs,
        "max_stack_bytes": max(s["stack_bytes"] for s in kernels.values()),
        "max_spill_store_bytes": max(s["spill_store_bytes"] for s in kernels.values()),
        "max_spill_load_bytes": max(s["spill_load_bytes"] for s in kernels.values()),
        "max_smem_bytes": max(s["smem_bytes"] for s in kernels.values()),
        "max_registers": max(s["registers"] for s in kernels.values()),
        "ldl_insns": sass_counts["ldl_insns"],
        "stl_insns": sass_counts["stl_insns"],
    }


def run_nvcc_compile_and_optional_gpu(cu_path: Path, *, run_gpu: bool) -> tuple[dict[str, Any], dict[str, Any] | None]:
    nvcc_bin = shutil.which("nvcc") or "/opt/cuda/bin/nvcc"
    cuobj_bin = shutil.which("cuobjdump") or "/opt/cuda/bin/cuobjdump"
    require_ok(Path(nvcc_bin).is_file(), "NVCC_NOT_FOUND", "nvcc compiler not found")
    require_ok(Path(cuobj_bin).is_file(), "CUOBJDUMP_NOT_FOUND", "cuobjdump not found")

    ver_proc = subprocess.run([nvcc_bin, "--version"], capture_output=True, text=True, check=False)
    require_ok(ver_proc.returncode == 0, "NVCC_VERSION_FAIL", ver_proc.stderr)
    nvcc_ver_line = [ln.strip() for ln in ver_proc.stdout.splitlines() if "Cuda compilation tools" in ln]
    nvcc_version = nvcc_ver_line[0] if nvcc_ver_line else "unknown"

    gpu_bench_res: dict[str, Any] | None = None
    out_bin = TMP_BIN_PATH if run_gpu else None
    with tempfile.TemporaryDirectory(prefix="s180c_ptxas_") as tmpdir:
        bin_path = out_bin if out_bin is not None else Path(tmpdir).joinpath("s180c_bench_tmp")
        json_out = Path(tmpdir).joinpath("s180c_gpu_out.json")
        try:
            cmd = [
                nvcc_bin,
                "-O3",
                "-std=c++20",
                "-arch=sm_86",
                "--ptxas-options=-v",
                "--Werror",
                "all-warnings",
                "-Xcompiler",
                "-Wall,-Wextra,-Werror",
                str(cu_path),
                "-o",
                str(bin_path),
            ]
            c_proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            require_ok(c_proc.returncode == 0, "NVCC_COMPILE_FAIL", f"nvcc failed: {c_proc.stderr[-1200:]}")
            require_ok(bin_path.is_file(), "NVCC_BIN_MISSING", "compiled binary missing")

            s_proc = subprocess.run([cuobj_bin, "--dump-sass", str(bin_path)], capture_output=True, text=True, check=False)
            require_ok(s_proc.returncode == 0, "CUOBJDUMP_FAIL", f"cuobjdump failed: {s_proc.stderr}")
            require_ok(len(s_proc.stdout) > 2000, "CUOBJDUMP_EMPTY", "unexpected empty SASS disassembly")

            if run_gpu:
                r_proc = subprocess.run(
                    [str(bin_path), "--json-out", str(json_out)],
                    capture_output=True,
                    text=True,
                    timeout=300,
                    check=False,
                )
                require_ok(r_proc.returncode == 0, "GPU_BENCH_FAIL", f"gpu bench failed: {r_proc.stderr[-1000:]}")
                gpu_bench_res = parse_strict_json_bytes(read_regular_bytes_nofollow(json_out), label=json_out.name)
        finally:
            if bin_path.exists():
                bin_path.unlink()

    kernels = parse_ptxas_verbose(c_proc.stderr)
    sass_counts = count_sass_ldl_stl(s_proc.stdout)
    summary = validate_ptxas_and_sass(kernels, sass_counts)
    ordered_kernels = {k: kernels[k] for k in sorted(kernels)}
    ptx_receipt = {
        "schema": SCHEMA_PTXAS,
        "arch": "sm_86",
        "nvcc_version": nvcc_version,
        "compile_flags": "-O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror",
        "cu_filename": cu_path.name,
        "cu_sha256": sha256_bytes(read_regular_bytes_nofollow(cu_path)),
        "kernels": ordered_kernels,
        "summary": summary,
        "energy_power_status": ENERGY_POLICY,
    }
    return ptx_receipt, gpu_bench_res


# ----------------------------------------------------------------------------
# Real Qwen2.5-1.5B-Siliquant-A16-BlockH4 Live L0..L9 Frozen-Prefix Hoist (KG-H3)
# ----------------------------------------------------------------------------


def run_real_qwen15b_prefix_hoist_benchmark() -> dict[str, Any]:
    """Verify exact <= 1e-5 parity & >= 1.35x rollout speedup on real 28/28L Qwen2.5-1.5B-Siliquant."""
    require_ok(_HAS_TORCH and torch is not None and torch.cuda.is_available(), "TORCH_CUDA_REQUIRED", "CUDA PyTorch required for real Qwen2.5-1.5B KG-H3 check")

    home_dir = Path.home()
    hf_rel_dir = Path(os.environ.get("ALETHEIA_HF_RELEASES", str(home_dir.joinpath("hf-releases"))))
    model_dir = hf_rel_dir.joinpath("Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw")
    require_ok(model_dir.is_dir(), "QWEN15B_DIR_MISSING", "Qwen2.5-1.5B-Siliquant release directory not found")

    device = torch.device("cuda:0")
    torch.cuda.set_device(device)
    _init_buf = torch.zeros((1,), device=device)
    del _init_buf
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(device)

    tokenizer = AutoTokenizer.from_pretrained(str(model_dir), trust_remote_code=True, local_files_only=True)
    model = (
        AutoModelForCausalLM.from_pretrained(
            str(model_dir),
            trust_remote_code=True,
            local_files_only=True,
            dtype=torch.bfloat16,
        )
        .to(device)
        .eval()
    )
    for p in model.parameters():
        p.requires_grad_(False)

    pre_syn = model.verify_all_syndromes()
    require_ok(int(pre_syn["total_syndrome_errors"]) == 0, "QWEN_SECDED_PRE", f"pre syndromes={pre_syn}")

    mod_map = dict(model.named_modules())
    for idx_m, (name, mod) in enumerate(mod_map.items()):
        if name.startswith("model.layers.") and type(mod).__name__ == "SiliquantLinear" and getattr(mod, "cache_dequantized", False):
            with torch.no_grad():
                mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                mod._cached_key = (device, torch.bfloat16)
            if (idx_m + 1) % 28 == 0:
                torch.cuda.empty_cache()
    torch.cuda.empty_cache()

    # Build deterministic B=16, seq=96 prompt+solution batch
    pr_rng = random.Random(20261127)
    prompts: list[str] = []
    for _ in range(16):
        a = pr_rng.randint(2, 12)
        b = pr_rng.randint(2, 12)
        c = pr_rng.randint(1, 9)
        prompts.append(
            "Reach the target using each number at most once with +, -, *.\n"
            f"Numbers: [{a}, {b}, {c}], Target: {a * b - c} -> {a} * {b} - {c}"
        )
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id
    enc = tokenizer(prompts, return_tensors="pt", padding="max_length", max_length=96, truncation=True)
    input_ids = enc["input_ids"].to(device)
    attn_mask = enc["attention_mask"].to(device)

    # Active mid-stack LoRA-ES targets: layers 10..23 q/k/v/o (56 projections)
    mid_names: list[str] = []
    for lid in range(10, 24):
        for proj in ("q_proj", "k_proj", "v_proj", "o_proj"):
            mid_names.append(f"model.layers.{lid}.self_attn.{proj}")
    require_ok(len(mid_names) == 56, "MID_NAME_LEN", "expected 56 mid-stack projections")

    gen = torch.Generator(device=device)
    gen.manual_seed(20261127)
    rank = 4
    n_pairs = 8
    n_2p = 2 * n_pairs
    sigma = 0.01

    a_pert: dict[str, Any] = {}
    b_pert: dict[str, Any] = {}
    for lname in mid_names:
        mod = mod_map[lname]
        out_f = int(mod.out_features)
        in_f = int(mod.in_features)
        # [P, in_f, r] and [P, r, out_f] in BF16 for zero-alloc hook eval
        a_pert[lname] = (torch.randn((n_pairs, in_f, rank), generator=gen, device=device, dtype=torch.float32) * (1.0 / math.sqrt(float(in_f)))).to(torch.bfloat16)
        b_pert[lname] = (torch.randn((n_pairs, rank, out_f), generator=gen, device=device, dtype=torch.float32) * (1.0 / math.sqrt(float(rank)))).to(torch.bfloat16)

    hook_state: dict[str, Any] = {"p_idx": 0, "sign": 1.0}
    handles: list[Any] = []
    for lname in mid_names:
        ap = a_pert[lname]
        bp = b_pert[lname]

        def _make_hook(a_mat: Any, b_mat: Any) -> Any:
            def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
                pi = hook_state["p_idx"]
                sc = hook_state["sign"] * sigma
                x = inp[0]
                delta = (x @ a_mat[pi]) @ b_mat[pi]
                return out.add_(delta, alpha=sc)

            return _hook

        handles.append(mod_map[lname].register_forward_hook(_make_hook(ap, bp)))

    qwen_model = model.model
    cfg = qwen_model.config
    gather_pos = torch.full((16,), 95, device=device, dtype=torch.long)
    batch_idx = torch.arange(16, device=device, dtype=torch.long)

    def _run_unhoisted_2p(collect_hs: bool = False) -> list[Any]:
        outs: list[Any] = []
        with torch.no_grad():
            for pi in range(n_pairs):
                hook_state["p_idx"] = pi
                for sign_v in (1.0, -1.0):
                    hook_state["sign"] = sign_v
                    hs = qwen_model(input_ids=input_ids, attention_mask=attn_mask, use_cache=False).last_hidden_state
                    h_last = hs[batch_idx, gather_pos, :]
                    logits = model.lm_head(h_last).float()
                    if collect_hs:
                        outs.append(logits.detach())
                    else:
                        outs.append(float(logits.sum().item()))
        return outs

    def _run_hoisted_2p(collect_hs: bool = False) -> list[Any]:
        outs: list[Any] = []
        with torch.no_grad():
            # Hoist frozen L0..L9 prefix ONCE per batch!
            emb = qwen_model.embed_tokens(input_ids)
            pos_ids = torch.arange(emb.shape[1], device=device).unsqueeze(0)
            causal_mask = create_causal_mask(
                config=cfg,
                inputs_embeds=emb,
                attention_mask=attn_mask,
                cache=None,
                position_ids=pos_ids,
            )
            pos_emb = qwen_model.rotary_emb(emb, pos_ids)
            h_pref = emb
            for li in range(0, 10):
                h_pref = qwen_model.layers[li](
                    h_pref,
                    attention_mask=causal_mask,
                    position_embeddings=pos_emb,
                    position_ids=pos_ids,
                    cache=None,
                    use_cache=False,
                )

            # Reuse exact frozen L0..L9 activation across all 2P = 16 antithetic perturbations
            for pi in range(n_pairs):
                hook_state["p_idx"] = pi
                for sign_v in (1.0, -1.0):
                    hook_state["sign"] = sign_v
                    hs = h_pref
                    for li in range(10, 28):
                        hs = qwen_model.layers[li](
                            hs,
                            attention_mask=causal_mask,
                            position_embeddings=pos_emb,
                            position_ids=pos_ids,
                            cache=None,
                            use_cache=False,
                        )
                    hs = qwen_model.norm(hs)
                    h_last = hs[batch_idx, gather_pos, :]
                    logits = model.lm_head(h_last).float()
                    if collect_hs:
                        outs.append(logits.detach())
                    else:
                        outs.append(float(logits.sum().item()))
        return outs

    try:
        # 1. Exact parity check across all 2P = 16 perturbations
        ref_logits = _run_unhoisted_2p(collect_hs=True)
        hoist_logits = _run_hoisted_2p(collect_hs=True)
        max_logit_diff = 0.0
        for r_l, h_l in zip(ref_logits, hoist_logits):
            diff = float((r_l - h_l).abs().max().item())
            if diff > max_logit_diff:
                max_logit_diff = diff
        del ref_logits, hoist_logits

        # 2. Warmup + AB/BA interleaved latency measurement
        _run_unhoisted_2p(collect_hs=False)
        _run_hoisted_2p(collect_hs=False)
        torch.cuda.synchronize(device)

        unhoist_s: list[float] = []
        hoist_s: list[float] = []
        for idx in range(4):
            order = ("unhoist", "hoist") if (idx % 2 == 0) else ("hoist", "unhoist")
            for arm in order:
                torch.cuda.synchronize(device)
                t0 = time.perf_counter()
                if arm == "unhoist":
                    _run_unhoisted_2p(collect_hs=False)
                else:
                    _run_hoisted_2p(collect_hs=False)
                torch.cuda.synchronize(device)
                dt = time.perf_counter() - t0
                if arm == "unhoist":
                    unhoist_s.append(dt)
                else:
                    hoist_s.append(dt)

        unhoist_s.sort()
        hoist_s.sort()
        med_u_ms = 500.0 * (unhoist_s[1] + unhoist_s[2])
        med_h_ms = 500.0 * (hoist_s[1] + hoist_s[2])
        speedup_x = med_u_ms / med_h_ms
        peak_vram_mib = float(max(torch.cuda.max_memory_allocated(device), torch.cuda.max_memory_reserved(device))) / 1048576.0
        post_syn = model.verify_all_syndromes()
        require_ok(int(post_syn["total_syndrome_errors"]) == 0, "QWEN_SECDED_POST", f"post syndromes={post_syn}")
    finally:
        for h in handles:
            h.remove()
        del model, qwen_model, a_pert, b_pert, input_ids, attn_mask, enc
        gc.collect()
        torch.cuda.empty_cache()

    return {
        "model_id": "Qwen2.5-1.5B-Siliquant-A16-BlockH4",
        "total_a16_blocks": int(pre_syn["total_a16_blocks"]),
        "total_secded_syndromes": 0,
        "batch_size": 16,
        "seq_len": 96,
        "frozen_prefix_layers": [0, 9],
        "active_midstack_layers": [10, 23],
        "n_perturbations_2p": n_2p,
        "max_logit_abs_err_across_2p": max_logit_diff,
        "unhoisted_2p_median_ms": med_u_ms,
        "hoisted_2p_median_ms": med_h_ms,
        "speedup_x": speedup_x,
        "peak_vram_mib": peak_vram_mib,
        "pass": (max_logit_diff <= 1.0e-5) and (speedup_x >= 1.35) and (peak_vram_mib < 6500.0),
    }


# ----------------------------------------------------------------------------
# Strict Kill-Gate Evaluation Against Locked Preregistration (R1-R5)
# ----------------------------------------------------------------------------


def compute_arena_layout_exact(n_layers: int, d_model: int, n_heads: int, d_ff: int, vocab_out: int) -> dict[str, int]:
    require_ok(all(is_exact_int(x) and x > 0 for x in (n_layers, d_model, n_heads, d_ff, vocab_out)), "BAD_DIMS", "positive ints required")

    def align256(n: int) -> int:
        return (n + 255) & (~255)

    sz_conv = 4 * d_model * 4
    sz_sfast = n_layers * n_heads * 1024 * 4
    sz_ustate = n_layers * n_heads * 32 * 4
    sz_kring = n_layers * n_heads * 256 * 4
    sz_vring = n_layers * n_heads * 256 * 4
    sz_state = sz_conv + sz_sfast + sz_ustate + sz_kring + sz_vring
    cursor = 0
    for b in (sz_conv, sz_sfast, sz_ustate, sz_kring, sz_vring, sz_state + 256):
        cursor += align256(b)
    for b in (d_model * 4, d_model * 4, d_model * 4, d_model * 4, 3 * n_heads * 4, d_model * 4, d_ff * 4, d_ff * 4, vocab_out * 4):
        cursor += align256(b)
    cursor += 4 * 256
    return {"total_slab_bytes": cursor, "state_snapshot_bytes": sz_state + 4}


def evaluate_gpu_results_against_prereg(
    prereg: dict[str, Any],
    gpu_res: dict[str, Any],
    ptxas_receipt: dict[str, Any],
) -> dict[str, Any]:
    require_ok(isinstance(gpu_res, dict) and gpu_res.get("schema") == "aletheia.s180c.gpu_bench.v1", "BAD_GPU_SCHEMA", "invalid gpu result schema")
    require_ok(gpu_res.get("energy_power_status") == ENERGY_POLICY, "BAD_ENERGY_POLICY", "energy policy mismatch")
    gates = prereg.get("gates")
    require_ok(isinstance(gates, dict), "MISSING_GATES", "prereg gates missing")

    # 1. KG-H1
    g1 = gates["KG-H1"]
    h1 = gpu_res.get("kg_h1")
    require_ok(isinstance(h1, dict), "MISSING_KG_H1", "missing kg_h1")
    ptx_sum = ptxas_receipt["summary"]
    require_ok(ptx_sum["max_stack_bytes"] == g1["ptxas_max_stack_bytes"], "H1_STACK_FAIL", "stack nonzero")
    require_ok(ptx_sum["max_spill_store_bytes"] == g1["ptxas_max_spill_store_bytes"], "H1_SPILL_ST_FAIL", "spill store nonzero")
    require_ok(ptx_sum["max_spill_load_bytes"] == g1["ptxas_max_spill_load_bytes"], "H1_SPILL_LD_FAIL", "spill load nonzero")
    require_ok(ptx_sum["max_smem_bytes"] <= g1["ptxas_max_smem_bytes"], "H1_SMEM_FAIL", "smem overflow")
    require_ok(ptx_sum["ldl_insns"] == g1["sass_max_ldl_insns"] and ptx_sum["stl_insns"] == g1["sass_max_stl_insns"], "H1_SASS_FAIL", "LDL/STL present")
    require_ok(0 < ptx_sum["hoisted_a16_fp32_registers"] <= g1["hoisted_a16_max_registers"], "H1_REGS_FAIL", "hoisted A_16 regs > 48")
    require_ok(h1.get("woodbury_constant_buffer_bytes") == g1["woodbury_constant_buffer_bytes"], "H1_CONST_SIZE", "constant buffer size mismatch")
    require_ok(h1.get("woodbury_random_vectors") == g1["woodbury_random_vectors"], "H1_WB_N", "woodbury random count mismatch")
    require_ok(is_finite_number(h1.get("woodbury_random_max_norm2_drift")) and h1["woodbury_random_max_norm2_drift"] < g1["g_align_2_max_norm2_drift"], "H1_WB_NORM", "woodbury norm2 drift >= 1e-5")
    require_ok(is_finite_number(h1.get("woodbury_random_max_fp64_err")) and h1["woodbury_random_max_fp64_err"] < g1["g_align_2_max_abs_err_vs_fp64"], "H1_WB_FP64", "woodbury fp64 err >= 1e-5")

    corners = h1.get("woodbury_corners")
    require_ok(isinstance(corners, list) and len(corners) == len(g1["woodbury_singular_corner_cases"]), "H1_CORNER_LEN", "woodbury corners missing")
    for cr in corners:
        require_ok(cr.get("pass") is True and cr.get("norm2_drift", 1.0) < g1["g_align_2_max_norm2_drift"] and cr.get("fp64_err", 1.0) < g1["g_align_2_max_abs_err_vs_fp64"], "H1_CORNER_FAIL", f"corner fail: {cr}")

    wb_bench = h1.get("woodbury_bench")
    require_ok(isinstance(wb_bench, list) and len(wb_bench) == len(g1["woodbury_dims"]), "H1_WB_DIMS", "woodbury dims mismatch")
    wb_overhead_ok = True
    for w in wb_bench:
        ov_single = w.get("graph_hoisted_overhead_frac")
        ov_b16 = w.get("graph_batch16_hoisted_overhead_frac")
        require_ok(is_finite_number(ov_single) and is_finite_number(ov_b16), "H1_WB_NONFINITE", "non-finite woodbury overhead")
        if ov_single > g1["max_woodbury_decode_overhead_frac"] or ov_b16 > g1["max_woodbury_decode_overhead_frac"]:
            wb_overhead_ok = False
    require_ok(wb_overhead_ok, "H1_WB_OVERHEAD", "hoisted Woodbury overhead > 25%")

    a16_shapes = h1.get("a16_shapes")
    require_ok(isinstance(a16_shapes, list) and len(a16_shapes) == len(g1["g_align_3_parity_shapes"]), "H1_SHAPE_COUNT", "parity shape count mismatch")
    for s in a16_shapes:
        require_ok(is_finite_number(s.get("hoisted_fp32_max_err")) and s["hoisted_fp32_max_err"] < g1["g_align_3_max_abs_err_vs_fp64"], "H1_FP32_ERR", f"fp32 err fail: {s}")
    kg_h1_verdict = "PROMOTE_TO_STAGE2"

    # 2. KG-H2
    g2 = gates["KG-H2"]
    h2 = gpu_res.get("kg_h2")
    require_ok(isinstance(h2, dict), "MISSING_KG_H2", "missing kg_h2")
    arena_exact = compute_arena_layout_exact(
        g2["model_shape"]["n_layers"],
        g2["model_shape"]["d_model"],
        g2["model_shape"]["n_heads"],
        g2["model_shape"]["d_ff"],
        g2["model_shape"]["vocab_out"],
    )
    require_ok(arena_exact["total_slab_bytes"] == g2["expected_arena_slab_bytes"], "H2_ARENA_FORMULA", "arena formula mismatch")
    require_ok(h2.get("arena_slab_bytes") == g2["expected_arena_slab_bytes"], "H2_ARENA_BYTES", "arena slab mismatch")
    require_ok(h2.get("state_snapshot_bytes") == g2["expected_state_snapshot_bytes"], "H2_SNAP_BYTES", "snapshot bytes mismatch")
    require_ok(h2.get("host_heap_delta_bytes") == g2["max_decode_loop_malloc_bytes"], "H2_HOST_MALLOC", "host heap grew in decode loop")
    require_ok(h2.get("device_free_vram_delta_bytes") == g2["max_decode_loop_cuda_malloc_bytes"], "H2_DEV_MALLOC", "device VRAM grew in decode loop")
    require_ok(is_finite_number(h2.get("boot_contract_median_ms")) and h2["boot_contract_median_ms"] < g2["max_boot_contract_latency_ms"], "H2_BOOT_SLOW", "boot latency >= 1.0 ms")
    require_ok(h2.get("decode_clean_sec") == 0 and h2.get("decode_clean_ded") == 0, "H2_DECODE_SECDED", "clean decode triggered SECDED")
    require_ok(h2.get("plc_checks_ok") is True, "H2_PLC_FAIL", "PLC live DED check failed")
    require_ok(is_finite_number(h2.get("decode_6l_tok_per_s")) and h2["decode_6l_tok_per_s"] >= g2["min_decode_tok_per_s"], "H2_TOKS_SLOW", "6L throughput < 1800 tok/s")
    require_ok(is_finite_number(h2.get("decode_6l_median_ms")) and h2["decode_6l_median_ms"] < g2["max_decode_median_ms"], "H2_LAT_SLOW", "6L latency >= 0.56 ms/tok")
    kg_h2_verdict = "PROMOTE_TO_STAGE2"

    # 3. KG-H3
    g3 = gates["KG-H3"]
    h3_cuda = gpu_res.get("kg_h3_cuda")
    require_ok(isinstance(h3_cuda, dict), "MISSING_KG_H3_CUDA", "missing kg_h3_cuda")
    require_ok(h3_cuda.get("n_perturbations_2p") == g3["n_perturbations_2p"], "H3_CUDA_2P", "CUDA 2P count mismatch")
    require_ok(is_finite_number(h3_cuda.get("max_abs_err_across_2p")) and h3_cuda["max_abs_err_across_2p"] <= g3["max_parity_abs_err"], "H3_CUDA_PARITY", "CUDA 2P parity > 1e-5")
    require_ok(is_finite_number(h3_cuda.get("graph_speedup_x")) and h3_cuda["graph_speedup_x"] >= g3["min_rollout_speedup_x"], "H3_CUDA_SPEEDUP", "CUDA 2P speedup < 1.35x")

    h3_qwen = gpu_res.get("kg_h3_qwen15b_real")
    require_ok(isinstance(h3_qwen, dict), "MISSING_KG_H3_QWEN", "missing kg_h3_qwen15b_real")
    require_ok(h3_qwen.get("total_secded_syndromes") == 0, "H3_QWEN_SECDED", "real Qwen2.5-1.5B had SECDED syndromes")
    require_ok(h3_qwen.get("n_perturbations_2p") == g3["n_perturbations_2p"], "H3_QWEN_2P", "real Qwen 2P count mismatch")
    require_ok(is_finite_number(h3_qwen.get("max_logit_abs_err_across_2p")) and h3_qwen["max_logit_abs_err_across_2p"] <= g3["max_parity_abs_err"], "H3_QWEN_PARITY", "real Qwen 2P parity > 1e-5")
    require_ok(is_finite_number(h3_qwen.get("speedup_x")) and h3_qwen["speedup_x"] >= g3["min_rollout_speedup_x"], "H3_QWEN_SPEEDUP", "real Qwen 2P speedup < 1.35x")
    kg_h3_verdict = "PROMOTE_TO_STAGE2"

    all_pass = (kg_h1_verdict == "PROMOTE_TO_STAGE2") and (kg_h2_verdict == "PROMOTE_TO_STAGE2") and (kg_h3_verdict == "PROMOTE_TO_STAGE2")
    return {
        "arm_verdicts": {
            "KG-H1": kg_h1_verdict,
            "KG-H2": kg_h2_verdict,
            "KG-H3": kg_h3_verdict,
        },
        "overall_stage1_disposition": "PROMOTE_ALL_TO_STAGE2" if all_pass else "PARTIAL_PROMOTE_OR_SELECTIVE",
    }


def build_verdict_artifact(
    anchors: dict[str, Any],
    hygiene: dict[str, int],
    cuda_static: dict[str, Any],
    ptxas_receipt: dict[str, Any],
    gpu_res: dict[str, Any],
    eval_summary: dict[str, Any],
) -> dict[str, Any]:
    core_payload = {
        "schema": SCHEMA_VERDICT,
        "track": "TRACK-S180C",
        "queue_item": "EXP-Q74e",
        "prereg_id": anchors["prereg_id"],
        "prereg_sha256": anchors["prereg_sha256"],
        "oracle_class": "sampled+anchor",
        "execution_mode": "LIVE_RTX3080_SM86_CUDA_AND_REAL_QWEN15B",
        "energy_power_status": ENERGY_POLICY,
        "arm_verdicts": eval_summary["arm_verdicts"],
        "overall_stage1_disposition": eval_summary["overall_stage1_disposition"],
        "evidence": {
            "workspace_hygiene": hygiene,
            "cuda_static_invariants": cuda_static,
            "pinned_anchors": {
                "prereg_id": anchors["prereg_id"],
                "prereg_sha256": anchors["prereg_sha256"],
                "verified_anchor_files": anchors["verified_anchor_files"],
            },
            "ptxas_compile_gate": ptxas_receipt,
            "live_gpu_measurements": gpu_res,
        },
    }
    return {
        "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(core_payload)),
        "payload": core_payload,
    }


def run_cpu_verification(*, require_existing_verdict: bool = False) -> dict[str, Any]:
    ast_v = verify_python_ast_no_assert_no_unseeded(Path(__file__).resolve())
    test_p = TRACK_DIR.joinpath("test_s180c_stage1.py")
    ast_t = verify_python_ast_no_assert_no_unseeded(test_p) if test_p.is_file() else {}
    hygiene = check_clean_dir_hygiene(TRACK_DIR)
    require_ok(not TMP_BIN_PATH.exists(), "TMP_ELF_PRESENT", "/tmp/s180c_bench still exists on disk")
    cuda_static = verify_cuda_bench_static_invariants(CU_PATH)
    anchors = verify_pinned_anchors()
    arena_exact = compute_arena_layout_exact(6, 512, 16, 800, 256)
    require_ok(arena_exact["total_slab_bytes"] == 1240064 and arena_exact["state_snapshot_bytes"] == 610308, "ARENA_MISMATCH", "arena mismatch")
    ptx_receipt, _ = run_nvcc_compile_and_optional_gpu(CU_PATH, run_gpu=False)

    verdict_checked = False
    verdict_sha = ""
    if VERDICT_PATH.is_file():
        v_raw = read_regular_bytes_nofollow(VERDICT_PATH)
        v_obj = parse_strict_json_bytes(v_raw, label=VERDICT_PATH.name)
        require_ok(isinstance(v_obj.get("payload"), dict), "BAD_VERDICT_PAYLOAD", "missing verdict payload")
        exp_sha = sha256_bytes(canonical_json_bytes(v_obj["payload"]))
        require_ok(v_obj.get("deterministic_payload_sha256") == exp_sha, "VERDICT_SHA_MISMATCH", "payload sha mismatch")
        payload = v_obj["payload"]
        require_ok(payload.get("prereg_sha256") == anchors["prereg_sha256"], "VERDICT_PREREG_MISMATCH", "prereg sha mismatch")
        eval_res = evaluate_gpu_results_against_prereg(
            anchors["prereg"],
            payload["evidence"]["live_gpu_measurements"],
            ptx_receipt,
        )
        require_ok(eval_res["arm_verdicts"] == payload["arm_verdicts"], "VERDICT_RECOMPUTE_MISMATCH", "arm verdicts mismatch")
        verdict_checked = True
        verdict_sha = sha256_bytes(v_raw)
    elif require_existing_verdict:
        raise S180cGateError("VERDICT_MISSING", "STAGE1_VERDICT.json missing")

    return {
        "schema": "aletheia.s180c.cpu_verify.v1",
        "ast_purity": {"verify_s180c_hoist.py": ast_v, "test_s180c_stage1.py": ast_t},
        "workspace_hygiene": hygiene,
        "cuda_static_invariants": cuda_static,
        "pinned_anchors": {
            "prereg_id": anchors["prereg_id"],
            "prereg_sha256": anchors["prereg_sha256"],
            "verified_anchor_files": anchors["verified_anchor_files"],
        },
        "arena_exact": arena_exact,
        "ptxas_summary": ptx_receipt["summary"],
        "verdict_checked": verdict_checked,
        "verdict_file_sha256": verdict_sha,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S180c Live sm_86 Benchmark & CPU Gate Verifier")
    parser.add_argument("--run-gpu", action="store_true", help="Compile temp binary, execute live RTX 3080 benchmarks (CUDA + real Qwen2.5-1.5B), and write STAGE1_VERDICT.json")
    parser.add_argument("--require-verdict", action="store_true", help="Fail if STAGE1_VERDICT.json is missing during CPU verification")
    args = parser.parse_args(argv)

    if args.run_gpu:
        ast_v = verify_python_ast_no_assert_no_unseeded(Path(__file__).resolve())
        test_p = TRACK_DIR.joinpath("test_s180c_stage1.py")
        ast_t = verify_python_ast_no_assert_no_unseeded(test_p) if test_p.is_file() else {}
        hygiene = check_clean_dir_hygiene(TRACK_DIR)
        cuda_static = verify_cuda_bench_static_invariants(CU_PATH)
        anchors = verify_pinned_anchors()
        ptx_receipt, gpu_res = run_nvcc_compile_and_optional_gpu(CU_PATH, run_gpu=True)
        require_ok(gpu_res is not None, "GPU_RES_MISSING", "missing gpu output")
        qwen_h3 = run_real_qwen15b_prefix_hoist_benchmark()
        gpu_res["kg_h3_qwen15b_real"] = qwen_h3
        eval_summary = evaluate_gpu_results_against_prereg(anchors["prereg"], gpu_res, ptx_receipt)
        verdict = build_verdict_artifact(anchors, hygiene, cuda_static, ptx_receipt, gpu_res, eval_summary)
        VERDICT_PATH.write_bytes(pretty_json_bytes(verdict))
        out = {
            "mode": "run_gpu",
            "ast_purity": {"verify_s180c_hoist.py": ast_v, "test_s180c_stage1.py": ast_t},
            "verdict_file_sha256": sha256_bytes(VERDICT_PATH.read_bytes()),
            "deterministic_payload_sha256": verdict["deterministic_payload_sha256"],
            "arm_verdicts": eval_summary["arm_verdicts"],
            "overall_stage1_disposition": eval_summary["overall_stage1_disposition"],
        }
        sys.stdout.buffer.write(pretty_json_bytes(out))
        return 0

    cpu_res = run_cpu_verification(require_existing_verdict=args.require_verdict)
    sys.stdout.buffer.write(pretty_json_bytes(cpu_res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
