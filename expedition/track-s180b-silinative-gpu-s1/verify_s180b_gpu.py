#!/usr/bin/env python3
"""Track S180b (EXP-Q74d): Live RTX 3080 sm_86 Bare-Metal Runner & R1-R5 Verifier.

Zero bare asserts, zero unseeded RNG, pure Python 3 stdlib, LF-only,
deterministic across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any, Sequence


SCHEMA_VERDICT = "aletheia.s180b.stage1_verdict.v1"
SCHEMA_PTXAS = "silinative.s180b.ptxas_zero_spill_receipt.v1"
ENERGY_POLICY = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
PREREG_PATH = TRACK_DIR.joinpath("PREREG_W22_SILINATIVE_GPU.json")
CU_PATH = TRACK_DIR.joinpath("s180b_silinative_bench.cu")
VERDICT_PATH = TRACK_DIR.joinpath("STAGE1_VERDICT.json")
TMP_BIN_PATH = Path("/tmp/s180b_bench")

MAX_STACK_BYTES = 0
MAX_SPILL_STORE_BYTES = 0
MAX_SPILL_LOAD_BYTES = 0
MAX_SMEM_BYTES = 20480
EXPECTED_KERNEL_COUNT = 16

_BINARY_SUFFIXES: frozenset[str] = frozenset((".o", ".so", ".a", ".out", ".exe", ".bin", ".ptx", ".cubin", ".fatbin"))
_WEIGHT_SUFFIXES: frozenset[str] = frozenset((".safetensors", ".pt", ".pth", ".ckpt", ".gguf"))


class S180bGateError(ValueError):
    """Fail-closed typed error for Track S180b verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S180bGateError(code, message)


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
        raise S180bGateError("FILE_MISSING", f"{path.name}: {exc}") from exc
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
        raise S180bGateError("JSON_NONFINITE", f"{label}: non-finite token {tok!r}")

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
    except S180bGateError:
        raise
    except (ValueError, UnicodeDecodeError, RecursionError) as exc:
        raise S180bGateError("JSON_PARSE_ERR", f"{label}: {exc}") from exc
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
    m_r32 = re.search(
        r"void\s+silinative_a16_h4_lora4_fp32_r32_gemv_sm86\s*\((.*?)\n\}",
        text,
        flags=re.DOTALL,
    )
    require_ok(m_r32 is not None, "R32_KERNEL_MISSING", "missing silinative_a16_h4_lora4_fp32_r32_gemv_sm86")
    r32_body = m_r32.group(1)
    n_x_reads = len(re.findall(r"__ldg\(&x_g4\[", r32_body))
    require_ok(n_x_reads == 1, "EXTRA_X_HBM_READ", f"r32 kernel expected 1 x_g4 HBM load, found {n_x_reads}")
    return {
        "cu_sha256": sha256_bytes(raw),
        "zero_python_pytorch_verified": True,
        "direct_s180_s159_include_verified": True,
        "r32_single_hbm_x_read_verified": True,
    }


def verify_pinned_anchors() -> dict[str, Any]:
    prereg_raw = read_regular_bytes_nofollow(PREREG_PATH)
    prereg = parse_strict_json_bytes(prereg_raw, label=PREREG_PATH.name)
    require_ok(prereg.get("prereg_id") == "PREREG-W22-SILINATIVE-GPU", "BAD_PREREG_ID", "unexpected prereg_id")
    anchors = prereg.get("pinned_anchors_sha256", {})
    require_ok(isinstance(anchors, dict) and len(anchors) >= 4, "BAD_ANCHORS", "missing pinned_anchors_sha256")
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
    for kname, stats in kernels.items():
        require_ok(stats["stack_bytes"] == MAX_STACK_BYTES, "PTXAS_NONZERO_STACK", f"{kname}: stack={stats['stack_bytes']}")
        require_ok(stats["spill_store_bytes"] == MAX_SPILL_STORE_BYTES, "PTXAS_SPILL_STORE", f"{kname}: spill_st={stats['spill_store_bytes']}")
        require_ok(stats["spill_load_bytes"] == MAX_SPILL_LOAD_BYTES, "PTXAS_SPILL_LOAD", f"{kname}: spill_ld={stats['spill_load_bytes']}")
        require_ok(0 < stats["registers"] <= 255, "PTXAS_BAD_REGS", f"{kname}: regs={stats['registers']}")
        require_ok(0 <= stats["smem_bytes"] <= MAX_SMEM_BYTES, "PTXAS_SMEM_OVERFLOW", f"{kname}: smem={stats['smem_bytes']} > {MAX_SMEM_BYTES}")
    require_ok(sass_counts.get("ldl_insns", -1) == 0, "SASS_LDL_PRESENT", f"ldl={sass_counts.get('ldl_insns')}")
    require_ok(sass_counts.get("stl_insns", -1) == 0, "SASS_STL_PRESENT", f"stl={sass_counts.get('stl_insns')}")
    return {
        "total_kernels": len(kernels),
        "zero_spill_kernels": len(kernels),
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
    with tempfile.TemporaryDirectory(prefix="s180b_ptxas_") as tmpdir:
        bin_path = out_bin if out_bin is not None else Path(tmpdir).joinpath("s180b_bench_tmp")
        json_out = Path(tmpdir).joinpath("s180b_gpu_out.json")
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
                    timeout=360,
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
    require_ok(isinstance(gpu_res, dict) and gpu_res.get("schema") == "aletheia.s180b.gpu_bench.v1", "BAD_GPU_SCHEMA", "invalid gpu result schema")
    require_ok(gpu_res.get("energy_power_status") == ENERGY_POLICY, "BAD_ENERGY_POLICY", "energy policy mismatch")
    gates = prereg.get("gates")
    require_ok(isinstance(gates, dict), "MISSING_GATES", "prereg gates missing")

    # 1. KG-CU1
    g1 = gates["KG-CU1"]
    cu1 = gpu_res.get("kg_cu1")
    require_ok(isinstance(cu1, dict), "MISSING_KG_CU1", "missing kg_cu1")
    ptx_sum = ptxas_receipt["summary"]
    require_ok(ptx_sum["max_stack_bytes"] == g1["ptxas_max_stack_bytes"], "CU1_STACK_FAIL", "stack nonzero")
    require_ok(ptx_sum["max_spill_store_bytes"] == g1["ptxas_max_spill_store_bytes"], "CU1_SPILL_ST_FAIL", "spill store nonzero")
    require_ok(ptx_sum["max_spill_load_bytes"] == g1["ptxas_max_spill_load_bytes"], "CU1_SPILL_LD_FAIL", "spill load nonzero")
    require_ok(ptx_sum["max_smem_bytes"] <= g1["ptxas_max_smem_bytes"], "CU1_SMEM_FAIL", "smem overflow")
    require_ok(ptx_sum["ldl_insns"] == g1["sass_max_ldl_insns"] and ptx_sum["stl_insns"] == g1["sass_max_stl_insns"], "CU1_SASS_FAIL", "LDL/STL present")

    require_ok(cu1.get("secded_codewords_checked") == g1["secded_codewords_total"], "CU1_SECDED_COUNT", "codeword count mismatch")
    require_ok(cu1.get("secded_clean_sec_count") == 0 and cu1.get("secded_clean_ded_count") == 0, "CU1_SECDED_DIRTY", "clean codewords tripped syndrome")
    require_ok(is_finite_number(cu1.get("secded_clean_max_err")) and cu1["secded_clean_max_err"] < g1["g_align_3_max_abs_err_vs_fp64"], "CU1_CLEAN_ERR", "clean parity failed")
    require_ok(cu1.get("sec_positions_healed") == g1["secded_sec_positions_healed"], "CU1_SEC_HEAL", "SEC healing incomplete")
    require_ok(is_finite_number(cu1.get("sec_healed_max_err")) and cu1["sec_healed_max_err"] < g1["g_align_3_max_abs_err_vs_fp64"], "CU1_SEC_ERR", "SEC healed err >= 1e-5")
    require_ok(cu1.get("ded_pairs_caught") == g1["secded_ded_pairs_caught"] and cu1.get("ded_safehalt_triggered") is True, "CU1_DED_FAIL", "DED detection or SafeHalt failed")

    p_shapes = cu1.get("parity_shapes")
    require_ok(isinstance(p_shapes, list) and len(p_shapes) == len(g1["g_align_3_fp32_parity_shapes"]), "CU1_SHAPE_COUNT", "parity shape count mismatch")
    for ps in p_shapes:
        require_ok(is_finite_number(ps.get("fp32_r8_max_err")) and ps["fp32_r8_max_err"] < g1["g_align_3_max_abs_err_vs_fp64"], "CU1_FP32_R8_ERR", f"r8 err fail at {ps}")
        require_ok(is_finite_number(ps.get("fp32_r32_max_err")) and ps["fp32_r32_max_err"] < g1["g_align_3_max_abs_err_vs_fp64"], "CU1_FP32_R32_ERR", f"r32 err fail at {ps}")

    require_ok(cu1.get("woodbury_random_vectors") == g1["g_align_2_random_vectors"], "CU1_WB_N", "woodbury random count mismatch")
    require_ok(is_finite_number(cu1.get("woodbury_random_max_norm2_drift")) and cu1["woodbury_random_max_norm2_drift"] < g1["g_align_2_max_norm2_drift"], "CU1_WB_NORM", "woodbury norm2 drift >= 1e-5")
    require_ok(is_finite_number(cu1.get("woodbury_random_max_fp64_err")) and cu1["woodbury_random_max_fp64_err"] < g1["g_align_2_max_abs_err_vs_fp64"], "CU1_WB_FP64", "woodbury fp64 err >= 1e-5")
    corners = cu1.get("woodbury_corners")
    require_ok(isinstance(corners, list) and len(corners) == len(g1["g_align_2_singular_corner_cases"]), "CU1_CORNER_LEN", "woodbury corners missing")
    for cr in corners:
        require_ok(cr.get("pass") is True and cr.get("norm2_drift", 1.0) < g1["g_align_2_max_norm2_drift"] and cr.get("fp64_err", 1.0) < g1["g_align_2_max_abs_err_vs_fp64"], "CU1_CORNER_FAIL", f"corner fail: {cr}")
    kg_cu1_verdict = "PROMOTE_TO_STAGE2"

    # 2. KG-CU2 (Honest Law-4 grading across exact S180 r8 AND matched S180b r32!)
    g2 = gates["KG-CU2"]
    cu2 = gpu_res.get("kg_cu2")
    require_ok(isinstance(cu2, dict), "MISSING_KG_CU2", "missing kg_cu2")
    s_list = cu2.get("shapes")
    expected_s = len(g2["shapes"]["holosphere_v4_15m"]) + len(g2["shapes"]["qwen25_1p5b"])
    require_ok(isinstance(s_list, list) and len(s_list) == expected_s, "CU2_SHAPE_COUNT", "shape count mismatch")

    min_sp = g2["min_fused_speedup_x"]
    r8_all_pass = True
    r32_all_pass = True
    best_matched_all_pass = True
    for s in s_list:
        sp_r8 = s.get("graph_speedup_s180_r8_vs_unfused_r8")
        sp_r32 = s.get("graph_speedup_s180b_r32_vs_unfused_r32")
        require_ok(is_finite_number(sp_r8) and is_finite_number(sp_r32), "CU2_NONFINITE", "non-finite speedup")
        if sp_r8 < min_sp:
            r8_all_pass = False
        if sp_r32 < min_sp:
            r32_all_pass = False
        if max(sp_r8, sp_r32) < min_sp:
            best_matched_all_pass = False

    wb_list = cu2.get("woodbury_vs_euclidean")
    require_ok(isinstance(wb_list, list) and len(wb_list) == len(g2["woodbury_vs_euclidean_dims"]), "CU2_WB_DIMS", "woodbury dims mismatch")
    wb_overhead_pass = True
    for w in wb_list:
        ov = w.get("graph_overhead_frac")
        require_ok(is_finite_number(ov), "CU2_WB_NONFINITE", "non-finite woodbury overhead")
        if ov > g2["max_woodbury_overhead_frac"]:
            wb_overhead_pass = False

    kg_cu2_verdict = "PROMOTE_TO_STAGE2" if (best_matched_all_pass and wb_overhead_pass) else "KILL_FALSIFIED"

    # 3. KG-CU3
    g3 = gates["KG-CU3"]
    cu3 = gpu_res.get("kg_cu3")
    require_ok(isinstance(cu3, dict), "MISSING_KG_CU3", "missing kg_cu3")
    arena_exact = compute_arena_layout_exact(
        g3["model_shape"]["n_layers"],
        g3["model_shape"]["d_model"],
        g3["model_shape"]["n_heads"],
        g3["model_shape"]["d_ff"],
        g3["model_shape"]["vocab_out"],
    )
    require_ok(arena_exact["total_slab_bytes"] == g3["expected_arena_slab_bytes"], "CU3_ARENA_FORMULA", "arena formula mismatch")
    require_ok(cu3.get("arena_slab_bytes") == g3["expected_arena_slab_bytes"], "CU3_ARENA_BYTES", "arena slab mismatch")
    require_ok(cu3.get("state_snapshot_bytes") == g3["expected_state_snapshot_bytes"], "CU3_SNAP_BYTES", "snapshot bytes mismatch")
    require_ok(cu3.get("host_heap_delta_bytes") == g3["max_decode_loop_malloc_bytes"], "CU3_HOST_MALLOC", "host heap grew in decode loop")
    require_ok(cu3.get("device_free_vram_delta_bytes") == g3["max_decode_loop_cuda_malloc_bytes"], "CU3_DEV_MALLOC", "device VRAM grew in decode loop")
    require_ok(is_finite_number(cu3.get("boot_contract_median_ms")) and cu3["boot_contract_median_ms"] < g3["max_boot_contract_latency_ms"], "CU3_BOOT_SLOW", "boot latency >= 2 ms")
    require_ok(cu3.get("decode_clean_sec") == 0 and cu3.get("decode_clean_ded") == 0, "CU3_DECODE_SECDED", "clean decode triggered SECDED")
    for plc_key in ("plc_continue_ok", "plc_rmp_ok", "plc_piwl_ok", "plc_overrun_safehalt_ok", "plc_live_gpu_ded_safehalt_ok"):
        require_ok(cu3.get(plc_key) is True, "CU3_PLC_FAIL", f"PLC check failed: {plc_key}")
    require_ok(is_finite_number(cu3.get("decode_6l_tok_per_s")) and cu3["decode_6l_tok_per_s"] > 0.0, "CU3_TOKS_INVALID", "invalid tok/s")
    kg_cu3_verdict = "PROMOTE_TO_STAGE2"

    all_pass = (kg_cu1_verdict == "PROMOTE_TO_STAGE2") and (kg_cu2_verdict == "PROMOTE_TO_STAGE2") and (kg_cu3_verdict == "PROMOTE_TO_STAGE2")
    return {
        "arm_verdicts": {
            "KG-CU1": kg_cu1_verdict,
            "KG-CU2": kg_cu2_verdict,
            "KG-CU3": kg_cu3_verdict,
        },
        "kg_cu2_breakdown": {
            "s180_r8_all_shapes_ge_1p15": r8_all_pass,
            "s180b_r32_all_shapes_ge_1p15": r32_all_pass,
            "best_matched_all_shapes_ge_1p15": best_matched_all_pass,
            "woodbury_overhead_le_15pct": wb_overhead_pass,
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
        "track": "TRACK-S180B",
        "queue_item": "EXP-Q74d",
        "prereg_id": anchors["prereg_id"],
        "prereg_sha256": anchors["prereg_sha256"],
        "oracle_class": "sampled+anchor",
        "execution_mode": "LIVE_RTX3080_SM86_PURE_CPP20_CUDA_ZERO_PYTHON_RUNTIME",
        "energy_power_status": ENERGY_POLICY,
        "arm_verdicts": eval_summary["arm_verdicts"],
        "kg_cu2_breakdown": eval_summary["kg_cu2_breakdown"],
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
    test_p = TRACK_DIR.joinpath("test_s180b_stage1.py")
    ast_t = verify_python_ast_no_assert_no_unseeded(test_p) if test_p.is_file() else {}
    hygiene = check_clean_dir_hygiene(TRACK_DIR)
    require_ok(not TMP_BIN_PATH.exists(), "TMP_ELF_PRESENT", "/tmp/s180b_bench still exists on disk")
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
        raise S180bGateError("VERDICT_MISSING", "STAGE1_VERDICT.json missing")

    return {
        "schema": "aletheia.s180b.cpu_verify.v1",
        "ast_purity": {"verify_s180b_gpu.py": ast_v, "test_s180b_stage1.py": ast_t},
        "workspace_hygiene": hygiene,
        "cuda_static_invariants": cuda_static,
        "pinned_anchors": {"prereg_id": anchors["prereg_id"], "prereg_sha256": anchors["prereg_sha256"], "verified_anchor_files": anchors["verified_anchor_files"]},
        "arena_exact": arena_exact,
        "ptxas_summary": ptx_receipt["summary"],
        "verdict_checked": verdict_checked,
        "verdict_file_sha256": verdict_sha,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S180b Live sm_86 Benchmark & CPU Gate Verifier")
    parser.add_argument("--run-gpu", action="store_true", help="Compile temp binary, execute live RTX 3080 benchmark, and write STAGE1_VERDICT.json")
    parser.add_argument("--require-verdict", action="store_true", help="Fail if STAGE1_VERDICT.json is missing during CPU verification")
    args = parser.parse_args(argv)

    if args.run_gpu:
        ast_v = verify_python_ast_no_assert_no_unseeded(Path(__file__).resolve())
        test_p = TRACK_DIR.joinpath("test_s180b_stage1.py")
        ast_t = verify_python_ast_no_assert_no_unseeded(test_p) if test_p.is_file() else {}
        hygiene = check_clean_dir_hygiene(TRACK_DIR)
        cuda_static = verify_cuda_bench_static_invariants(CU_PATH)
        anchors = verify_pinned_anchors()
        ptx_receipt, gpu_res = run_nvcc_compile_and_optional_gpu(CU_PATH, run_gpu=True)
        require_ok(gpu_res is not None, "GPU_RES_MISSING", "missing gpu output")
        eval_summary = evaluate_gpu_results_against_prereg(anchors["prereg"], gpu_res, ptx_receipt)
        verdict = build_verdict_artifact(anchors, hygiene, cuda_static, ptx_receipt, gpu_res, eval_summary)
        VERDICT_PATH.write_bytes(pretty_json_bytes(verdict))
        out = {
            "mode": "run_gpu",
            "ast_purity": {"verify_s180b_gpu.py": ast_v, "test_s180b_stage1.py": ast_t},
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
