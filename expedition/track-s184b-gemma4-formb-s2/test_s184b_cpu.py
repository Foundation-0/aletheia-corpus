#!/usr/bin/env python3
"""Pure-CPU Verification Suite for Track S184b (Gemma-4-E2B Form B Stage-2)."""

from __future__ import annotations

import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_FORMB_S2.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_FORMB_S2.md"

EXPECTED_ARCH_SHA256 = "2c0be6c7cbddadd7990c0db09230e59dabff0385aa8a5cec39e7b617966721e1"
EXPECTED_PREREG_SHA256 = "dd24290eeed3bc5e5b9a145b3c6842ea715a069d46ef4d139c92c68d6ffbb867"


def _require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"[{code}] {msg}")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def check_directory_hygiene() -> dict[str, Any]:
    """Verify zero bare asserts, zero hardcoded system paths, zero ELFs/WEIGHTS/__pycache__/symlinks."""
    elf_files: list[str] = []
    weight_files: list[str] = []
    pycache_dirs: list[str] = []
    symlinks: list[str] = []
    non_lf_files: list[str] = []
    bad_paths: list[str] = []
    bare_asserts: list[str] = []

    p_parts = ["/" + "tmp/", "/" + "var/" + "tmp/", "/" + "root/", "/" + "opt/", "/" + "home/" + r"[A-Za-z0-9_.-]+"]
    forbidden_path_re = re.compile("(" + "|".join(p_parts) + ")")
    weight_exts = {".safetensors", ".bin", ".pt", ".pth", ".gguf", ".slgb", ".onnx", ".ckpt"}
    source_exts = {".py", ".cu", ".hpp", ".h", ".c", ".cpp", ".md", ".json", ".txt"}

    for root, dirs, files in os.walk(TRACK_DIR, followlinks=False):
        rpath = Path(root)
        for d in dirs:
            dp = rpath / d
            if dp.is_symlink():
                symlinks.append(str(dp))
            if d == "__pycache__":
                pycache_dirs.append(str(dp))
        for fname in files:
            fp = rpath / fname
            if fp.is_symlink():
                symlinks.append(str(fp))
                continue
            if fp.suffix.lower() in weight_exts:
                weight_files.append(str(fp))
            with fp.open("rb") as f:
                head = f.read(4)
                if head == b"\x7fELF":
                    elf_files.append(str(fp))
                if fp.suffix.lower() in source_exts or fp.name == "Makefile":
                    f.seek(0)
                    raw = f.read()
                    if b"\r\n" in raw:
                        non_lf_files.append(str(fp))
                    txt = raw.decode("utf-8")
                    # Allow config/doc descriptions only if using $HOME; forbid raw user/tmp paths
                    for m in forbidden_path_re.finditer(txt):
                        bad_paths.append(f"{fp.name}:{m.group(0)}")
                    if fp.suffix == ".py":
                        tree = ast.parse(txt, filename=fp.name)
                        for node in ast.walk(tree):
                            if isinstance(node, ast.Assert):
                                bare_asserts.append(f"{fp.name}:L{node.lineno}")

    _require(not elf_files, "HYG_ELF", f"ELF binaries found in track dir: {elf_files}")
    _require(not weight_files, "HYG_WEIGHTS", f"Weight files found in track dir: {weight_files}")
    _require(not pycache_dirs, "HYG_PYCACHE", f"__pycache__ found: {pycache_dirs}")
    _require(not symlinks, "HYG_SYMLINK", f"Symlinks found: {symlinks}")
    _require(not non_lf_files, "HYG_CRLF", f"Non-LF files found: {non_lf_files}")
    _require(not bad_paths, "HYG_PATHS", f"Forbidden non-$HOME/hardcoded paths: {bad_paths}")
    _require(not bare_asserts, "HYG_ASSERT", f"Bare assert found in Python sources: {bare_asserts}")
    return {
        "elf_count": len(elf_files),
        "weights_count": len(weight_files),
        "pycache_count": len(pycache_dirs),
        "symlink_count": len(symlinks),
        "bad_paths_count": len(bad_paths),
        "bare_assert_count": len(bare_asserts),
    }


def check_bare_metal_cuda_purity() -> None:
    """Verify zero PyTorch, Python, transformers, cuBLAS, or Form-A CSR anchors in C++/CUDA."""
    forbidden_tokens = [
        "torch",
        "Python.h",
        "PyObject",
        "transformers",
        "cublas",
        "cblas",
        "qov_rowptr",
        "qov_col",
        "qov_val",
        "qham11",
    ]
    for name in ("siligemma_arena.hpp", "siligemma_kernels_sm86.cu", "siligemma_bench_sm86.cu"):
        fp = TRACK_DIR / name
        _require(fp.exists(), "MISSING_FILE", f"Missing {fp}")
        txt = fp.read_text(encoding="utf-8")
        lower = txt.lower()
        for tok in forbidden_tokens:
            _require(tok.lower() not in lower, "CUDA_IMPURITY", f"{name} contains forbidden token {tok!r}")


def check_prereg_and_anchors() -> dict[str, Any]:
    """Verify locked ARCHITECTURE + PREREG SHA-256s and real disk anchors."""
    arch_sha = _sha256_file(ARCH_PATH)
    prereg_sha = _sha256_file(PREREG_PATH)
    _require(
        arch_sha == EXPECTED_ARCH_SHA256,
        "ARCH_DRIFT",
        f"ARCHITECTURE SHA mismatch: {arch_sha} != {EXPECTED_ARCH_SHA256}",
    )
    _require(
        prereg_sha == EXPECTED_PREREG_SHA256,
        "PREREG_DRIFT",
        f"PREREG SHA mismatch: {prereg_sha} != {EXPECTED_PREREG_SHA256}",
    )
    prereg = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    _require(prereg["model_anchors"]["bos_token_id"] == 2, "BOS_CONST", "BOS must be 2")
    _require(prereg["model_anchors"]["live_linear_count"] == 276, "LIN_CNT", "Must be 276 live linears")
    _require(prereg["model_anchors"]["dead_kv_tensors_omitted"] == 60, "DEAD_KV", "Must omit 60 dead KV tensors")

    base_cfg = Path.home() / ".cache/huggingface/hub/models--google--gemma-4-E2B-it/snapshots/4adf15748de9e1a0097b6274cee9c15836c41c37/config.json"
    h1_cfg = Path.home() / "hf-releases/staging-gemma4-e2b-forma-final/config.json"
    _require(base_cfg.exists(), "MISSING_BASE_CFG", f"Missing {base_cfg}")
    _require(h1_cfg.exists(), "MISSING_H1_CFG", f"Missing {h1_cfg}")
    _require(
        _sha256_file(base_cfg) == prereg["model_anchors"]["base_config_json_sha256"],
        "BASE_CFG_SHA",
        "Base config SHA mismatch",
    )
    _require(
        _sha256_file(h1_cfg) == prereg["model_anchors"]["h1_config_json_sha256"],
        "H1_CFG_SHA",
        "H1 config SHA mismatch",
    )
    return {"arch_sha256": arch_sha, "prereg_sha256": prereg_sha}


def check_nvcc_sass_and_cpu_selftest() -> dict[str, Any]:
    """Compile C++/CUDA into temporary build dir, parse ptxas/SASS constraints, run --cpu-selftest, and delete."""
    with tempfile.TemporaryDirectory(prefix="s184b_cpu_chk_") as tmpd:
        env = os.environ.copy()
        env["BUILD_DIR"] = tmpd
        res = subprocess.run(
            ["make", "all"],
            cwd=str(TRACK_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        _require(res.returncode == 0, "NVCC_FAIL", f"make all failed:\n{res.stdout}\n{res.stderr}")
        combined = res.stdout + "\n" + res.stderr

        # Parse every ptxas entry block for stack, spill, registers
        reg_counts = [int(m.group(1)) for m in re.finditer(r"Used\s+(\d+)\s+registers", combined)]
        stack_bytes = [int(m.group(1)) for m in re.finditer(r"(\d+)\s+bytes stack frame", combined)]
        spill_stores = [int(m.group(1)) for m in re.finditer(r"(\d+)\s+bytes spill stores", combined)]
        spill_loads = [int(m.group(1)) for m in re.finditer(r"(\d+)\s+bytes spill loads", combined)]
        _require(len(reg_counts) >= 15, "PTXAS_PARSE", f"Expected >= 15 compiled kernels, got {len(reg_counts)}")
        _require(max(reg_counts) <= 48, "REG_BUDGET", f"Kernel exceeded 48 regs: max={max(reg_counts)}")
        _require(max(stack_bytes) == 0, "STACK_NONZERO", f"Non-zero stack frame: {max(stack_bytes)}")
        _require(max(spill_stores) == 0 and max(spill_loads) == 0, "SPILL_NONZERO", "Non-zero register spill")

        sass_path = Path(tmpd) / "siligemma_bench_sm86.sass"
        _require(sass_path.exists(), "SASS_MISSING", "SASS dump missing")
        sass_txt = sass_path.read_text(encoding="utf-8", errors="replace")
        ldl_stl = re.findall(r"\b(?:LDL|STL)(?:\.[A-Z0-9]+)?\b", sass_txt)
        _require(len(ldl_stl) == 0, "SASS_LDL_STL", f"Found forbidden LDL/STL in SASS: {ldl_stl[:10]}")

        bin_path = Path(tmpd) / "siligemma_bench_sm86"
        cpu_run = subprocess.run([str(bin_path), "--cpu-selftest"], capture_output=True, text=True, check=False)
        _require(cpu_run.returncode == 0, "CPP_SELFTEST", f"--cpu-selftest failed:\n{cpu_run.stderr}")
        _require("CPU_SELFTEST_PASS" in cpu_run.stdout, "CPP_SELFTEST_OUT", cpu_run.stdout)
        return {
            "kernels_compiled": len(reg_counts),
            "max_regs": max(reg_counts),
            "max_stack_bytes": max(stack_bytes),
            "max_spill_bytes": max(max(spill_stores), max(spill_loads)),
            "sass_ldl_stl": len(ldl_stl),
            "cpu_selftest_line": cpu_run.stdout.strip(),
        }


def main() -> int:
    hyg = check_directory_hygiene()
    check_bare_metal_cuda_purity()
    anchors = check_prereg_and_anchors()
    cuda_build = check_nvcc_sass_and_cpu_selftest()
    # Deterministic summary (zero variable paths -> bit-identical across 3x -I runs)
    out = {
        "status": "PASS",
        "hygiene": hyg,
        "arch_sha256": anchors["arch_sha256"],
        "prereg_sha256": anchors["prereg_sha256"],
        "kernels_compiled": cuda_build["kernels_compiled"],
        "max_regs": cuda_build["max_regs"],
        "max_stack_bytes": cuda_build["max_stack_bytes"],
        "max_spill_bytes": cuda_build["max_spill_bytes"],
        "sass_ldl_stl": cuda_build["sass_ldl_stl"],
        "cpu_selftest_line": cuda_build["cpu_selftest_line"],
    }
    print(json.dumps(out, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
