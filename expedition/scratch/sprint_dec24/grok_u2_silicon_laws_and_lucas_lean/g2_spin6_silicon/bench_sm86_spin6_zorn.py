#!/usr/bin/env python3
"""Bit-exact SM86 check of the Spin(6) matrix image and the Zorn product.

Launch only through host_resource_guard.py with --require-gpu-idle.
This file does not claim a controlled timing run.

The parent process records nvidia-smi memory before and after a worker
process. The worker is the only process that opens a CUDA context. A receipt
is written only when every mismatch count is 0 and the memory reading returns
to the pre-launch value.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import time
from pathlib import Path


TIMING_CLASS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
PRIME = 241
MODULUS = 256
BLOCK = 8
BIG = BLOCK * 8
TORCH_CANDIDATES = ("/tmp/u2b_r4_torchvenv/bin/python", sys.executable)


class BenchError(RuntimeError):
    pass


def require(cond: bool, message: str) -> None:
    if not cond:
        raise BenchError(message)


def load_engine():
    path = Path(__file__).resolve().parent / "spin6_g2_l2_engine.py"
    spec = importlib.util.spec_from_file_location("spin6_g2_l2_engine", path)
    require(spec is not None and spec.loader is not None, "engine module is missing")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def nvidia_used_mib() -> list[int]:
    out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True,
    )
    rows = []
    for raw in out.splitlines():
        text = raw.strip()
        if not text:
            continue
        require(text.lstrip("-").isdigit(), "unexpected nvidia-smi memory reading")
        rows.append(int(text))
    require(bool(rows), "nvidia-smi returned no GPU rows")
    return rows


def nvidia_compute_apps() -> list[str]:
    out = subprocess.check_output(
        ["nvidia-smi", "--query-compute-apps=pid,used_gpu_memory", "--format=csv,noheader"],
        text=True,
    )
    rows = []
    for raw in out.splitlines():
        text = raw.strip()
        if not text or "No running" in text or text.startswith("["):
            continue
        rows.append(text)
    return rows


def python_has_cuda(executable: str) -> bool:
    if not executable or not os.path.isfile(executable):
        return False
    proc = subprocess.run(
        [executable, "-I", "-c", "import torch, sys; sys.exit(0 if torch.cuda.is_available() else 4)"],
        check=False,
        text=True,
        capture_output=True,
    )
    return proc.returncode == 0


def pick_python() -> str | None:
    seen = set()
    for candidate in TORCH_CANDIDATES:
        real = os.path.realpath(candidate) if candidate and os.path.isfile(candidate) else ""
        if not real or real in seen:
            continue
        seen.add(real)
        if python_has_cuda(candidate):
            return candidate
    return None


def lcg_matrix(seed: int, rows: int, cols: int, prime: int):
    state = seed & ((1 << 64) - 1)
    half = prime // 2
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for j in range(cols):
            state = (state * 6364136223846793005 + 1) & ((1 << 64) - 1)
            value = state % prime
            if value > half:
                value -= prime
            out[i][j] = value
    return out


def matmul_int(a, b):
    rows = len(a)
    cols = len(b[0])
    mid = len(b)
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for k in range(mid):
            aik = a[i][k]
            if aik == 0:
                continue
            bk = b[k]
            row = out[i]
            for j in range(cols):
                row[j] += aik * bk[j]
    return out


def block_of(matrix, bi: int, bj: int):
    r0 = bi * 8
    c0 = bj * 8
    return [row[c0 : c0 + 8] for row in matrix[r0 : r0 + 8]]


def write_block(matrix, bi: int, bj: int, block) -> None:
    r0 = bi * 8
    c0 = bj * 8
    for i in range(8):
        matrix[r0 + i][c0 : c0 + 8] = block[i]


def cl06_naive_mismatches(engine, left, right) -> int:
    """64-component block product versus the 64 by 64 integer GEMM, mod p."""
    got = matmul_int(left, right)
    bad = 0
    for bi in range(BLOCK):
        for bj in range(BLOCK):
            acc = None
            for bk in range(BLOCK):
                ca = engine.unpack_mod(block_of(left, bi, bk), engine.CL06_BASIS, engine.CL06_GRAM, PRIME)
                cb = engine.unpack_mod(block_of(right, bk, bj), engine.CL06_BASIS, engine.CL06_GRAM, PRIME)
                prod = engine.cl06_mul(ca, cb)
                if acc is None:
                    acc = prod
                else:
                    acc = tuple((acc[t] + prod[t]) % PRIME for t in range(64))
            packed = engine.mod_matrix(engine.cl06_pack(acc), PRIME)
            actual = engine.mod_matrix(block_of(got, bi, bj), PRIME)
            if packed != actual:
                bad += 1
    return bad


def left_mult_matrix(engine, elem):
    """8 by 8 integer matrix of right-multiplication by the Cayley table: L @ y = x * y."""
    matrix = [[0] * 8 for _ in range(8)]
    for i in range(8):
        xi = elem[i]
        if xi == 0:
            continue
        for j in range(8):
            prod = engine.ZORN_CAYLEY[i][j]
            for k in range(8):
                coef = prod[k]
                if coef:
                    matrix[k][j] += coef * xi
    return matrix


def zorn_block_pair(engine, seed: int, span: int):
    """Eight octonions on each side, as a 64 by 64 left-mult GEMM and a 64 by 8 right hand side."""
    state = seed
    left_elems = []
    right_elems = []
    for _ in range(BLOCK):
        coords = []
        for _c in range(8):
            state = (state * 6364136223846793005 + 1) & ((1 << 64) - 1)
            coords.append(int(state % span) - (span // 2))
        left_elems.append(tuple(coords))
        coords = []
        for _c in range(8):
            state = (state * 6364136223846793005 + 1) & ((1 << 64) - 1)
            coords.append(int(state % span) - (span // 2))
        right_elems.append(tuple(coords))
    big = [[0] * BIG for _ in range(BIG)]
    rhs = [[0] * BLOCK for _ in range(BIG)]
    for index, elem in enumerate(left_elems):
        write_block(big, index, index, left_mult_matrix(engine, elem))
    for index, elem in enumerate(right_elems):
        for row in range(8):
            rhs[index * 8 + row][index] = elem[row]
    return left_elems, right_elems, big, rhs


def zorn_reference_columns(engine, left_elems, right_elems, modulus: int):
    columns = [[0] * BLOCK for _ in range(BIG)]
    for index, (left, right) in enumerate(zip(left_elems, right_elems)):
        raw = engine.zorn_mul(left, right)
        table = engine.zorn_mul_cayley(left, right)
        require(raw == table, "Cayley table diverged from the Zorn formula")
        wrapped = engine.zorn_wrap(raw, modulus)
        for row in range(8):
            columns[index * 8 + row][index] = wrapped[row]
    return columns


def reduce_mod_columns(matrix, modulus: int):
    out = []
    for row in matrix:
        out.append([((entry % modulus) + modulus) % modulus for entry in row])
    return out


def count_diff(left, right) -> int:
    bad = 0
    for i in range(len(left)):
        for j in range(len(left[0])):
            if left[i][j] != right[i][j]:
                bad += 1
    return bad


def worker_main() -> int:
    os.environ.setdefault("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    engine = load_engine()
    import torch

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    if hasattr(torch.backends.cuda.matmul, "allow_fp16_reduced_precision_reduction"):
        torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction = False
    try:
        torch.set_float32_matmul_precision("highest")
    except (AttributeError, RuntimeError):
        pass
    require(torch.cuda.is_available(), "CUDA is not available in the worker")
    major, minor = torch.cuda.get_device_capability()
    allow_tf32 = bool(torch.backends.cuda.matmul.allow_tf32) or bool(torch.backends.cudnn.allow_tf32)

    left = lcg_matrix(41, BIG, BIG, PRIME)
    right = lcg_matrix(43, BIG, BIG, PRIME)
    cpu_gemm = matmul_int(left, right)
    naive_bad = cl06_naive_mismatches(engine, left, right)

    device = torch.device("cuda")
    a = torch.tensor(left, dtype=torch.int8, device=device)
    b = torch.tensor(right, dtype=torch.int8, device=device)
    gemm_path = "torch._int_mm"
    try:
        gpu = torch._int_mm(a, b)
    except RuntimeError:
        gemm_path = "torch.matmul.float64"
        gpu = torch.matmul(a.double(), b.double()).to(torch.int64)
    torch.cuda.synchronize()
    gpu_rows = gpu.detach().cpu().tolist()
    cl06_gpu_bad = count_diff(gpu_rows, cpu_gemm)

    zorn_cpu_bad = 0
    zorn_gpu_bad = 0
    zorn_int8_bad = 0
    full_left, full_right, full_big, full_rhs = zorn_block_pair(engine, 67, MODULUS)
    full_ref = zorn_reference_columns(engine, full_left, full_right, MODULUS)
    full_cpu = matmul_int(full_big, full_rhs)
    if reduce_mod_columns(full_cpu, MODULUS) != full_ref:
        zorn_cpu_bad = count_diff(reduce_mod_columns(full_cpu, MODULUS), full_ref)
    fa = torch.tensor(full_big, dtype=torch.float64, device=device)
    fb = torch.tensor(full_rhs, dtype=torch.float64, device=device)
    fgpu = torch.matmul(fa, fb)
    torch.cuda.synchronize()
    frows = [[int(round(v)) for v in row] for row in fgpu.detach().cpu().tolist()]
    if frows != full_cpu:
        zorn_gpu_bad += count_diff(frows, full_cpu)

    int_left, int_right, int_big, int_rhs = zorn_block_pair(engine, 89, 241)
    int_ref = zorn_reference_columns(engine, int_left, int_right, MODULUS)
    int_cpu = matmul_int(int_big, int_rhs)
    ia = torch.tensor(int_big, dtype=torch.int8, device=device)
    ib = torch.tensor(int_rhs, dtype=torch.int8, device=device)
    try:
        igpu = torch._int_mm(ia, ib)
        int8_path = "torch._int_mm"
    except RuntimeError:
        igpu = torch.matmul(ia.double(), ib.double()).round().to(torch.int64)
        int8_path = "torch.matmul.float64"
    torch.cuda.synchronize()
    irows = [[int(v) for v in row] for row in igpu.detach().cpu().tolist()]
    if int8_path not in gemm_path:
        gemm_path = gemm_path + "+" + int8_path
    if irows != int_cpu:
        zorn_int8_bad += count_diff(irows, int_cpu)
    if reduce_mod_columns(int_cpu, MODULUS) != int_ref:
        zorn_int8_bad += count_diff(reduce_mod_columns(int_cpu, MODULUS), int_ref)

    del a, b, gpu, fa, fb, fgpu, ia, ib, igpu
    torch.cuda.synchronize()
    torch.cuda.empty_cache()

    payload = {
        "allow_tf32": allow_tf32,
        "timing_class": TIMING_CLASS,
        "prime": PRIME,
        "modulus": MODULUS,
        "device_capability": "%d.%d" % (major, minor),
        "gemm_path": gemm_path,
        "cl06_gpu_mismatches": cl06_gpu_bad,
        "cl06_naive_mismatches": naive_bad,
        "zorn_gpu_mismatches": zorn_gpu_bad,
        "zorn_cayley_mismatches": zorn_cpu_bad,
        "zorn_int8_gemm_mismatches": zorn_int8_bad,
        "mismatches": cl06_gpu_bad + naive_bad + zorn_gpu_bad + zorn_cpu_bad + zorn_int8_bad,
    }
    sys.stdout.write(json.dumps(payload, sort_keys=True) + "\n")
    return 0 if payload["mismatches"] == 0 else 2


def parent_main() -> int:
    if os.environ.get("CUDA_VISIBLE_DEVICES", "unset") == "":
        del os.environ["CUDA_VISIBLE_DEVICES"]
    executable = pick_python()
    if executable is None:
        sys.stdout.write("GPU_NOT_AVAILABLE\n")
        return 0
    try:
        before = nvidia_used_mib()
    except (OSError, subprocess.CalledProcessError, BenchError) as exc:
        sys.stdout.write("GPU_NOT_AVAILABLE\n")
        sys.stderr.write(str(exc) + "\n")
        return 0
    apps_before = nvidia_compute_apps()
    require(not apps_before, "GPU already has a compute process")
    script = str(Path(__file__).resolve())
    proc = subprocess.run(
        [executable, "-I", "-B", script, "--worker"],
        check=False,
        text=True,
        capture_output=True,
        env=os.environ.copy(),
    )
    after = nvidia_used_mib()
    apps_after = nvidia_compute_apps()
    deadline = time.monotonic() + 5.0
    while (after != before or apps_after) and time.monotonic() < deadline:
        time.sleep(0.2)
        after = nvidia_used_mib()
        apps_after = nvidia_compute_apps()
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stderr.write(proc.stdout)
        raise BenchError("worker exited %d" % proc.returncode)
    require(not apps_after, "compute process survived teardown")
    require(after == before, "VRAM did not return to the pre-launch reading")
    payload = json.loads(proc.stdout)
    delta_mib = sum(a - b for a, b in zip(after, before))
    payload["vram_used_before_mib"] = before
    payload["vram_used_after_mib"] = after
    payload["vram_delta_mib"] = delta_mib
    payload["vram_teardown_bytes"] = delta_mib * 1024 * 1024
    payload["compute_apps_after"] = len(apps_after)
    payload["timing_class"] = TIMING_CLASS
    require(payload["allow_tf32"] is False, "tf32 was left on")
    require(payload["vram_teardown_bytes"] == 0, "teardown was not 0 B")
    require(payload["mismatches"] == 0, "mismatches were not 0")
    receipt = Path(__file__).resolve().parent / "RECEIPT_G2_SPIN6_GPU.json"
    receipt.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    sys.stdout.write("RECEIPT mismatches=0 vram_teardown_bytes=0\n")
    return 0


def main() -> int:
    if "--worker" in sys.argv[1:]:
        return worker_main()
    return parent_main()


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BenchError as exc:
        sys.stderr.write("BENCH_FAIL %s\n" % exc)
        sys.exit(1)
