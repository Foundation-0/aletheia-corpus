#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""CPU + AVX-512 + CUDA sm_86 Compile-Only & ptxas/SASS Audit Suite for Track S185 (Silqing Form B)."""

from __future__ import annotations

import ast
import ctypes
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

TRACK_DIR = Path(__file__).resolve().parent

PINNED_SHA256 = {
    "ARCHITECTURE_SILQING_FORMB.md": "06ef6c90857d987e684e195e0730b7e52f505cb4275ce0860d01818c3eacb50a",
    "PREREG_W22_SILQING_FORMB.json": "cb758f1fbc101a2bad113779f05708a76eb04221d07a0f4bfb9aab8ed55ee90d",
}

NATIVE_FILES = [
    "silqing_arena.hpp",
    "silqing_avx512.c",
    "silqing_kernels_sm86.cu",
    "silqing_runtime_sm86.cuh",
    "silqing_slqi.hpp",
    "silqing_engine.hpp",
    "silqing_bench_sm86.cu",
    "test_s185_cpu.py",
    "verify_s185_silqing.py",
    "Makefile",
]


def f32_u32(val: float) -> int:
    return struct.unpack("<I", struct.pack("<f", val))[0]


def f32_to_fp16_u16(val: float) -> int:
    return struct.unpack("<H", struct.pack("<e", val))[0]


def fp16_u16_to_f32(h: int) -> float:
    return float(struct.unpack("<e", struct.pack("<H", h))[0])


def encode_secded_i3_16(y16: list[int]) -> list[int]:
    out = list(y16)
    p_pos = [1, 2, 4, 8]
    p_idx = [
        [3, 5, 7, 9, 11, 13, 15],
        [3, 6, 7, 10, 11, 14, 15],
        [5, 6, 7, 12, 13, 14, 15],
        [9, 10, 11, 12, 13, 14, 15],
    ]
    for p, idxs in zip(p_pos, p_idx):
        req = 0
        for idx in idxs:
            req ^= out[idx] & 1
        if (out[p] & 1) != req:
            out[p] = out[p] + 1 if out[p] < 3 else out[p] - 1
    req0 = 0
    for j in range(1, 16):
        req0 ^= out[j] & 1
    if (out[0] & 1) != req0:
        out[0] = out[0] + 1 if out[0] < 3 else out[0] - 1
    return out


def pack_3bit_128(y128: list[int]) -> bytes:
    buf = bytearray(48)
    for i in range(128):
        bits = y128[i] & 0x7
        bi = i >> 3
        bt = i & 7
        buf[0 + bi] |= (bits & 1) << bt
        buf[16 + bi] |= ((bits >> 1) & 1) << bt
        buf[32 + bi] |= ((bits >> 2) & 1) << bt
    return bytes(buf)


def encode_secded_w64(w64: int) -> int:
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    nib = [((w0 >> (4 * i)) & 1) for i in range(8)] + [((w1 >> (4 * i)) & 1) for i in range(8)]
    p_pos = [1, 2, 4, 8]
    p_idx = [
        [3, 5, 7, 9, 11, 13, 15],
        [3, 6, 7, 10, 11, 14, 15],
        [5, 6, 7, 12, 13, 14, 15],
        [9, 10, 11, 12, 13, 14, 15],
    ]
    for p, idxs in zip(p_pos, p_idx):
        req = 0
        for idx in idxs:
            req ^= nib[idx]
        if nib[p] != req:
            nib[p] ^= 1
            if p < 8:
                w0 ^= 1 << (4 * p)
            else:
                w1 ^= 1 << (4 * (p - 8))
    req0 = 0
    for j in range(1, 16):
        req0 ^= nib[j]
    if nib[0] != req0:
        w0 ^= 1
    return w0 | (w1 << 32)


def canonical_tree_128_py(xs: list[float]) -> float:
    warps: list[float] = []
    for w in range(4):
        lane = [float(struct.unpack("<f", struct.pack("<f", xs[w * 32 + i]))[0]) for i in range(32)]
        stride = 1
        while stride <= 16:
            nxt = [0.0] * 32
            for i in range(32):
                s = lane[i] + lane[i ^ stride]
                nxt[i] = float(struct.unpack("<f", struct.pack("<f", s))[0])
            lane = nxt
            stride <<= 1
        warps.append(lane[0])
    s0 = float(struct.unpack("<f", struct.pack("<f", warps[0] + warps[1]))[0])
    s1 = float(struct.unpack("<f", struct.pack("<f", warps[2] + warps[3]))[0])
    return float(struct.unpack("<f", struct.pack("<f", s0 + s1))[0])


class SilqingActQ22(ctypes.Structure):
    _fields_ = [
        ("x_hi", ctypes.c_int8 * 2304),
        ("x_md", ctypes.c_int8 * 2304),
        ("x_lo", ctypes.c_int8 * 2304),
        ("x_sc", ctypes.c_float * 72),
        ("x_sumq", ctypes.c_int32 * 72),
        ("in_dim", ctypes.c_int),
    ]


class SilqingSecdedStats(ctypes.Structure):
    _fields_ = [
        ("sec_repaired", ctypes.c_uint32),
        ("ded_trapped", ctypes.c_uint32),
        ("safe_halt", ctypes.c_int),
    ]


def run_cmd(cmd: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    return subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True, check=False)


def main() -> int:
    fails = 0
    passes = 0

    def check(cond: bool, msg: str) -> None:
        nonlocal fails, passes
        if cond:
            passes += 1
        else:
            fails += 1
            print(f"[FAIL] {msg}", file=sys.stderr)

    # 1. Ancestor SHA-256 & Source Hygiene Checks
    for fname, expected in PINNED_SHA256.items():
        p = TRACK_DIR / fname
        check(p.is_file(), f"missing pinned artifact: {fname}")
        if p.is_file():
            digest = hashlib.sha256(p.read_bytes()).hexdigest()
            check(digest == expected, f"SHA-256 mismatch for {fname}: {digest} != {expected}")

    user_name = os.environ.get("USER", "")
    personal_prefix = f"/home/{user_name}" if user_name else ""
    for fname in NATIVE_FILES:
        p = TRACK_DIR / fname
        check(p.is_file() and not p.is_symlink(), f"regular file check: {fname}")
        if not p.is_file():
            continue
        raw = p.read_bytes()
        check(b"\r" not in raw, f"LF-only check (no CR): {fname}")
        txt = raw.decode("utf-8")
        if personal_prefix:
            check(personal_prefix not in txt, f"$HOME-only path check (no personal prefix): {fname}")
        if fname.endswith(".py"):
            tree = ast.parse(txt, filename=fname)
            bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            check(len(bare_asserts) == 0, f"0 bare Python asserts in {fname}")
        if fname == "Makefile":
            check(
                re.search(r"rm\s+-[a-zA-Z]*r[a-zA-Z]*f?\s+\$[\(\{]", txt) is None,
                "Kaizen #18: no unguarded rm -rf $(VAR) in Makefile",
            )

    # 2. Pure CPU Compile + AVX-512 + CUDA sm_86 ptxas/SASS Zero-Spill Audit inside TempDir
    with tempfile.TemporaryDirectory(prefix="s185_test_") as tmp_s:
        tmp = Path(tmp_s)
        avx_bin = tmp / "silqing_avx512_test"
        avx_obj = tmp / "silqing_avx512.o"
        avx_so = tmp / "libsilqing_avx512.so"
        kern_obj = tmp / "silqing_kernels_sm86.o"
        bench_obj = tmp / "silqing_bench_sm86.o"
        bench_bin = tmp / "silqing_bench_sm86"

        cflags = [
            "-O3", "-march=native", "-mavx512f", "-mavx512bw", "-mavx512dq",
            "-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread",
        ]
        r_avx_bin = run_cmd(["gcc", *cflags, str(TRACK_DIR / "silqing_avx512.c"), "-lm", "-o", str(avx_bin)])
        check(r_avx_bin.returncode == 0 and r_avx_bin.stderr == "", f"gcc avx512 exe 0-warning compile: {r_avx_bin.stderr}")

        r_avx_obj = run_cmd(["gcc", *cflags, "-DSILQING_AVX512_LIB", "-c", str(TRACK_DIR / "silqing_avx512.c"), "-o", str(avx_obj)])
        check(r_avx_obj.returncode == 0 and r_avx_obj.stderr == "", f"gcc avx512 obj 0-warning compile: {r_avx_obj.stderr}")

        r_avx_so = run_cmd(["gcc", *cflags, "-fPIC", "-shared", "-DSILQING_AVX512_LIB", str(TRACK_DIR / "silqing_avx512.c"), "-lm", "-o", str(avx_so)])
        check(r_avx_so.returncode == 0 and r_avx_so.stderr == "", f"gcc avx512 shared lib compile: {r_avx_so.stderr}")

        r_self = run_cmd([str(avx_bin), "--self-test"])
        check(r_self.returncode == 0, f"silqing_avx512_test --self-test rc={r_self.returncode}")
        avx_json = json.loads(r_self.stdout.strip())
        check(avx_json.get("status") == "PASS", "avx512 self-test status PASS")
        check(avx_json.get("ulp_3125") == 0, "avx512 3.125 bpw == 0 ULP vs scalar")
        check(avx_json.get("ulp_45") == 0, "avx512 4.5 bpw == 0 ULP vs scalar")
        check(float(avx_json.get("fp64_diff_3125", 1.0)) <= 1.0e-4, "avx512 3.125 bpw FP64 diff <= 1e-4")
        check(float(avx_json.get("fp64_diff_45", 1.0)) <= 1.0e-4, "avx512 4.5 bpw FP64 diff <= 1e-4")
        check(avx_json.get("sec3_repaired") == 3 and avx_json.get("sec3_ulp") == 0, "3.125 bpw 3/3 SEC 0-ULP")
        check(avx_json.get("ded3_trapped") == 3, "3.125 bpw 3/3 DED SafeHalt")
        check(avx_json.get("sec45_repaired") == 3 and avx_json.get("sec45_ulp") == 0, "4.5 bpw 3/3 SEC 0-ULP")
        check(avx_json.get("ded45_trapped") == 3, "4.5 bpw 3/3 DED SafeHalt")
        check(avx_json.get("ffn_1t_8t_ulp_3125") == 0 and avx_json.get("ffn_1t_8t_ulp_45") == 0, "cold FFN 1T==8T 0-ULP")
        check(avx_json.get("ffn_sec_ulp") == 0 and avx_json.get("ffn_ded_rc") == -1, "cold FFN SEC/DED SafeHalt")

        # 3. Independent ctypes Python Reference Cross-Check vs AVX-512 Shared Library
        lib = ctypes.CDLL(str(avx_so))
        lib.silqing_canonical_tree_reduce_128_c.argtypes = [ctypes.POINTER(ctypes.c_float)]
        lib.silqing_canonical_tree_reduce_128_c.restype = ctypes.c_float
        lib.silqing_quant_act22_h4_c.argtypes = [ctypes.POINTER(ctypes.c_float), ctypes.c_int, ctypes.POINTER(SilqingActQ22)]
        lib.silqing_avx512_gemv_3125bpw_rows.argtypes = [
            ctypes.POINTER(SilqingActQ22), ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint16),
            ctypes.POINTER(ctypes.c_float), ctypes.c_int, ctypes.c_int, ctypes.POINTER(SilqingSecdedStats),
        ]
        lib.silqing_scalar_gemv_3125bpw_rows.argtypes = lib.silqing_avx512_gemv_3125bpw_rows.argtypes
        lib.silqing_avx512_gemv_45bpw_rows.argtypes = [
            ctypes.POINTER(SilqingActQ22), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint16),
            ctypes.POINTER(ctypes.c_float), ctypes.c_int, ctypes.c_int, ctypes.POINTER(SilqingSecdedStats),
        ]
        lib.silqing_avx512_run_cold_expert_ffn.argtypes = [
            ctypes.POINTER(ctypes.c_float), ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint16),
            ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint16), ctypes.POINTER(ctypes.c_float),
            ctypes.c_int, ctypes.c_int, ctypes.POINTER(SilqingSecdedStats),
        ]
        lib.silqing_avx512_run_cold_expert_ffn.restype = ctypes.c_int

        rng = random.Random(18583)
        t_vals = [rng.uniform(-3.0, 3.0) for _ in range(128)]
        c_arr = (ctypes.c_float * 128)(*t_vals)
        r_c = float(lib.silqing_canonical_tree_reduce_128_c(c_arr))
        r_py = canonical_tree_128_py(t_vals)
        check(f32_u32(r_c) == f32_u32(r_py), "canonical_tree_128 C11 == Python FP32 0-ULP")

        in_dim = 2304
        n_rows = 8
        n_grp128 = in_dim // 128
        n_grp32 = in_dim // 32
        x_vec = [rng.uniform(-0.8, 0.8) for _ in range(in_dim)]
        x_c = (ctypes.c_float * in_dim)(*x_vec)
        act = SilqingActQ22()
        lib.silqing_quant_act22_h4_c(x_c, in_dim, ctypes.byref(act))

        # Verify 3.125 bpw AVX-512 vs Python exact H_4 + FP64 reference
        w3_raw = bytearray(n_rows * n_grp128 * 48)
        s3_raw = (ctypes.c_uint16 * (n_rows * n_grp128))()
        y3_ref = [0.0] * n_rows
        for r in range(n_rows):
            acc_row = 0.0
            for g in range(n_grp128):
                y128: list[int] = []
                for _b in range(8):
                    raw16 = [rng.randint(-4, 3) for _ in range(16)]
                    y128.extend(encode_secded_i3_16(raw16))
                blk48 = pack_3bit_128(y128)
                off = (r * n_grp128 + g) * 48
                w3_raw[off : off + 48] = blk48
                sc_u16 = f32_to_fp16_u16(0.02 + 0.01 * abs(rng.uniform(-1.0, 1.0)))
                s3_raw[r * n_grp128 + g] = sc_u16
                wsc = fp16_u16_to_f32(sc_u16)
                for s in range(4):
                    for q in range(8):
                        base = g * 128 + s * 32 + q * 4
                        wy = [float(y128[s * 32 + q * 4 + k]) * wsc for k in range(4)]
                        s01, d01 = wy[0] + wy[1], wy[0] - wy[1]
                        s23, d23 = wy[2] + wy[3], wy[2] - wy[3]
                        acc_row += (
                            0.5 * (s01 + s23) * x_vec[base + 0]
                            + 0.5 * (d01 + d23) * x_vec[base + 1]
                            + 0.5 * (s01 - s23) * x_vec[base + 2]
                            + 0.5 * (d01 - d23) * x_vec[base + 3]
                        )
            y3_ref[r] = acc_row

        w3_c = (ctypes.c_uint8 * len(w3_raw)).from_buffer(w3_raw)
        y3_avx = (ctypes.c_float * n_rows)()
        y3_sca = (ctypes.c_float * n_rows)()
        st3 = SilqingSecdedStats(0, 0, 0)
        lib.silqing_avx512_gemv_3125bpw_rows(ctypes.byref(act), w3_c, s3_raw, y3_avx, 0, n_rows, ctypes.byref(st3))
        lib.silqing_scalar_gemv_3125bpw_rows(ctypes.byref(act), w3_c, s3_raw, y3_sca, 0, n_rows, ctypes.byref(st3))
        max_py_diff3 = max(abs(float(y3_avx[r]) - y3_ref[r]) for r in range(n_rows))
        check(all(f32_u32(y3_avx[r]) == f32_u32(y3_sca[r]) for r in range(n_rows)), "ctypes 3.125bpw AVX-512==Scalar 0-ULP")
        check(max_py_diff3 <= 1.0e-5, f"ctypes 3.125bpw vs Python FP64 diff={max_py_diff3:.3e} <= 1e-5")
        check(st3.sec_repaired == 0 and st3.ded_trapped == 0 and st3.safe_halt == 0, "0 syndrome misses on valid weights")

        # Negative control: inject 2-bit DED fault into row 3 and confirm SafeHalt trap
        w3_ded = bytearray(w3_raw)
        w3_ded[3 * n_grp128 * 48] ^= 0x05
        w3_ded_c = (ctypes.c_uint8 * len(w3_ded)).from_buffer(w3_ded)
        st3_ded = SilqingSecdedStats(0, 0, 0)
        lib.silqing_avx512_gemv_3125bpw_rows(ctypes.byref(act), w3_ded_c, s3_raw, y3_avx, 0, n_rows, ctypes.byref(st3_ded))
        check(st3_ded.ded_trapped == 1 and st3_ded.safe_halt == 1, "ctypes 3.125bpw 2-bit DED SafeHalt triggers")

        # 4.5 bpw parity check via ctypes
        w45_c = (ctypes.c_uint64 * (n_rows * n_grp32 * 2))()
        s45_c = (ctypes.c_uint16 * (n_rows * n_grp32))()
        y45_ref = [0.0] * n_rows
        for r in range(n_rows):
            acc_row = 0.0
            for g in range(n_grp32):
                sc_u16 = f32_to_fp16_u16(0.015 + 0.01 * abs(rng.uniform(-1.0, 1.0)))
                s45_c[r * n_grp32 + g] = sc_u16
                wsc = fp16_u16_to_f32(sc_u16)
                for h in range(2):
                    raw = 0
                    for k in range(16):
                        sv = rng.randint(-7, 7)
                        raw |= (sv & 0xF) << (k * 4)
                    enc = encode_secded_w64(raw)
                    w45_c[(r * n_grp32 + g) * 2 + h] = enc
                    for q in range(4):
                        wy = []
                        for k in range(4):
                            nib = (enc >> ((q * 4 + k) * 4)) & 0xF
                            sv = nib - 16 if nib >= 8 else nib
                            wy.append(float(sv) * wsc)
                        base = g * 32 + h * 16 + q * 4
                        s01, d01 = wy[0] + wy[1], wy[0] - wy[1]
                        s23, d23 = wy[2] + wy[3], wy[2] - wy[3]
                        acc_row += (
                            0.5 * (s01 + s23) * x_vec[base + 0]
                            + 0.5 * (d01 + d23) * x_vec[base + 1]
                            + 0.5 * (s01 - s23) * x_vec[base + 2]
                            + 0.5 * (d01 - d23) * x_vec[base + 3]
                        )
            y45_ref[r] = acc_row
        y45_avx = (ctypes.c_float * n_rows)()
        st45 = SilqingSecdedStats(0, 0, 0)
        lib.silqing_avx512_gemv_45bpw_rows(ctypes.byref(act), w45_c, s45_c, y45_avx, 0, n_rows, ctypes.byref(st45))
        max_py_diff45 = max(abs(float(y45_avx[r]) - y45_ref[r]) for r in range(n_rows))
        check(max_py_diff45 <= 1.0e-5, f"ctypes 4.5bpw vs Python FP64 diff={max_py_diff45:.3e} <= 1e-5")
        check(st45.sec_repaired == 0 and st45.ded_trapped == 0, "4.5bpw 0 syndrome misses")

        # 4. CUDA sm_86 Compile-Only + Full ptxas & SASS Audit (0 warnings, <=48 regs, 0 stack/spill, 0 LDL/STL)
        nvcc_flags = [
            "-arch=sm_86", "-O3", "-std=c++20", "--ptxas-options=-v",
            "--Werror", "all-warnings", "-Xcompiler", "-Wall,-Wextra,-Werror",
        ]
        r_nv_k = run_cmd(["nvcc", *nvcc_flags, "-c", str(TRACK_DIR / "silqing_kernels_sm86.cu"), "-o", str(kern_obj)])
        check(r_nv_k.returncode == 0, f"nvcc silqing_kernels_sm86.cu compile rc={r_nv_k.returncode}: {r_nv_k.stderr}")

        r_nv_b = run_cmd(["nvcc", *nvcc_flags, "-c", str(TRACK_DIR / "silqing_bench_sm86.cu"), "-o", str(bench_obj)])
        check(r_nv_b.returncode == 0, f"nvcc silqing_bench_sm86.cu compile rc={r_nv_b.returncode}: {r_nv_b.stderr}")

        r_link = run_cmd([
            "nvcc", "-arch=sm_86", "-O3", "-std=c++20", "-Xcompiler", "-Wall,-Wextra,-Werror,-pthread",
            str(bench_obj), str(avx_obj), "-lm", "-ldl", "-lpthread", "-o", str(bench_bin),
        ])
        check(r_link.returncode == 0, f"nvcc link silqing_bench_sm86 rc={r_link.returncode}: {r_link.stderr}")

        ptx_entries = re.findall(
            r"Function properties for ([^\n]+)\n\s+(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads\nptxas info\s+: Used (\d+) registers",
            r_nv_k.stderr,
        )
        check(len(ptx_entries) == 32, f"expected 32 compiled kernel entries, found {len(ptx_entries)}")
        max_regs = max((int(e[4]) for e in ptx_entries), default=999)
        max_stk = max((int(e[1]) for e in ptx_entries), default=999)
        max_ss = max((int(e[2]) for e in ptx_entries), default=999)
        max_sl = max((int(e[3]) for e in ptx_entries), default=999)
        check(max_regs <= 48, f"all kernels <= 48 regs (max={max_regs})")
        check(max_stk == 0 and max_ss == 0 and max_sl == 0, f"0 B stack/spill across all kernels (stk={max_stk}, st={max_ss}, ld={max_sl})")

        b_ptx_entries = re.findall(
            r"Function properties for ([^\n]+)\n\s+(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads\nptxas info\s+: Used (\d+) registers",
            r_nv_b.stderr,
        )
        b_max_regs = max((int(e[4]) for e in b_ptx_entries), default=999)
        b_max_stk = max((int(e[1]) for e in b_ptx_entries), default=999)
        b_max_ss = max((int(e[2]) for e in b_ptx_entries), default=999)
        b_max_sl = max((int(e[3]) for e in b_ptx_entries), default=999)
        check(len(b_ptx_entries) >= 32 and b_max_regs <= 48, f"all runtime+bench kernels <= 48 regs (cnt={len(b_ptx_entries)}, max={b_max_regs})")
        check(b_max_stk == 0 and b_max_ss == 0 and b_max_sl == 0, f"0 B stack/spill in bench kernels (stk={b_max_stk}, st={b_max_ss}, ld={b_max_sl})")

        r_sass = run_cmd(["cuobjdump", "--dump-sass", str(kern_obj)])
        check(r_sass.returncode == 0, "cuobjdump --dump-sass succeeded")
        ldl_cnt = len(re.findall(r"\bLDL\b", r_sass.stdout))
        stl_cnt = len(re.findall(r"\bSTL\b", r_sass.stdout))
        hmma_cnt = len(re.findall(r"\bHMMA\b", r_sass.stdout))
        lop3_cnt = len(re.findall(r"\bLOP3\b", r_sass.stdout))
        check(ldl_cnt == 0 and stl_cnt == 0, f"SASS LDL=0 STL=0 (got LDL={ldl_cnt} STL={stl_cnt})")
        check(hmma_cnt > 0 and lop3_cnt > 0, f"real sm_86 HMMA/LOP3 opcodes emitted (HMMA={hmma_cnt}, LOP3={lop3_cnt})")
        r_bsass = run_cmd(["cuobjdump", "--dump-sass", str(bench_obj)])
        check(r_bsass.returncode == 0, "cuobjdump --dump-sass bench_obj succeeded")
        b_ldl = len(re.findall(r"\bLDL\b", r_bsass.stdout))
        b_stl = len(re.findall(r"\bSTL\b", r_bsass.stdout))
        check(b_ldl == 0 and b_stl == 0, f"bench SASS LDL=0 STL=0 (got LDL={b_ldl} STL={b_stl})")

        # 5. Bare-Metal C++20 Bench CPU Self-Test + R5 CLI Refusal Controls
        r_bcpu = run_cmd([str(bench_bin), "--cpu-selftest"])
        check(r_bcpu.returncode == 0, f"silqing_bench_sm86 --cpu-selftest rc={r_bcpu.returncode}: {r_bcpu.stderr}")
        b_json = json.loads(r_bcpu.stdout.strip())
        check(b_json.get("status") == "PASS" and b_json.get("fails") == 0, "bench --cpu-selftest PASS")
        check(1705 <= int(b_json.get("hot_exit45", 0)) <= 1850, f"Exit45 hot slots in [1705,1850]: {b_json.get('hot_exit45')}")
        check(1705 <= int(b_json.get("hot_soa", 0)) <= 1850, f"SoA hot slots in [1705,1850]: {b_json.get('hot_soa')}")
        check(1705 <= int(b_json.get("hot_h1", 0)) <= 1850, f"H1 hot slots in [1705,1850]: {b_json.get('hot_h1')}")
        check(float(b_json.get("exit45_vram_gib", 99.0)) <= 6.200, "Exit45 total VRAM <= 6.200 GiB")
        check(int(b_json.get("small_backbone_bytes", 0)) == 78076416, "small_backbone == 78,076,416 B")

        for bad_args in (
            ["--unknown-flag"],
            ["--tokens", "0"],
            ["--tokens", "12abc"],
            ["--batch", "17"],
            ["--selftest-gpu"],
        ):
            r_bad = run_cmd([str(bench_bin), *bad_args])
            check(r_bad.returncode != 0, f"CLI rejects {bad_args} under CUDA_VISIBLE_DEVICES=''")

        print(
            f"S185_CPU_TEST_SUMMARY: passes={passes} fails={fails} "
            f"kernels={len(ptx_entries)} max_regs={max_regs} stack=0 spill=0 "
            f"sass_ldl={ldl_cnt} sass_stl={stl_cnt} "
            f"avx512_3bpw_fp64_diff={max_py_diff3:.3e} avx512_45bpw_fp64_diff={max_py_diff45:.3e} "
            f"hot_exit45={b_json.get('hot_exit45')} hot_soa={b_json.get('hot_soa')} hot_h1={b_json.get('hot_h1')}"
        )

    return 0 if fails == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
