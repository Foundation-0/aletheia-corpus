#!/usr/bin/env python3
"""Pure-CPU deterministic test suite for Track S232 (Silqing-2.0).

Zero bare asserts, zero GPU dependency, 3x -I bit-identical output.
Tests C11 AVX-512/AVX2 S216 hardening via direct ctypes FFI, SWAR127 domain
guards, H_8 x Had.16.3 integer orthogonality & packing bijection, C++ arena &
host selftests, and the full verify_s232_silqing_v2.py --cpu-selftest suite.
"""

from __future__ import annotations

import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
BUILD_DIR = Path("/tmp/s232_build")


class CpuTestError(RuntimeError):
    pass


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise CpuTestError(msg)


def _ensure_cpu_build() -> tuple[Path, Path]:
    so_path = BUILD_DIR / "libsilqing_avx512.so"
    bench_path = BUILD_DIR / "silqing_bench_sm86"
    if not so_path.is_file() or not bench_path.is_file():
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        if "/opt/cuda/bin" not in env.get("PATH", "").split(":") and Path("/opt/cuda/bin/nvcc").is_file():
            env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
        r = subprocess.run(
            ["make", "-C", str(TRACK_DIR), "all"],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        _req(r.returncode == 0, f"make all failed: {(r.stdout + r.stderr)[-800:]}")
    return so_path, bench_path


def _test_c11_avx512_ffi(so_path: Path) -> dict[str, Any]:
    lib = ctypes.CDLL(str(so_path))

    # 1. CPU ISA detection
    lib.silqing_s216_cpu_features.argtypes = [ctypes.POINTER(ctypes.c_int)] * 3
    lib.silqing_s216_cpu_features.restype = ctypes.c_int
    has_avx2 = ctypes.c_int(0)
    has_bw = ctypes.c_int(0)
    has_vnni = ctypes.c_int(0)
    rc = lib.silqing_s216_cpu_features(ctypes.byref(has_avx2), ctypes.byref(has_bw), ctypes.byref(has_vnni))
    _req(rc == 0, f"cpu_features rc={rc}")

    # 2. 16x16 i32 transpose (bit-exact + aliasing fail-closed)
    lib.silqing_s216_transpose_16x16_i32.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_int)]
    lib.silqing_s216_transpose_16x16_i32.restype = ctypes.c_int
    src = (ctypes.c_int32 * 256)(*[((r * 37 - c * 19 + 11) ^ (r * c)) for r in range(16) for c in range(16)])
    dst = (ctypes.c_int32 * 256)()
    used_avx2 = ctypes.c_int(0)
    _req(lib.silqing_s216_transpose_16x16_i32(src, dst, ctypes.byref(used_avx2)) == 0, "transpose failed")
    for r in range(16):
        for c in range(16):
            _req(dst[c * 16 + r] == src[r * 16 + c], f"transpose mismatch at ({r},{c})")
    _req(lib.silqing_s216_transpose_16x16_i32(src, src, None) == -1, "aliasing transpose must fail with -1")

    # 3. u <= 128 VPMADDUBSW saturation domain guard
    lib.silqing_s216_guard_u8_maddubs_domain.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.silqing_s216_guard_u8_maddubs_domain.restype = ctypes.c_int
    u_ok = (ctypes.c_uint8 * 32)(*([128] * 32))
    u_bad = (ctypes.c_uint8 * 32)(*([128] * 31 + [129]))
    _req(lib.silqing_s216_guard_u8_maddubs_domain(u_ok, 32) == 0, "u=128 should pass guard")
    _req(lib.silqing_s216_guard_u8_maddubs_domain(u_bad, 32) == -2, "u=129 must return -2")
    _req(lib.silqing_s216_guard_u8_maddubs_domain(u_ok, 15) == -1, "non-multiple-of-16 must return -1")

    # 4. Split-scale16 u8*s8 parity across scalar / AVX2 / AVX-512BW / AVX-512 VNNI + u=129 fail-closed
    sig = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_int, ctypes.POINTER(ctypes.c_int64),
    ]
    for fn in (
        lib.silqing_s216_split_scale16_u8s8_scalar,
        lib.silqing_s216_split_scale16_u8s8_avx2_guarded,
        lib.silqing_s216_split_scale16_u8s8_avx512bw_guarded,
        lib.silqing_s216_split_scale16_u8s8_avx512vnni,
    ):
        fn.argtypes = sig
        fn.restype = ctypes.c_int

    n_len = 128
    u_vals = [(i * 17 + 5) % 129 for i in range(n_len)]
    s_vals = [((i * 29 + 13) % 255) - 127 for i in range(n_len)]
    u_sc_vals = [3 + (g % 7) for g in range(n_len // 16)]
    s_sc_vals = [-5 + 2 * (g % 6) for g in range(n_len // 16)]

    ref_exact = 0
    for g in range(n_len // 16):
        gsum = sum(u_vals[g * 16 + j] * s_vals[g * 16 + j] for j in range(16))
        ref_exact += gsum * u_sc_vals[g] * s_sc_vals[g]

    u_c = (ctypes.c_uint8 * n_len)(*u_vals)
    s_c = (ctypes.c_int8 * n_len)(*s_vals)
    usc_c = (ctypes.c_int16 * (n_len // 16))(*u_sc_vals)
    ssc_c = (ctypes.c_int16 * (n_len // 16))(*s_sc_vals)

    out_sc = ctypes.c_int64(0)
    _req(lib.silqing_s216_split_scale16_u8s8_scalar(u_c, usc_c, s_c, ssc_c, n_len, ctypes.byref(out_sc)) == 0, "scalar fail")
    _req(out_sc.value == ref_exact, f"scalar {out_sc.value} != {ref_exact}")

    out_a2 = ctypes.c_int64(0)
    _req(lib.silqing_s216_split_scale16_u8s8_avx2_guarded(u_c, usc_c, s_c, ssc_c, n_len, ctypes.byref(out_a2)) == 0, "avx2 fail")
    _req(out_a2.value == ref_exact, f"avx2 {out_a2.value} != {ref_exact}")

    out_bw = ctypes.c_int64(0)
    _req(lib.silqing_s216_split_scale16_u8s8_avx512bw_guarded(u_c, usc_c, s_c, ssc_c, n_len, ctypes.byref(out_bw)) == 0, "bw fail")
    _req(out_bw.value == ref_exact, f"bw {out_bw.value} != {ref_exact}")

    out_vn = ctypes.c_int64(0)
    _req(lib.silqing_s216_split_scale16_u8s8_avx512vnni(u_c, usc_c, s_c, ssc_c, n_len, ctypes.byref(out_vn)) == 0, "vnni fail")
    _req(out_vn.value == ref_exact, f"vnni {out_vn.value} != {ref_exact}")

    # Adversarial u=129 saturation case: AVX2 & AVX-512BW MUST fail closed with rc=-2 and out=0!
    u_sat_vals = list(u_vals)
    s_sat_vals = list(s_vals)
    u_sat_vals[0] = 129
    u_sat_vals[1] = 255
    s_sat_vals[0] = -128
    s_sat_vals[1] = -128
    ref_sat = 0
    for g in range(n_len // 16):
        gsum = sum(u_sat_vals[g * 16 + j] * s_sat_vals[g * 16 + j] for j in range(16))
        ref_sat += gsum * u_sc_vals[g] * s_sc_vals[g]
    u_sat_c = (ctypes.c_uint8 * n_len)(*u_sat_vals)
    s_sat_c = (ctypes.c_int8 * n_len)(*s_sat_vals)

    out_a2_sat = ctypes.c_int64(999)
    rc_a2_sat = lib.silqing_s216_split_scale16_u8s8_avx2_guarded(u_sat_c, usc_c, s_sat_c, ssc_c, n_len, ctypes.byref(out_a2_sat))
    _req(rc_a2_sat == -2 and out_a2_sat.value == 0, f"avx2 sat rc={rc_a2_sat} val={out_a2_sat.value}")

    out_bw_sat = ctypes.c_int64(999)
    rc_bw_sat = lib.silqing_s216_split_scale16_u8s8_avx512bw_guarded(u_sat_c, usc_c, s_sat_c, ssc_c, n_len, ctypes.byref(out_bw_sat))
    _req(rc_bw_sat == -2 and out_bw_sat.value == 0, f"bw sat rc={rc_bw_sat} val={out_bw_sat.value}")

    out_vn_sat = ctypes.c_int64(0)
    _req(lib.silqing_s216_split_scale16_u8s8_avx512vnni(u_sat_c, usc_c, s_sat_c, ssc_c, n_len, ctypes.byref(out_vn_sat)) == 0, "vnni sat fail")
    _req(out_vn_sat.value == ref_sat, f"vnni sat {out_vn_sat.value} != {ref_sat}")

    # 5. GF(2^61-1) Freivalds 64/64
    lib.silqing_s216_run_freivalds_audit.argtypes = [ctypes.POINTER(ctypes.c_int)] * 5
    lib.silqing_s216_run_freivalds_audit.restype = ctypes.c_int
    f_clean = ctypes.c_int(0)
    f_det = ctypes.c_int(0)
    f_tot = ctypes.c_int(0)
    f_u129 = ctypes.c_int(0)
    f_tr = ctypes.c_int(0)
    rc_f = lib.silqing_s216_run_freivalds_audit(
        ctypes.byref(f_clean), ctypes.byref(f_det), ctypes.byref(f_tot), ctypes.byref(f_u129), ctypes.byref(f_tr)
    )
    _req(rc_f == 0 and f_clean.value == 1 and f_det.value == 64 and f_tot.value == 64 and f_u129.value == -2 and f_tr.value == 1,
         f"freivalds audit fail: rc={rc_f} clean={f_clean.value} det={f_det.value}/{f_tot.value} u129={f_u129.value} tr={f_tr.value}")

    # 6. H_8 x Had.16.3 KV orthogonality & bit-pack bijection
    lib.silqing_kv_h8_had163_selftest.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int)]
    lib.silqing_kv_h8_had163_selftest.restype = ctypes.c_int
    kv_err = ctypes.c_double(1.0)
    kv_bij = ctypes.c_int(0)
    rc_kv = lib.silqing_kv_h8_had163_selftest(ctypes.byref(kv_err), ctypes.byref(kv_bij))
    _req(rc_kv == 0 and kv_err.value == 0.0 and kv_bij.value == 1, f"kv selftest fail: rc={rc_kv} err={kv_err.value} bij={kv_bij.value}")

    # 7. SWAR127 domain guards + canonical tree reduce
    lib.silqing_swar127_in_domain_u64.argtypes = [ctypes.c_uint64]
    lib.silqing_swar127_in_domain_u64.restype = ctypes.c_int
    lib.silqing_swar127_negate_u64_checked.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    lib.silqing_swar127_negate_u64_checked.restype = ctypes.c_int
    _req(lib.silqing_swar127_in_domain_u64(0x010203040506077F) == 1, "valid swar127 rejected")
    _req(lib.silqing_swar127_in_domain_u64(0x010203000506077F) == 0, "zero byte must be out of domain")
    _req(lib.silqing_swar127_in_domain_u64(0x800203040506077F) == 0, "0x80 byte must be out of domain")
    neg_out = ctypes.c_uint64(123)
    _req(lib.silqing_swar127_negate_u64_checked(0x800203040506077F, ctypes.byref(neg_out)) == -1 and neg_out.value == 0, "swar127 oob fail-closed")
    _req(lib.silqing_swar127_negate_u64_checked(0x0101010101010101, ctypes.byref(neg_out)) == 0 and neg_out.value == 0xFFFFFFFFFFFFFFFF, "swar127 neg exact")

    lib.silqing_canonical_tree_reduce_128_c.argtypes = [ctypes.c_void_p]
    lib.silqing_canonical_tree_reduce_128_c.restype = ctypes.c_float
    f128 = (ctypes.c_float * 128)(*[1.0] * 128)
    _req(lib.silqing_canonical_tree_reduce_128_c(f128) == 128.0, "tree reduce 128 mismatch")

    return {
        "avx2_sat_guard_rc": rc_a2_sat,
        "avx512bw_sat_guard_rc": rc_bw_sat,
        "cpu_features": {"avx2": has_avx2.value, "avx512bw": has_bw.value, "avx512vnni": has_vnni.value},
        "freivalds_detected": f_det.value,
        "freivalds_total": f_tot.value,
        "kv_h8_had163_ortho_err": kv_err.value,
        "kv_pack_bijection_ok": kv_bij.value == 1,
        "swar127_checked": True,
        "transpose_16x16_used_avx2": used_avx2.value == 1,
        "vnni_sat_exact": out_vn_sat.value == ref_sat,
    }


def main() -> int:
    so_path, bench_path = _ensure_cpu_build()
    ffi_res = _test_c11_avx512_ffi(so_path)

    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    r_cpp = subprocess.run([str(bench_path), "--cpu-selftest"], env=env, capture_output=True, text=True, check=False)
    _req(r_cpp.returncode == 0, f"bench --cpu-selftest rc={r_cpp.returncode}: {r_cpp.stdout + r_cpp.stderr}")
    cpp_j = json.loads(r_cpp.stdout.strip().splitlines()[-1])
    _req(cpp_j.get("status") == "PASS" and int(cpp_j.get("fails", -1)) == 0, f"bench --cpu-selftest json fail: {cpp_j}")

    r_ver = subprocess.run(
        [sys.executable, "-I", "-B", str(TRACK_DIR / "verify_s232_silqing_v2.py"), "--cpu-selftest"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    _req(r_ver.returncode == 0, f"verify --cpu-selftest fail: {(r_ver.stdout + r_ver.stderr)[-1200:]}")
    ver_j = json.loads(r_ver.stdout.strip().splitlines()[-1])
    _req(ver_j.get("status") == "PASS" and int(ver_j.get("r5_probes_blocked", 0)) >= 64, f"unexpected ver_j: {ver_j}")

    out = {
        "c11_ffi": ffi_res,
        "cpp_cpu_selftest": "PASS",
        "r5_probes_blocked": int(ver_j["r5_probes_blocked"]),
        "status": "PASS",
        "verify_cpu_selftest": "PASS",
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
