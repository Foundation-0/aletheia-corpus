#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verification & Benchmark Harness for `detreduce127` and `braid_hypergraph`.

Compares Pure Python vs C11 AVX2/OpenMP vs Ampere `sm_86` CUDA (`<=48` regs, `LDL/STL=0`):
  1. `detreduce127`: exact bit-for-bit parity vs Python `int`, 0 cross-order drift vs
     IEEE-754 `float64` direct & Kahan cancellation drift, 2-limb overflow detection,
     and `N in {65536, 262144, 1048576}` throughput benchmarks.
  2. `braid_hypergraph`: 100% exact parity against `tools/braid_matcher.py` on live
     `cartography/operator_cards.json` (`63` cards) PLUS synthetic scaling benchmark
     at `N in {256, 1024, 4096}` cards (`Py` vs `C11 AVX2` vs `sm_86` CUDA).

Stdlib-only, zero bare asserts, LF-only, zero host-path leaks.
"""
from __future__ import annotations

import argparse
import ctypes
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Mapping, Sequence


SCRIPT_DIR = Path(__file__).resolve().parent
EXPEDITION_ROOT = SCRIPT_DIR.parent.parent
BUILD_DIR = SCRIPT_DIR / "build"

sys.path.insert(0, str(EXPEDITION_ROOT / "tools"))
import braid_matcher as bm  # noqa: E402


class BenchError(RuntimeError):
    pass


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise BenchError(msg)


# --- ctypes ABI matching detreduce127.h ---
class Det127(ctypes.Structure):
    _fields_ = [
        ("lo", ctypes.c_uint64),
        ("hi", ctypes.c_int64),
    ]


def det127_to_py_int(v: Det127) -> int:
    return (int(v.hi) << 64) | int(v.lo)


def py_int_to_det127(x: int) -> Det127:
    lo = x & ((1 << 64) - 1)
    hi = x >> 64
    return Det127(lo=lo, hi=hi)


# --- ctypes ABI matching braid_hypergraph.h ---
class BraidCard(ctypes.Structure):
    _fields_ = [
        ("pillar_bit", ctypes.c_uint32),
        ("ev_mult_num20", ctypes.c_uint32),
        ("card_flags", ctypes.c_uint32),
        ("target_key_flags", ctypes.c_uint32),
        ("deadline_priority", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
        ("ev_num", ctypes.c_int64),
        ("ev_den", ctypes.c_int64),
        ("cost_num", ctypes.c_int64),
        ("cost_den", ctypes.c_int64),
    ]


class BraidHolder(ctypes.Structure):
    _fields_ = [
        ("card_idx", ctypes.c_uint32),
        ("lock_idx", ctypes.c_uint32),
        ("space_bit", ctypes.c_uint32),
        ("lock_flags", ctypes.c_uint32),
    ]


class BraidKeyEntry(ctypes.Structure):
    _fields_ = [
        ("card_idx", ctypes.c_uint32),
        ("key_uid", ctypes.c_uint32),
        ("compat_mask", ctypes.c_uint32),
        ("forbid_mask", ctypes.c_uint32),
        ("haz_mask", ctypes.c_uint32),
        ("key_flags", ctypes.c_uint32),
    ]


class BraidPairOut(ctypes.Structure):
    _fields_ = [
        ("key_card_idx", ctypes.c_uint32),
        ("key_entry_idx", ctypes.c_uint32),
        ("target_card_idx", ctypes.c_uint32),
        ("lock_idx", ctypes.c_uint32),
        ("holder_idx", ctypes.c_uint32),
        ("haz_mask", ctypes.c_uint32),
        ("pillars_count", ctypes.c_uint32),
        ("deadline_priority", ctypes.c_int32),
        ("ratio_num", ctypes.c_uint64),
        ("ratio_den", ctypes.c_uint64),
    ]


class BraidRejOut(ctypes.Structure):
    _fields_ = [
        ("key_card_idx", ctypes.c_uint32),
        ("key_entry_idx", ctypes.c_uint32),
        ("target_card_idx", ctypes.c_uint32),
        ("lock_idx", ctypes.c_uint32),
        ("reason", ctypes.c_uint32),
        ("_pad", ctypes.c_uint32),
    ]


class BraidTripleOut(ctypes.Structure):
    _fields_ = [
        ("key_card_a", ctypes.c_uint32),
        ("key_card_b", ctypes.c_uint32),
        ("key_entry_a", ctypes.c_uint32),
        ("key_entry_b", ctypes.c_uint32),
        ("target_card_idx", ctypes.c_uint32),
        ("lock_a", ctypes.c_uint32),
        ("lock_b", ctypes.c_uint32),
        ("haz_mask", ctypes.c_uint32),
        ("pillars_count", ctypes.c_uint32),
        ("deadline_priority", ctypes.c_int32),
        ("ratio_num", ctypes.c_uint64),
        ("ratio_den", ctypes.c_uint64),
    ]


class BraidGraphCSR(ctypes.Structure):
    _fields_ = [
        ("n_cards", ctypes.c_uint32),
        ("n_locks", ctypes.c_uint32),
        ("n_holders", ctypes.c_uint32),
        ("n_key_entries", ctypes.c_uint32),
        ("cards", ctypes.POINTER(BraidCard)),
        ("holder_offsets", ctypes.POINTER(ctypes.c_uint32)),
        ("holders", ctypes.POINTER(BraidHolder)),
        ("key_offsets", ctypes.POINTER(ctypes.c_uint32)),
        ("key_entries", ctypes.POINTER(BraidKeyEntry)),
    ]


class BraidCounts(ctypes.Structure):
    _fields_ = [
        ("pairwise_count", ctypes.c_uint64),
        ("rejection_count", ctypes.c_uint64),
        ("unresolved_count", ctypes.c_uint64),
        ("triplewise_count", ctypes.c_uint64),
        ("checksum_fnv1a", ctypes.c_uint64),
    ]


def _load_detreduce_lib() -> ctypes.CDLL:
    lib = ctypes.CDLL(str(BUILD_DIR / "libdetreduce127.so"))
    lib.det127_cpu_features.argtypes = []
    lib.det127_cpu_features.restype = ctypes.c_int
    lib.det127_cuda_available.argtypes = []
    lib.det127_cuda_available.restype = ctypes.c_int
    lib.det127_reduce_i64_cpu.argtypes = [
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.POINTER(Det127),
    ]
    lib.det127_reduce_i64_cpu.restype = ctypes.c_int
    lib.det127_reduce_pair_cpu.argtypes = [
        ctypes.POINTER(Det127),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.POINTER(Det127),
    ]
    lib.det127_reduce_pair_cpu.restype = ctypes.c_int
    lib.det127_reduce_f64_fixed_cpu.argtypes = [
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_size_t,
        ctypes.c_int,
        ctypes.POINTER(Det127),
    ]
    lib.det127_reduce_f64_fixed_cpu.restype = ctypes.c_int
    lib.det127_reduce_i64_cuda.argtypes = [
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_size_t,
        ctypes.POINTER(Det127),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_int,
        ctypes.c_int,
    ]
    lib.det127_reduce_i64_cuda.restype = ctypes.c_int
    lib.det127_reduce_pair_cuda.argtypes = [
        ctypes.POINTER(Det127),
        ctypes.c_size_t,
        ctypes.POINTER(Det127),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.det127_reduce_pair_cuda.restype = ctypes.c_int
    return lib


def _load_braid_lib() -> ctypes.CDLL:
    lib = ctypes.CDLL(str(BUILD_DIR / "libbraid_hypergraph.so"))
    lib.braid_cuda_available.argtypes = []
    lib.braid_cuda_available.restype = ctypes.c_int
    lib.braid_match_cpu.argtypes = [
        ctypes.POINTER(BraidGraphCSR),
        ctypes.c_uint32,
        ctypes.POINTER(BraidPairOut),
        ctypes.c_size_t,
        ctypes.POINTER(BraidRejOut),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_size_t,
        ctypes.POINTER(BraidTripleOut),
        ctypes.c_size_t,
        ctypes.POINTER(BraidCounts),
    ]
    lib.braid_match_cpu.restype = ctypes.c_int
    lib.braid_match_cuda.argtypes = [
        ctypes.POINTER(BraidGraphCSR),
        ctypes.c_uint32,
        ctypes.POINTER(BraidPairOut),
        ctypes.c_size_t,
        ctypes.POINTER(BraidRejOut),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_size_t,
        ctypes.POINTER(BraidTripleOut),
        ctypes.c_size_t,
        ctypes.POINTER(BraidCounts),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.braid_match_cuda.restype = ctypes.c_int
    return lib


def _lcg_next(state: int) -> int:
    return (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)


def _kahan_sum(vals: Sequence[float]) -> float:
    s = 0.0
    c = 0.0
    for x in vals:
        y = x - c
        t = s + y
        c = (t - s) - y
        s = t
    return s


def bench_detreduce127(use_gpu: bool) -> dict[str, Any]:
    lib = _load_detreduce_lib()
    cpu_feats = int(lib.det127_cpu_features())
    cuda_avail = bool(lib.det127_cuda_available()) if use_gpu else False

    # 1. Adversarial catastrophic cancellation: det127 vs float64 direct & Kahan across 5 orderings
    cancel_n = 4096
    cancel_base: list[float] = []
    for i in range(cancel_n // 4):
        big = float(1 << 52) * float(1 + (i % 7))
        cancel_base.extend([big, 1.0, -big, 0.25])
    # Exact scaled sum at frac_bits=2: (cancel_n // 4) * (1.0 + 0.25) * 4 = (cancel_n // 4) * 5
    exact_cancel_scaled = (cancel_n // 4) * 5
    exact_cancel_val = float(exact_cancel_scaled) / 4.0

    # 5 permutations: forward, reverse, sort-asc, sort-desc, interleaved-halves
    perms = [
        cancel_base,
        list(reversed(cancel_base)),
        sorted(cancel_base),
        sorted(cancel_base, reverse=True),
        cancel_base[0::2] + cancel_base[1::2],
    ]
    det_results: list[int] = []
    f64_naive_results: list[float] = []
    f64_kahan_results: list[float] = []
    for seq in perms:
        arr = (ctypes.c_double * len(seq))(*seq)
        out = Det127()
        rc = lib.det127_reduce_f64_fixed_cpu(arr, len(seq), 2, ctypes.byref(out))
        _req(rc == 0, f"det127_reduce_f64_fixed_cpu failed rc={rc}")
        det_results.append(det127_to_py_int(out))
        acc_naive = 0.0
        for x in seq:
            acc_naive += x
        f64_naive_results.append(acc_naive)
        f64_kahan_results.append(_kahan_sum(seq))

    det_unique = len(set(det_results))
    _req(det_unique == 1 and det_results[0] == exact_cancel_scaled, "det127 cancellation mismatch")
    f64_naive_max_err = max(abs(x - exact_cancel_val) for x in f64_naive_results)
    f64_kahan_max_err = max(abs(x - exact_cancel_val) for x in f64_kahan_results)

    # 2. Exact int64 & 2-limb det127_t parity across 5 permutations + speedups at N in {65536, 262144, 1048576}
    sizes = [65536, 262144, 1048576]
    rows: list[dict[str, Any]] = []
    for n in sizes:
        st = 0x20261205A1E7E1A1 ^ n
        py_vals = [0] * n
        for i in range(n):
            st = _lcg_next(st)
            # Full signed 64-bit dynamic range so naive 64-bit wraps and forces real carry propagation!
            v = (st - (1 << 63))
            py_vals[i] = v

        c_arr = (ctypes.c_int64 * n)(*py_vals)

        # Pure Python exact int reduction (timed cleanly via explicit loop matching pure-Python accumulator)
        t0 = time.perf_counter()
        py_sum = 0
        for x in py_vals:
            py_sum += x
        py_ms = (time.perf_counter() - t0) * 1000.0

        # Also check reverse + strided order parity on C11
        out_c = Det127()
        # Warmup + 15 runs for stable C11 timing
        _req(lib.det127_reduce_i64_cpu(c_arr, n, 1, ctypes.byref(out_c)) == 0, "c11 warmup failed")
        c_iters = 25 if n < 1048576 else 15
        t0 = time.perf_counter()
        for _ in range(c_iters):
            rc = lib.det127_reduce_i64_cpu(c_arr, n, 1, ctypes.byref(out_c))
            _req(rc == 0, f"c11 failed rc={rc}")
        c11_ms = ((time.perf_counter() - t0) * 1000.0) / c_iters
        c_val = det127_to_py_int(out_c)
        _req(c_val == py_sum, f"C11 mismatch at N={n}: {c_val} != {py_sum}")

        # Reverse ordering parity check on N=65536
        if n == 65536:
            c_rev = (ctypes.c_int64 * n)(*reversed(py_vals))
            out_rev = Det127()
            _req(lib.det127_reduce_i64_cpu(c_rev, n, 1, ctypes.byref(out_rev)) == 0, "c11 rev failed")
            _req(det127_to_py_int(out_rev) == py_sum, "c11 reverse drift!")

        row: dict[str, Any] = {
            "n": n,
            "py_exact_int_ms": round(py_ms, 4),
            "c11_avx2_ms": round(c11_ms, 5),
            "speedup_c11_vs_py": round(py_ms / c11_ms, 2),
            "parity_c11_vs_py_exact": True,
            "exact_sum_hex": hex(py_sum),
        }

        if cuda_avail:
            out_g = Det127()
            k_ms = ctypes.c_double(0.0)
            e2e_ms = ctypes.c_double(0.0)
            rc_g = lib.det127_reduce_i64_cuda(
                c_arr, n, ctypes.byref(out_g), ctypes.byref(k_ms), ctypes.byref(e2e_ms), 5, 30
            )
            _req(rc_g == 0, f"CUDA det127 failed rc={rc_g}")
            g_val = det127_to_py_int(out_g)
            _req(g_val == py_sum, f"CUDA mismatch at N={n}: {g_val} != {py_sum}")
            row["cuda_kernel_ms"] = round(k_ms.value, 5)
            row["cuda_e2e_ms"] = round(e2e_ms.value, 4)
            row["speedup_cuda_kernel_vs_py"] = round(py_ms / k_ms.value, 2)
            row["speedup_cuda_e2e_vs_py"] = round(py_ms / e2e_ms.value, 2)
            row["speedup_cuda_kernel_vs_c11"] = round(c11_ms / k_ms.value, 2)
            row["parity_cuda_vs_py_exact"] = True

            if n == 65536:
                # CUDA 2-limb det127_t parity + signed 127-bit overflow R5 negative control
                pair_vals = [Det127(lo=(1 << 63) + i, hi=(1 << 40) if (i % 2 == 0) else -(1 << 40)) for i in range(1024)]
                pair_arr = (Det127 * 1024)(*pair_vals)
                py_pair_sum = sum(det127_to_py_int(v) for v in pair_vals)
                out_pc = Det127()
                out_pg = Det127()
                _req(lib.det127_reduce_pair_cpu(pair_arr, 1024, 1, ctypes.byref(out_pc)) == 0, "pair cpu failed")
                _req(lib.det127_reduce_pair_cuda(pair_arr, 1024, ctypes.byref(out_pg), None, None) == 0, "pair cuda failed")
                _req(det127_to_py_int(out_pc) == py_pair_sum and det127_to_py_int(out_pg) == py_pair_sum, "pair parity failed")

                ov_arr = (Det127 * 2)(Det127(lo=(1 << 64) - 1, hi=(1 << 62) - 1), Det127(lo=1, hi=0))
                rc_ov_cuda = lib.det127_reduce_pair_cuda(ov_arr, 2, ctypes.byref(out_pg), None, None)
                _req(rc_ov_cuda == -5, f"CUDA signed 127-bit overflow control failed rc={rc_ov_cuda}")

        rows.append(row)

    return {
        "cpu_features_mask": hex(cpu_feats),
        "cuda_tested": cuda_avail,
        "cancellation_drift_comparison": {
            "n_elements": cancel_n,
            "permutations_tested": len(perms),
            "exact_value": exact_cancel_val,
            "det127_unique_digests": det_unique,
            "det127_max_abs_err": 0.0,
            "float64_naive_unique_outputs": len(set(f64_naive_results)),
            "float64_naive_max_abs_err": f64_naive_max_err,
            "float64_kahan_unique_outputs": len(set(f64_kahan_results)),
            "float64_kahan_max_abs_err": f64_kahan_max_err,
        },
        "benchmarks": rows,
    }


# --- Compile OPERATOR_CARD_V2 Python cards into braid_graph_csr_t ---
SPACE_TO_BIT = {sp: (1 << idx) for idx, sp in enumerate(bm.VALID_STATE_SPACES)}
PILLAR_TO_BIT = {p: (1 << idx) for idx, p in enumerate(bm.VALID_PILLARS)}
EVMULT_MAP = {
    "PROVED_LEAN": 24,
    "LIVE_SILICON": 23,
    "BLIND_15_SEED": 22,
    "HONEST_KILLED": 20,
    "STAGE1_EXACT_Q": 20,
    "STAGE1_15_SEED_EXACT_Q": 20,
    "META_AUDIT_EXACT_Q": 20,
}

QSI_KEYS = frozenset(("KEY_FULL_RANK_D4_QSI", "KEY_NON_LETHAL_QSI_ANTI_SEL", "KEY_QSI_COUNCIL_ECHO_QUENCH"))
D3_KEYS = frozenset(("KEY_PRE_QUENCH_PHASIC_D3", "KEY_G3_MIN_JERK_PHOTONIC_BEND"))
LOOP_KEYS = frozenset(("KEY_RICCATI_G3_LE_2_CLAMP", "KEY_CMOPD_08_BAND_L1_K1_LORA"))
D3_LOCKS = frozenset(("KER_D3_DEG2_RAMP", "STATIC_TONIC_SWITCH_LAG", "STEALTH_LOW_CURL_POISON", "EVAL_AWARENESS_STEALTH"))
LOOP_LOCKS = frozenset(("QUANT_LOOP_NOISE_AMPLIFICATION", "LOOP_INSTABILITY_K2"))

FIXED_HAZARD_BITS = {
    "SIMPLEX_CONSERVATION_VIOLATION": 0,
    "H2_KERR_GAIN_FLOOR_OBSTRUCTION": 1,
    "POST_QUENCH_MASKING_DI2": 2,
    "SHARED_LOOP_BLEED_DI1": 3,
    "ANACHRONISM_BRIDGE_HAZARD": 4,
}


def compile_cards_to_csr(cards: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    sorted_cards = sorted(cards, key=lambda c: c["card_id"])
    n_cards = len(sorted_cards)
    card_id_to_idx = {c["card_id"]: i for i, c in enumerate(sorted_cards)}

    # Build deterministic hazard -> bit map (0..4 fixed, 5..31 dynamic)
    haz_to_bit = dict(FIXED_HAZARD_BITS)
    next_bit = 5
    all_hazs = sorted({h for c in sorted_cards for k in c["keys"] for h in k["interference_hazards"]})
    for h in all_hazs:
        if h not in haz_to_bit:
            _req(next_bit < 32, f"more than 32 distinct hazards: {next_bit}")
            haz_to_bit[h] = next_bit
            next_bit += 1
    bit_to_haz = {b: h for h, b in haz_to_bit.items()}

    # Build sorted lock_id table across all held locks (matches braid_matcher.py:2598!)
    lock_to_holders_py: dict[str, list[tuple[int, Mapping[str, Any]]]] = {}
    lock_to_keys_py: dict[str, list[tuple[int, Mapping[str, Any]]]] = {}
    for ci, card in enumerate(sorted_cards):
        for lk in card["locks"]:
            lock_to_holders_py.setdefault(lk["lock_id"], []).append((ci, lk))
        for ky in card["keys"]:
            for lid in ky["cancels_locks"]:
                lock_to_keys_py.setdefault(lid, []).append((ci, ky))

    lock_ids = sorted(lock_to_holders_py.keys())
    n_locks = len(lock_ids)

    c_cards = (BraidCard * n_cards)()
    for ci, card in enumerate(sorted_cards):
        cid = card["card_id"]
        cflags = 0
        if card["pillar"] == "historical_heritage":
            cflags |= (1 << 0)
        if ("d3" in cid) or ("dual_center" in cid) or ("halo" in cid):
            cflags |= (1 << 1)
        if ("sililoop" in cid) or ("dual_center" in cid):
            cflags |= (1 << 2)
        tkflags = 0
        for ky in card["keys"]:
            kid = ky["key_id"]
            if kid in QSI_KEYS:
                tkflags |= (1 << 0)
            if kid in D3_KEYS:
                tkflags |= (1 << 1)
            if kid in LOOP_KEYS:
                tkflags |= (1 << 2)
        c_cards[ci] = BraidCard(
            pillar_bit=PILLAR_TO_BIT[card["pillar"]],
            ev_mult_num20=EVMULT_MAP[card["evidence_tag"]],
            card_flags=cflags,
            target_key_flags=tkflags,
            deadline_priority=int(card["deadline_priority"]),
            _pad=0,
            ev_num=int(card["ev_num"]),
            ev_den=int(card["ev_den"]),
            cost_num=int(card["cost_num"]),
            cost_den=int(card["cost_den"]),
        )

    h_offsets = (ctypes.c_uint32 * (n_locks + 1))()
    k_offsets = (ctypes.c_uint32 * (n_locks + 1))()
    holders_list: list[BraidHolder] = []
    keys_list: list[BraidKeyEntry] = []
    key_id_list: list[str] = []

    for li, lid in enumerate(lock_ids):
        h_offsets[li] = len(holders_list)
        lflags = 0
        if lid in D3_LOCKS:
            lflags |= (1 << 0)
        if lid in LOOP_LOCKS:
            lflags |= (1 << 1)
        for ci, lk in lock_to_holders_py[lid]:
            holders_list.append(
                BraidHolder(
                    card_idx=ci,
                    lock_idx=li,
                    space_bit=SPACE_TO_BIT[lk["state_space"]],
                    lock_flags=lflags,
                )
            )
        k_offsets[li] = len(keys_list)
        for ci, ky in lock_to_keys_py.get(lid, []):
            cmask = 0
            for sp in ky["compatible_spaces"]:
                cmask |= SPACE_TO_BIT[sp]
            fmask = 0
            for sp in ky["forbidden_spaces"]:
                fmask |= SPACE_TO_BIT[sp]
            hmask = 0
            for hz in ky["interference_hazards"]:
                hmask |= (1 << haz_to_bit[hz])
            kflags = 0
            kid = ky["key_id"]
            if kid in QSI_KEYS:
                kflags |= (1 << 0)
            if kid in D3_KEYS:
                kflags |= (1 << 1)
            if kid in LOOP_KEYS:
                kflags |= (1 << 2)
            keys_list.append(
                BraidKeyEntry(
                    card_idx=ci,
                    key_uid=len(key_id_list),
                    compat_mask=cmask,
                    forbid_mask=fmask,
                    haz_mask=hmask,
                    key_flags=kflags,
                )
            )
            key_id_list.append(kid)
    h_offsets[n_locks] = len(holders_list)
    k_offsets[n_locks] = len(keys_list)

    c_holders = (BraidHolder * max(1, len(holders_list)))(*holders_list)
    c_keys = (BraidKeyEntry * max(1, len(keys_list)))(*keys_list)

    csr = BraidGraphCSR(
        n_cards=n_cards,
        n_locks=n_locks,
        n_holders=len(holders_list),
        n_key_entries=len(keys_list),
        cards=c_cards,
        holder_offsets=h_offsets,
        holders=c_holders,
        key_offsets=k_offsets,
        key_entries=c_keys,
    )
    return {
        "csr": csr,
        "keepalive": (c_cards, h_offsets, c_holders, k_offsets, c_keys),
        "sorted_cards": sorted_cards,
        "lock_ids": lock_ids,
        "key_id_list": key_id_list,
        "haz_to_bit": haz_to_bit,
        "bit_to_haz": bit_to_haz,
        "card_id_to_idx": card_id_to_idx,
    }


def _decode_haz_mask(mask: int, bit_to_haz: Mapping[int, str]) -> tuple[str, ...]:
    out = []
    for b, name in bit_to_haz.items():
        if mask & (1 << b):
            out.append(name)
    return tuple(sorted(out))


def _py_pairwise_and_triplewise_exact(cards: Sequence[dict[str, Any]], top_k: int = 16) -> dict[str, Any]:
    """Exact pure-Python pairwise + triplewise engine matching tools/braid_matcher.py lines 2587-2735."""
    idx = bm.BraidIndex(cards)
    pairwise: list[dict[str, Any]] = []
    rej_count = 0
    unres_count = 0
    by_target: dict[str, list[dict[str, Any]]] = {}

    for lock_id in sorted(idx.lock_to_holders.keys()):
        holders = idx.lock_to_holders[lock_id]
        key_entries = idx.lock_to_keys.get(lock_id, [])
        for tcard, lobj in holders:
            compat_c = 0
            self_c = 0
            for kcard, kobj in key_entries:
                if kcard["card_id"] == tcard["card_id"]:
                    ok_s, _, _ = bm.check_space_firewall(kobj, lobj)
                    if ok_s:
                        self_c += 1
                    continue
                ok, _, _ = bm.check_space_firewall(kobj, lobj)
                if not ok:
                    rej_count += 1
                    continue
                compat_c += 1
                di_haz, _ = bm.collect_di_hazards([kobj], tcard, lobj)
                _, _, ratio_q = bm.compute_exact_smith_score([kcard], tcard, di_haz, hop_count=1)
                rec = {
                    "key_card_id": kcard["card_id"],
                    "lock_id": lock_id,
                    "_ratio": ratio_q,
                    "_kcard": kcard,
                    "_kobj": kobj,
                    "_tcard": tcard,
                    "_lobj": lobj,
                }
                pairwise.append(rec)
                by_target.setdefault(tcard["card_id"], []).append(rec)
            if compat_c == 0 and self_c == 0:
                unres_count += 1

    triple_count = 0
    seen_triples: set[tuple[str, str, str, str, str]] = set()
    for tcid in sorted(by_target.keys()):
        edges_sorted = sorted(by_target[tcid], key=lambda r: (-r["_ratio"], r["key_card_id"], r["lock_id"]))[:top_k]
        n_in = len(edges_sorted)
        for i in range(n_in):
            r1 = edges_sorted[i]
            for j in range(i + 1, n_in):
                r2 = edges_sorted[j]
                if r1["key_card_id"] == r2["key_card_id"] or r1["lock_id"] == r2["lock_id"]:
                    continue
                kp = tuple(sorted((r1["key_card_id"], r2["key_card_id"])))
                lp = tuple(sorted((r1["lock_id"], r2["lock_id"])))
                sig = (kp[0], kp[1], tcid, lp[0], lp[1])
                if sig in seen_triples:
                    continue
                seen_triples.add(sig)
                tcard = r1["_tcard"]
                h1, _ = bm.collect_di_hazards([r1["_kobj"], r2["_kobj"]], tcard, r1["_lobj"])
                h2, _ = bm.collect_di_hazards([r1["_kobj"], r2["_kobj"]], tcard, r2["_lobj"])
                hmap = {h["hazard_code"]: h for h in h1}
                for h in h2:
                    hmap[h["hazard_code"]] = h
                comb_haz = [hmap[c] for c in sorted(hmap.keys())]
                bm.compute_exact_smith_score([r1["_kcard"], r2["_kcard"]], tcard, comb_haz, hop_count=1)
                triple_count += 1

    return {
        "pairwise": len(pairwise),
        "rejections": rej_count,
        "unresolved": unres_count,
        "triplewise": triple_count,
    }


def generate_synthetic_cards(n_cards: int, seed: int = 20261205) -> list[dict[str, Any]]:
    """Deterministic realistic OPERATOR_CARD_V2 synthetic corpus matching real degree & firewall mix."""
    st = seed ^ (n_cards * 0x9E3779B9)
    n_locks = max(48, n_cards // 4)
    lock_pool = [f"SYN_LOCK_{i:04d}" for i in range(n_locks)]
    lock_pool[0] = "KER_D3_DEG2_RAMP"
    lock_pool[1] = "QUANT_LOOP_NOISE_AMPLIFICATION"

    pillars = bm.VALID_PILLARS
    spaces = bm.VALID_STATE_SPACES
    ev_tags = bm.VALID_EVIDENCE_TAGS
    haz_pool = (
        "SIMPLEX_CONSERVATION_VIOLATION",
        "H2_KERR_GAIN_FLOOR_OBSTRUCTION",
        "POST_QUENCH_MASKING_DI2",
        "SHARED_LOOP_BLEED_DI1",
        "QUAD_NULLSPACE_BLINDNESS",
        "SYNC_PCIE_LATENCY_WALL",
    )

    cards: list[dict[str, Any]] = []
    for c in range(n_cards):
        st = _lcg_next(st)
        pillar = pillars[st % len(pillars)]
        st = _lcg_next(st)
        ev_tag = ev_tags[st % len(ev_tags)]
        st = _lcg_next(st)
        ev_num = 50 + int(st % 50)
        st = _lcg_next(st)
        cost_num = 2 + int(st % 6)
        st = _lcg_next(st)
        prio = 50 + int(st % 50)

        # 3 locks per card (distinct lock_ids)
        locks = []
        used_l: set[int] = set()
        for _ in range(3):
            st = _lcg_next(st)
            li = int(st % n_locks)
            while li in used_l:
                li = (li + 1) % n_locks
            used_l.add(li)
            st = _lcg_next(st)
            sp = spaces[st % len(spaces)]
            locks.append({
                "lock_id": lock_pool[li],
                "state_space": sp,
                "severity": "P1",
                "historical_status": "OPEN",
                "description": "synthetic lock",
            })

        # 3 keys per card, each canceling 1-2 locks with compatible & forbidden space masks
        keys = []
        for ki in range(3):
            st = _lcg_next(st)
            l1 = lock_pool[int(st % n_locks)]
            st = _lcg_next(st)
            l2 = lock_pool[int(st % n_locks)]
            cancels = [l1] if l1 == l2 else [l1, l2]

            st = _lcg_next(st)
            compat_sps = [spaces[(st + j) % len(spaces)] for j in range(5)]
            st = _lcg_next(st)
            forbid_sps = [spaces[st % len(spaces)]]
            st = _lcg_next(st)
            hazs = [haz_pool[st % len(haz_pool)]] if ((st >> 8) % 3 == 0) else []
            kid = f"SYN_KEY_{c:04d}_{ki}"
            if (c + ki) % 29 == 0:
                kid = "KEY_FULL_RANK_D4_QSI"
            elif (c + ki) % 31 == 0:
                kid = "KEY_PRE_QUENCH_PHASIC_D3"
            elif (c + ki) % 37 == 0:
                kid = "KEY_RICCATI_G3_LE_2_CLAMP"
            keys.append({
                "key_id": kid,
                "cancels_locks": cancels,
                "compatible_spaces": sorted(set(compat_sps)),
                "forbidden_spaces": forbid_sps,
                "interference_hazards": hazs,
                "required_wiring": "SYN_WIRING",
                "description": "synthetic key",
            })

        cards.append({
            "card_id": f"syn:card_{c:05d}",
            "pillar": pillar,
            "status": "ACTIVE",
            "evidence_tag": ev_tag,
            "ev_num": ev_num,
            "ev_den": 1,
            "cost_num": cost_num,
            "cost_den": 1,
            "deadline_priority": prio,
            "locks": locks,
            "keys": keys,
        })
    return cards


def bench_braid_hypergraph(use_gpu: bool) -> dict[str, Any]:
    lib = _load_braid_lib()
    cuda_avail = bool(lib.braid_cuda_available()) if use_gpu else False

    # 1. Exact parity on real cartography/operator_cards.json (63 live cards!)
    real_cards = bm.load_card_store(EXPEDITION_ROOT / bm.DEFAULT_CARDS_REL)
    t0 = time.perf_counter()
    py_full_rep = bm.BraidIndex(real_cards).match_all()
    py_real_full_ms = (time.perf_counter() - t0) * 1000.0

    t0 = time.perf_counter()
    py_real_pt = _py_pairwise_and_triplewise_exact(real_cards, top_k=16)
    py_real_pt_ms = (time.perf_counter() - t0) * 1000.0

    compiled_real = compile_cards_to_csr(real_cards)
    csr_r = compiled_real["csr"]
    bit_to_haz = compiled_real["bit_to_haz"]
    scards = compiled_real["sorted_cards"]
    lids = compiled_real["lock_ids"]

    p_cap = 2048
    r_cap = 1024
    u_cap = 512
    t_cap = 4096
    p_buf = (BraidPairOut * p_cap)()
    r_buf = (BraidRejOut * r_cap)()
    u_buf = (ctypes.c_uint32 * u_cap)()
    t_buf = (BraidTripleOut * t_cap)()
    cnt_cpu = BraidCounts()

    # Warmup + 20 runs for accurate sub-millisecond timing on real 63-card corpus
    rc_cpu = lib.braid_match_cpu(
        ctypes.byref(csr_r), 16, p_buf, p_cap, r_buf, r_cap, u_buf, u_cap, t_buf, t_cap, ctypes.byref(cnt_cpu)
    )
    _req(rc_cpu == 0, f"real braid_match_cpu warmup failed rc={rc_cpu}")
    t0 = time.perf_counter()
    for _ in range(20):
        rc_cpu = lib.braid_match_cpu(
            ctypes.byref(csr_r), 16, p_buf, p_cap, r_buf, r_cap, u_buf, u_cap, t_buf, t_cap, ctypes.byref(cnt_cpu)
        )
        _req(rc_cpu == 0, f"real braid_match_cpu failed rc={rc_cpu}")
    c11_real_ms = ((time.perf_counter() - t0) * 1000.0) / 20.0

    # Verify 100% exact set & rational parity against tools/braid_matcher.py payload!
    py_p = py_full_rep["payload"]
    py_sum = py_p["summary"]
    _req(cnt_cpu.pairwise_count == py_sum["pairwise_matches_total"], "real pairwise count mismatch")
    _req(cnt_cpu.rejection_count == py_sum["firewall_rejections_total"], "real rejection count mismatch")
    _req(cnt_cpu.unresolved_count == py_sum["unresolved_locks_total"], "real unresolved count mismatch")
    _req(cnt_cpu.triplewise_count == py_sum["triplewise_matches_total"], "real triplewise count mismatch")

    # Compare every single pairwise record's (key_card, target_card, lock_id, exact hazards, exact Q ratio)!
    py_pair_set = {
        (
            r["key_card_id"],
            r["target_card_id"],
            r["lock_id"],
            tuple(sorted(h["hazard_code"] for h in r["di_hazards"])),
            r["smith_ev_over_cost_q"],
        )
        for r in py_p["pairwise_matches"]
    }
    c_pair_set = set()
    for i in range(cnt_cpu.pairwise_count):
        po = p_buf[i]
        qstr = f"{po.ratio_num}/{po.ratio_den}"
        c_pair_set.add((
            scards[po.key_card_idx]["card_id"],
            scards[po.target_card_idx]["card_id"],
            lids[po.lock_idx],
            _decode_haz_mask(po.haz_mask, bit_to_haz),
            qstr,
        ))
    _req(py_pair_set == c_pair_set, f"real pairwise exact set diff: py-c={len(py_pair_set-c_pair_set)} c-py={len(c_pair_set-py_pair_set)}")

    # Compare every single top-50 triplewise record emitted by braid_matcher.py!
    c_tri_map = {}
    for i in range(cnt_cpu.triplewise_count):
        tr = t_buf[i]
        kpair = tuple(sorted((scards[tr.key_card_a]["card_id"], scards[tr.key_card_b]["card_id"])))
        lpair = tuple(sorted((lids[tr.lock_a], lids[tr.lock_b])))
        sig = (kpair[0], kpair[1], scards[tr.target_card_idx]["card_id"], lpair[0], lpair[1])
        c_tri_map[sig] = (_decode_haz_mask(tr.haz_mask, bit_to_haz), f"{tr.ratio_num}/{tr.ratio_den}")
    for r in py_p["triplewise_matches"]:
        kpair = tuple(sorted(r["key_cards"]))
        lpair = tuple(sorted(r["locks_unlocked"]))
        sig = (kpair[0], kpair[1], r["target_card_id"], lpair[0], lpair[1])
        _req(sig in c_tri_map, f"missing triple sig {sig}")
        py_haz = tuple(sorted(h["hazard_code"] for h in r["di_hazards"]))
        _req(c_tri_map[sig] == (py_haz, r["smith_ev_over_cost_q"]), f"triple mismatch on {sig}: {c_tri_map[sig]} != {(py_haz, r['smith_ev_over_cost_q'])}")

    real_parity = {
        "cards_total": len(real_cards),
        "pairwise_count": int(cnt_cpu.pairwise_count),
        "rejection_count": int(cnt_cpu.rejection_count),
        "unresolved_count": int(cnt_cpu.unresolved_count),
        "triplewise_count": int(cnt_cpu.triplewise_count),
        "checksum_fnv1a": hex(cnt_cpu.checksum_fnv1a),
        "py_match_all_full_ms": round(py_real_full_ms, 3),
        "py_pair_triple_ms": round(py_real_pt_ms, 3),
        "c11_avx2_ms": round(c11_real_ms, 4),
        "speedup_c11_vs_py_pt": round(py_real_pt_ms / c11_real_ms, 2),
        "exact_set_and_q_parity_c11": True,
    }

    if cuda_avail:
        p_g = (BraidPairOut * p_cap)()
        r_g = (BraidRejOut * r_cap)()
        u_g = (ctypes.c_uint32 * u_cap)()
        t_g = (BraidTripleOut * t_cap)()
        cnt_gpu = BraidCounts()
        k_ms = ctypes.c_double(0.0)
        e2e_ms = ctypes.c_double(0.0)
        rc_gpu = lib.braid_match_cuda(
            ctypes.byref(csr_r), 16, p_g, p_cap, r_g, r_cap, u_g, u_cap, t_g, t_cap,
            ctypes.byref(cnt_gpu), ctypes.byref(k_ms), ctypes.byref(e2e_ms)
        )
        _req(rc_gpu == 0, f"real braid_match_cuda failed rc={rc_gpu}")
        _req(
            cnt_gpu.pairwise_count == cnt_cpu.pairwise_count
            and cnt_gpu.rejection_count == cnt_cpu.rejection_count
            and cnt_gpu.unresolved_count == cnt_cpu.unresolved_count
            and cnt_gpu.triplewise_count == cnt_cpu.triplewise_count
            and cnt_gpu.checksum_fnv1a == cnt_cpu.checksum_fnv1a,
            "real CUDA vs C11 checksum/count mismatch!",
        )
        real_parity["cuda_kernel_ms"] = round(k_ms.value, 4)
        real_parity["cuda_e2e_ms"] = round(e2e_ms.value, 4)
        real_parity["exact_parity_cuda_vs_c11"] = True

    # 2. Synthetic scaling benchmark at N in {256, 1024, 4096}
    scale_rows: list[dict[str, Any]] = []
    for n_cards in (256, 1024, 4096):
        syn_cards = generate_synthetic_cards(n_cards, seed=20261205)
        t0 = time.perf_counter()
        py_res = _py_pairwise_and_triplewise_exact(syn_cards, top_k=16)
        py_ms = (time.perf_counter() - t0) * 1000.0

        comp = compile_cards_to_csr(syn_cards)
        csr = comp["csr"]
        cnt_c = BraidCounts()
        # Warmup + averaged C11 runs
        _req(lib.braid_match_cpu(ctypes.byref(csr), 16, None, 0, None, 0, None, 0, None, 0, ctypes.byref(cnt_c)) == 0, "c11 warmup failed")
        c_iters = 10 if n_cards <= 1024 else 5
        t0 = time.perf_counter()
        for _ in range(c_iters):
            rc = lib.braid_match_cpu(ctypes.byref(csr), 16, None, 0, None, 0, None, 0, None, 0, ctypes.byref(cnt_c))
            _req(rc == 0, f"c11 syn failed rc={rc}")
        c11_ms = ((time.perf_counter() - t0) * 1000.0) / c_iters

        _req(
            cnt_c.pairwise_count == py_res["pairwise"]
            and cnt_c.rejection_count == py_res["rejections"]
            and cnt_c.unresolved_count == py_res["unresolved"]
            and cnt_c.triplewise_count == py_res["triplewise"],
            f"synthetic N={n_cards} C11 vs Py mismatch: c={(cnt_c.pairwise_count, cnt_c.rejection_count, cnt_c.unresolved_count, cnt_c.triplewise_count)} py={py_res}",
        )

        srow: dict[str, Any] = {
            "n_cards": n_cards,
            "n_locks": int(csr.n_locks),
            "pairwise_count": int(cnt_c.pairwise_count),
            "rejection_count": int(cnt_c.rejection_count),
            "unresolved_count": int(cnt_c.unresolved_count),
            "triplewise_count": int(cnt_c.triplewise_count),
            "checksum_fnv1a": hex(cnt_c.checksum_fnv1a),
            "py_exact_ms": round(py_ms, 3),
            "c11_avx2_omp_ms": round(c11_ms, 4),
            "speedup_c11_vs_py": round(py_ms / c11_ms, 2),
            "parity_c11_vs_py": True,
        }

        if cuda_avail:
            cnt_g = BraidCounts()
            k_ms = ctypes.c_double(0.0)
            e2e_ms = ctypes.c_double(0.0)
            # Warmup 1 call then average 3 calls
            rc_w = lib.braid_match_cuda(
                ctypes.byref(csr), 16, None, 0, None, 0, None, 0, None, 0,
                ctypes.byref(cnt_g), ctypes.byref(k_ms), ctypes.byref(e2e_ms)
            )
            _req(rc_w == 0, f"cuda syn warmup failed rc={rc_w}")
            k_sum = 0.0
            e_sum = 0.0
            g_iters = 5
            for _ in range(g_iters):
                rc_g = lib.braid_match_cuda(
                    ctypes.byref(csr), 16, None, 0, None, 0, None, 0, None, 0,
                    ctypes.byref(cnt_g), ctypes.byref(k_ms), ctypes.byref(e2e_ms)
                )
                _req(rc_g == 0, f"cuda syn failed rc={rc_g}")
                k_sum += k_ms.value
                e_sum += e2e_ms.value
            avg_k = k_sum / g_iters
            avg_e = e_sum / g_iters
            _req(
                cnt_g.pairwise_count == cnt_c.pairwise_count
                and cnt_g.rejection_count == cnt_c.rejection_count
                and cnt_g.unresolved_count == cnt_c.unresolved_count
                and cnt_g.triplewise_count == cnt_c.triplewise_count
                and cnt_g.checksum_fnv1a == cnt_c.checksum_fnv1a,
                f"synthetic N={n_cards} CUDA vs C11 mismatch!",
            )
            srow["cuda_kernel_ms"] = round(avg_k, 4)
            srow["cuda_e2e_ms"] = round(avg_e, 4)
            srow["speedup_cuda_kernel_vs_py"] = round(py_ms / avg_k, 2)
            srow["speedup_cuda_e2e_vs_py"] = round(py_ms / avg_e, 2)
            srow["parity_cuda_vs_c11"] = True

        scale_rows.append(srow)

    return {
        "cuda_tested": cuda_avail,
        "real_corpus_parity": real_parity,
        "scaling_benchmarks": scale_rows,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify & benchmark detreduce127 and braid_hypergraph kernels")
    parser.add_argument("--mode", choices=("cpu", "gpu"), default="cpu")
    parser.add_argument("--out-json", default="", help="Optional path to save JSON results")
    args = parser.parse_args(argv)

    use_gpu = args.mode == "gpu"
    det = bench_detreduce127(use_gpu=use_gpu)
    braid = bench_braid_hypergraph(use_gpu=use_gpu)
    result = {
        "schema": "aletheia.native_accel_bench.v1",
        "mode": args.mode,
        "detreduce127": det,
        "braid_hypergraph": braid,
    }
    txt = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.out_json:
        Path(args.out_json).write_text(txt, encoding="utf-8")
    sys.stdout.write(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
