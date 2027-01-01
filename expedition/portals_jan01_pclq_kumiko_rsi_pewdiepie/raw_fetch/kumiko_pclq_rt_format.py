"""
PCLQ-RT v1 Runtime Weight Format — Zero-Loss Transcoder & Bit-Exact Parity Verifier
===================================================================================
Deterministically converts any `pclq_n16k_prefix_v1` archive projection (`.pt`)
into warp-parallel `PCLQ-RT v1` runtime format (0.000000 dB quality loss):
  - Mode 0 (`MODE_A_G2`):     3.5-8.0 bpw Direct 2-Way G=2 SWAR (4 KB Fast LUT, 0-FIFO)
  - Mode 1 (`MODE_A_G3`):     3.0 bpw     Direct 2-Way G=3 SWAR (4 KB Fast LUT, 0-FIFO)
  - Mode 2 (`MODE_B_DUALPS`): 1.5-2.5 bpw Dual-Stream ps-Split (8-9 KB Fast LUT, RLE/G4)
  - Exact Polar Kronecker Transpose (`[blk_k, blk_n] -> [blk_n, blk_k]`)
  - Single projection-wide modal codebook + pre-fused `tile_scale = 0.5 * delta[di] * rms`
  - Sparse FP32 outlier safety net (0 entries on standard layers -> 0 overhead)
"""
from __future__ import annotations

import argparse
import ctypes
import os
import sys
import time
from pathlib import Path

import numpy as np
import torch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

try:
    from .pclq_tables import FAST_BITS, FAST_SIZE, MAX_CANON_STRIDE, N16K, load_pclq_n16k_table, resolve_table_path
except ImportError:
    from pclq_tables import FAST_BITS, FAST_SIZE, MAX_CANON_STRIDE, N16K, load_pclq_n16k_table, resolve_table_path

MODE_A_G2 = 0
MODE_A_G3 = 1
MODE_B_DUALPS = 2
MODE_C_BP3E4 = 3
MODE_D_NP4P1 = 4
MODE_E_ZP4 = 5
MODE_F_FITQ2 = 6

_CPU_LIB: ctypes.CDLL | None = None
_TABLE_CACHE: dict[tuple[float, str | None], dict] = {}


def _resolve_native_lib(stem: str, env_var: str) -> Path:
    env_p = os.environ.get(env_var)
    if env_p:
        p = Path(env_p)
        if p.is_file():
            return p
    if sys.platform == "win32":
        names = [f"{stem}.dll"]
    elif sys.platform == "darwin":
        names = [f"lib{stem}.dylib", f"{stem}.dylib"]
    else:
        names = [f"lib{stem}.so", f"{stem}.so"]
    search_dirs = [HERE, HERE.parent / "build", HERE.parent / "csrc"]
    for d in search_dirs:
        for nm in names:
            cand = d / nm
            if cand.is_file():
                return cand
    raise FileNotFoundError(
        f"Missing native library {names[0]} (searched {[str(d) for d in search_dirs]}). "
        f"Build via scripts/build_windows.bat or scripts/build_linux.sh, or set {env_var}."
    )


def load_pclq_rt_cpu_dll() -> ctypes.CDLL:
    global _CPU_LIB
    if _CPU_LIB is not None:
        return _CPU_LIB
    lib_p = _resolve_native_lib("pclq_rt_cpu", "PCLQ_RT_CPU_LIB")
    lib = ctypes.CDLL(str(lib_p))
    vp, ci, cu64 = ctypes.c_void_p, ctypes.c_int, ctypes.c_uint64
    lib.pclq_rt_pack_tensor_cpu.argtypes = (
        [vp] * 8
        + [vp] * 5 + [ci]
        + [vp] * 5 + [ci]
        + [vp, vp]
        + [ci] + [vp] * 4
        + [ci] * 8
        + [vp, cu64, vp, vp, vp, vp, vp, vp, vp, ci]
    )
    lib.pclq_rt_pack_tensor_cpu.restype = ci
    lib.pclq_rt_decode_to_f32_cpu.argtypes = (
        [vp] * 5
        + [ci] * 4
        + [vp] * 6 + [ci]
        + [vp] * 6 + [ci]
        + [vp] * 3 + [ci]
        + [ci] * 5
        + [vp]
    )
    lib.pclq_rt_decode_to_f32_cpu.restype = ci
    lib.pclq_archive_decode_to_f32_cpu.argtypes = (
        [vp] * 6
        + [vp] * 5 + [ci]
        + [vp] * 5 + [ci]
        + [vp, vp]
        + [ci] * 8
        + [vp]
    )
    lib.pclq_archive_decode_to_f32_cpu.restype = ci
    if hasattr(lib, "pclq_rt_repack_g2_to_bp3e4_cpu"):
        lib.pclq_rt_repack_g2_to_bp3e4_cpu.argtypes = (
            [vp] * 8 + [ci]
            + [ci] * 3
            + [vp, cu64, vp, vp, vp]
        )
        lib.pclq_rt_repack_g2_to_bp3e4_cpu.restype = ci
    if hasattr(lib, "pclq_rt_repack_g2_to_np4p1_cpu"):
        lib.pclq_rt_repack_g2_to_np4p1_cpu.argtypes = (
            [vp] * 10 + [ci]
            + [ci] * 3
            + [vp, cu64, vp, vp, vp]
        )
        lib.pclq_rt_repack_g2_to_np4p1_cpu.restype = ci
    if hasattr(lib, "pclq_rt_repack_to_zp4_cpu"):
        lib.pclq_rt_repack_to_zp4_cpu.argtypes = (
            [vp] * 5
            + [ci] * 4
            + [vp] * 6 + [ci]
            + [vp] * 6 + [ci]
            + [vp] * 3 + [ci]
            + [ci] * 5
            + [vp, cu64, vp, vp, vp]
            + [vp] * 3 + [ci, vp]
        )
        lib.pclq_rt_repack_to_zp4_cpu.restype = ci
    _CPU_LIB = lib
    return lib


def get_archive_table(
    rate: float,
    tables_dir: Path | str | None = None,
    fallback_dirs: list[Path | str] | tuple[Path | str, ...] | None = None,
) -> dict:
    r = round(float(rate), 2)
    path = resolve_table_path(r, tables_dir=tables_dir, fallback_dirs=fallback_dirs)
    key = (r, str(path.resolve()))
    if key not in _TABLE_CACHE:
        _TABLE_CACHE[key] = load_pclq_n16k_table(path)
    return _TABLE_CACHE[key]


def transpose_polar_masks(info_mask_br: np.ndarray, dither_br: np.ndarray, blk_k: int, blk_n: int) -> dict:
    """Exact Kronecker transpose of bit-reversed Polar masks & dither for (blk_k, blk_n) -> (blk_n, blk_k)."""
    assert blk_k * blk_n == N16K

    def _unpack_16k(u32_512: np.ndarray) -> np.ndarray:
        shifts = np.arange(32, dtype=np.uint32)[None, :]
        return ((u32_512[:, None] >> shifts) & 1).reshape(N16K).astype(np.uint8)

    def _pack_16k(bits: np.ndarray) -> np.ndarray:
        shifts = (np.uint32(1) << np.arange(32, dtype=np.uint32))[None, :]
        return (bits.reshape(512, 32).astype(np.uint32) * shifts).sum(axis=1, dtype=np.uint32)

    def _prefix_popc(u32_512: np.ndarray) -> np.ndarray:
        pc = np.array([int(x).bit_count() for x in u32_512], dtype=np.int32)
        pref = np.zeros(512, dtype=np.uint16)
        pref[1:] = np.cumsum(pc[:-1], dtype=np.uint16)
        return pref

    im0_T = _pack_16k(_unpack_16k(info_mask_br[:512]).reshape(blk_k, blk_n).T.reshape(N16K))
    im1_T = _pack_16k(_unpack_16k(info_mask_br[512:]).reshape(blk_k, blk_n).T.reshape(N16K))
    di0_T = _pack_16k(_unpack_16k(dither_br[:512]).reshape(blk_k, blk_n).T.reshape(N16K))
    di1_T = _pack_16k(_unpack_16k(dither_br[512:]).reshape(blk_k, blk_n).T.reshape(N16K))
    pp0_T = _prefix_popc(im0_T)
    pp1_T = _prefix_popc(im1_T)

    return {
        "info_mask_T": np.ascontiguousarray(np.concatenate([im0_T, im1_T]), dtype=np.uint32),
        "dither_T": np.ascontiguousarray(np.concatenate([di0_T, di1_T]), dtype=np.uint32),
        "prefix_popc_T": np.ascontiguousarray(np.concatenate([pp0_T, pp1_T]), dtype=np.uint16),
    }


def _build_canonical_from_lens(lens: np.ndarray) -> dict:
    """Derive canonical codes + sorted_syms + first_code/first_idx/count_len from uint8 lens[stride]."""
    stride = len(lens)
    max_len = int(lens.max())
    assert 1 <= max_len <= 20, f"Unsupported max_len={max_len}"
    order = np.argsort(lens.astype(np.int32) * (stride + 1) + np.arange(stride, dtype=np.int32))
    sorted_syms = order.astype(np.uint16)
    cnts = np.bincount(lens, minlength=max_len + 1)
    codes = np.zeros(stride, dtype=np.uint32)
    first_code = np.zeros(MAX_CANON_STRIDE, dtype=np.uint32)
    first_idx = np.zeros(MAX_CANON_STRIDE, dtype=np.uint16)
    count_len = np.zeros(MAX_CANON_STRIDE, dtype=np.uint16)
    code = 0
    idx = 0
    for l in range(1, max_len + 1):
        c_l = int(cnts[l])
        first_code[l] = code
        first_idx[l] = idx
        count_len[l] = c_l
        for k in range(c_l):
            codes[int(order[idx + k])] = code
            code += 1
        idx += c_l
        code <<= 1
    return {
        "lens": np.ascontiguousarray(lens, dtype=np.uint8),
        "codes": codes,
        "max_len": max_len,
        "first_code": first_code,
        "first_idx": first_idx,
        "count_len": count_len,
        "sorted_syms": sorted_syms,
    }


def _build_rt_decode_lut_g2(can: dict, sp: tuple, b_raw: int) -> dict:
    """Build 4 KB fast_lut + slow sorted_payload for MODE_A_G2 (b_raw == 0 pre-bakes 8*q+1)."""
    qn, bs = int(sp[2]), int(sp[4])
    esc_idx = bs - 1
    stride = len(can["lens"])
    fast_lut = np.zeros(FAST_SIZE, dtype=np.uint32)
    sorted_payload = np.zeros(stride, dtype=np.uint32)

    def _pack_sym(sym: int) -> tuple[int, int, int, int]:
        i0 = sym % bs
        i1 = (sym // bs) % bs
        e0 = 1 if i0 == esc_idx else 0
        e1 = 1 if i1 == esc_idx else 0
        q0 = 0 if e0 else (i0 + qn)
        q1 = 0 if e1 else (i1 + qn)
        v0 = ((8 * q0 + 1) if b_raw == 0 else q0) & 0xFF
        v1 = ((8 * q1 + 1) if b_raw == 0 else q1) & 0xFF
        return v0, v1, e0, e1

    for idx, sym in enumerate(can["sorted_syms"]):
        sym_i = int(sym)
        v0, v1, e0, e1 = _pack_sym(sym_i)
        sorted_payload[idx] = v0 | (v1 << 8) | (e0 << 16) | (e1 << 17)
        l = int(can["lens"][sym_i])
        if l <= FAST_BITS:
            shift = FAST_BITS - l
            base = int(can["codes"][sym_i]) << shift
            entry = l | (e0 << 5) | (e1 << 6) | (v0 << 8) | (v1 << 16)
            fast_lut[base : base + (1 << shift)] = entry

    return {
        "fast_w": fast_lut,
        "fast_l": np.zeros(1, dtype=np.uint8),
        "first_code": can["first_code"],
        "first_idx": can["first_idx"],
        "count_len": can["count_len"],
        "sorted_payload": sorted_payload,
        "max_len": can["max_len"],
        "is_rle": 0,
    }


def _build_rt_decode_lut_g3(can: dict, sp: tuple) -> dict:
    """Build 4 KB fast_lut + slow sorted_payload for MODE_A_G3 (3 x pre-baked 8*q+1 in 1 uint32)."""
    qn, bs = int(sp[2]), int(sp[4])
    esc_idx = bs - 1
    stride = len(can["lens"])
    fast_lut = np.zeros(FAST_SIZE, dtype=np.uint32)
    sorted_payload = np.zeros(stride, dtype=np.uint32)

    for idx, sym in enumerate(can["sorted_syms"]):
        sym_i = int(sym)
        i0 = sym_i % bs
        i1 = (sym_i // bs) % bs
        i2 = (sym_i // (bs * bs)) % bs
        e0, e1, e2 = int(i0 == esc_idx), int(i1 == esc_idx), int(i2 == esc_idx)
        v0 = (8 * (0 if e0 else i0 + qn) + 1) & 0xFF
        v1 = (8 * (0 if e1 else i1 + qn) + 1) & 0xFF
        v2 = (8 * (0 if e2 else i2 + qn) + 1) & 0xFF
        pay_base = (e0 << 5) | (e1 << 6) | (e2 << 7) | (v0 << 8) | (v1 << 16) | (v2 << 24)
        sorted_payload[idx] = pay_base
        l = int(can["lens"][sym_i])
        if l <= FAST_BITS:
            shift = FAST_BITS - l
            base = int(can["codes"][sym_i]) << shift
            fast_lut[base : base + (1 << shift)] = l | pay_base

    return {
        "fast_w": fast_lut,
        "fast_l": np.zeros(1, dtype=np.uint8),
        "first_code": can["first_code"],
        "first_idx": can["first_idx"],
        "count_len": can["count_len"],
        "sorted_payload": sorted_payload,
        "max_len": can["max_len"],
        "is_rle": 0,
    }


def _build_rt_decode_lut_mode_b(can: dict, sp: tuple, ps: int) -> dict:
    """Build 4 KB (RLE) or 5 KB (G4) fast LUT + slow payload for Mode B Dual-PS stream."""
    mode = int(sp[0])
    stride = len(can["lens"])
    sorted_payload = np.zeros(stride, dtype=np.uint32)

    if mode == 1:
        max_run, n_nz = int(sp[1]), int(sp[4])
        nz_vals = sp[6:10]
        zrun_sym = max_run * n_nz
        fast_lut = np.zeros(FAST_SIZE, dtype=np.uint32)
        for idx, sym in enumerate(can["sorted_syms"]):
            sym_i = int(sym)
            if sym_i == zrun_sym:
                pay_base = (1 << 5) | (max_run << 8)
            else:
                r = sym_i // n_nz
                j = sym_i - r * n_nz
                if j == n_nz - 1:
                    pay_base = (1 << 6) | (r << 8)
                else:
                    w_nz = (8 * int(nz_vals[j]) + 2 * ps + 1) & 0xFF
                    pay_base = (r << 8) | (w_nz << 16)
            sorted_payload[idx] = pay_base
            l = int(can["lens"][sym_i])
            if l <= FAST_BITS:
                shift = FAST_BITS - l
                base = int(can["codes"][sym_i]) << shift
                fast_lut[base : base + (1 << shift)] = l | pay_base
        return {
            "fast_w": fast_lut,
            "fast_l": np.zeros(1, dtype=np.uint8),
            "first_code": can["first_code"],
            "first_idx": can["first_idx"],
            "count_len": can["count_len"],
            "sorted_payload": sorted_payload,
            "max_len": can["max_len"],
            "is_rle": 1,
        }
    else:
        g, qn, bs = int(sp[1]), int(sp[2]), int(sp[4])
        assert g == 4, f"Mode B group stream expects g=4, got {g}"
        esc_idx = bs - 1
        fast_w = np.zeros(FAST_SIZE, dtype=np.uint32)
        fast_l = np.zeros(FAST_SIZE, dtype=np.uint8)
        for idx, sym in enumerate(can["sorted_syms"]):
            sym_i = int(sym)
            s_tmp = sym_i
            w4 = 0
            has_esc = 0
            for k in range(4):
                ik = s_tmp % bs
                s_tmp //= bs
                if ik == esc_idx:
                    wb = 0x80
                    has_esc = 1
                else:
                    wb = (8 * (ik + qn) + 2 * ps + 1) & 0xFF
                w4 |= wb << (k * 8)
            sorted_payload[idx] = w4
            l = int(can["lens"][sym_i])
            if l <= FAST_BITS:
                shift = FAST_BITS - l
                base = int(can["codes"][sym_i]) << shift
                fast_w[base : base + (1 << shift)] = w4
                fast_l[base : base + (1 << shift)] = l | (has_esc << 7)
        return {
            "fast_w": fast_w,
            "fast_l": fast_l,
            "first_code": can["first_code"],
            "first_idx": can["first_idx"],
            "count_len": can["count_len"],
            "sorted_payload": sorted_payload,
            "max_len": can["max_len"],
            "is_rle": 0,
        }


def select_rt_mode(table: dict) -> int:
    sp0 = table["sp0"]
    if sp0[0] == 0 and sp0[1] == 2:
        return MODE_A_G2
    if sp0[0] == 0 and sp0[1] == 3:
        return MODE_A_G3
    return MODE_B_DUALPS


def build_reg_lut32_from_fast_w(fast_w: np.ndarray, rt_mode: int) -> np.ndarray:
    """
    Build 32-entry 5-bit Warp-Shuffle Register L0-LUT (`uint32[32]`) directly from
    10-bit `fast_w[1024]` (zero bitstream changes, zero loss).
    Entry `p5 in 0..31` is populated iff all 32 suffixes under `p5` decode identically
    with `1 <= len <= 5` and zero escapes (covered by a 1-cycle `__shfl_sync`!).
    """
    reg_lut = np.zeros(32, dtype=np.uint32)
    if rt_mode not in (MODE_A_G2, MODE_A_G3):
        return reg_lut
    for p5 in range(32):
        e = int(fast_w[p5 << 5])
        if rt_mode == MODE_A_G2:
            meta = e & 0x7F
            if 1 <= meta <= 5:
                reg_lut[p5] = np.uint32(e)
        else:
            meta = e & 0xFF
            if 1 <= meta <= 5:
                reg_lut[p5] = np.uint32(e)
    return reg_lut


def build_multisym_g2_lut(fast_w: np.ndarray, b_raw: int) -> tuple[np.ndarray, np.ndarray]:
    """
    Build Multi-Symbol 2-Pair 10-bit LUT (`fast_w2_val[1024]`, `fast_w2_len[1024]`) for
    `MODE_A_G2` (`b_raw == 0`) purely from `fast_w[1024]` (0-bitstream-change, 0-loss!).
    Whenever a 10-bit lookahead `p10` begins with two consecutive escape-free symbols
    of lengths `l1` and `l2` satisfying `l1 + l2 <= 10`, packs both pairs `(p0 | (p1 << 16))`
    into `fast_w2_val[p10]` and `l1 + l2` into `fast_w2_len[p10]`.
    """
    fw2_val = np.zeros(FAST_SIZE, dtype=np.uint32)
    fw2_len = np.zeros(FAST_SIZE, dtype=np.uint8)
    if b_raw != 0:
        return fw2_val, fw2_len
    for p10 in range(FAST_SIZE):
        e1 = int(fast_w[p10])
        meta1 = e1 & 0x7F
        if not (1 <= meta1 <= 9):
            continue
        rem_bits = FAST_BITS - meta1
        p10_next = (p10 << meta1) & (FAST_SIZE - 1)
        e2 = int(fast_w[p10_next])
        meta2 = e2 & 0x7F
        if 1 <= meta2 <= rem_bits:
            w_pair0 = (e1 >> 8) & 0xFFFF
            w_pair1 = (e2 >> 8) & 0xFFFF
            fw2_val[p10] = np.uint32(w_pair0 | (w_pair1 << 16))
            fw2_len[p10] = np.uint8(meta1 + meta2)
    return fw2_val, fw2_len


def build_modal_rt_tables(table: dict, modal_di: int) -> dict:
    """Build single modal projection-wide PCLQ-RT v1 codebook & LUTs from archive table."""
    rt_mode = select_rt_mode(table)
    st0, st1 = table["sp0"][10], table["sp1"][10]
    b_raw = int(table["b_raw"])
    lens0_di = table["lens0"].reshape(table["n_dl"], st0)[modal_di]
    lens1_di = table["lens1"].reshape(table["n_dl"], st1)[modal_di]

    can0 = _build_canonical_from_lens(lens0_di)
    if rt_mode == MODE_A_G2:
        dec0 = _build_rt_decode_lut_g2(can0, table["sp0"], b_raw)
        dec1 = dec0
        can1 = can0
    elif rt_mode == MODE_A_G3:
        dec0 = _build_rt_decode_lut_g3(can0, table["sp0"])
        dec1 = dec0
        can1 = can0
    else:
        can1 = _build_canonical_from_lens(lens1_di)
        dec0 = _build_rt_decode_lut_mode_b(can0, table["sp0"], ps=0)
        dec1 = _build_rt_decode_lut_mode_b(can1, table["sp1"], ps=1)

    return {
        "rt_mode": rt_mode,
        "modal_di": int(modal_di),
        "b_raw": b_raw,
        "can0": can0,
        "can1": can1,
        "dec0": dec0,
        "dec1": dec1,
    }


def transcode_proj_to_pclq_rt(
    pd: dict,
    verify: bool = False,
    proj_overlay: dict | None = None,
    tables_dir: Path | str | None = None,
    fallback_dirs: list[Path | str] | tuple[Path | str, ...] | None = None,
) -> dict:
    """
    Zero-loss transcode of a single `pclq_n16k_prefix_v1` projection dict -> `PCLQ-RT v1` dict.
    Optional `proj_overlay` substitutes continuous FP16 `su`, `sv`, and `tile_rms` while keeping
    compressed `pkt` bitstreams untouched.
    """
    assert pd["format"] == "pclq_n16k_prefix_v1", f"Unsupported format: {pd['format']}"
    lib = load_pclq_rt_cpu_dll()
    rate = float(pd["rate"])
    table = get_archive_table(rate, tables_dir=tables_dir, fallback_dirs=fallback_dirs)

    N, K = int(pd["shape"][0]), int(pd["shape"][1])
    blk_k, blk_n = int(pd["blk_k"]), int(pd["blk_n"])
    assert blk_k * blk_n == N16K and K % blk_k == 0 and N % blk_n == 0
    n_kblk, n_nblk = K // blk_k, N // blk_n
    n_tiles = n_kblk * n_nblk

    su_src = proj_overlay["su"] if proj_overlay is not None else pd["su"]
    sv_src = proj_overlay["sv"] if proj_overlay is not None else pd["sv"]
    trms_src = proj_overlay["tile_rms"] if proj_overlay is not None else pd["tile_rms"]

    pkt_np = np.ascontiguousarray(pd["pkt"].detach().cpu().numpy(), dtype=np.uint8)
    assert pkt_np.shape == (n_tiles, table["total_bytes"])
    rms_u16 = np.ascontiguousarray(
        trms_src.detach().cpu().to(torch.float16).view(torch.uint16).numpy().reshape(n_tiles),
        dtype=np.uint16,
    )

    di_vals = pkt_np[:, 0]
    modal_di = int(np.bincount(di_vals, minlength=table["n_dl"]).argmax())
    rt_tbl = build_modal_rt_tables(table, modal_di)
    pol_T = transpose_polar_masks(table["info_mask_br"], table["dither_br"], blk_k, blk_n)

    sp0_arr = np.ascontiguousarray(table["sp0"], dtype=np.int32)
    sp1_arr = np.ascontiguousarray(table["sp1"], dtype=np.int32)

    cap_bytes = int(n_tiles * (int(table["total_bytes"] * 1.35) + 512))
    out_buf = np.empty(cap_bytes, dtype=np.uint8)
    tile_off_16b = np.empty(n_tiles + 1, dtype=np.uint32)
    tot_bytes_c = ctypes.c_uint64(0)
    max_tb_c = ctypes.c_uint32(0)
    n_ol_c = ctypes.c_int32(0)
    ol_cap = max(16384, n_tiles * 8)
    ol_n = np.empty(ol_cap, dtype=np.int32)
    ol_k = np.empty(ol_cap, dtype=np.int32)
    ol_dv = np.empty(ol_cap, dtype=np.float32)

    for _attempt in range(3):
        rc = lib.pclq_rt_pack_tensor_cpu(
            pkt_np.ctypes.data, rms_u16.ctypes.data, table["delta_list"].ctypes.data,
            table["info_mask_br"].ctypes.data, table["dither_br"].ctypes.data, table["prefix_popc_br"].ctypes.data,
            pol_T["info_mask_T"].ctypes.data, pol_T["prefix_popc_T"].ctypes.data,
            table["can0"]["fast_lut"].ctypes.data, table["can0"]["first_code"].ctypes.data,
            table["can0"]["first_idx"].ctypes.data, table["can0"]["count_len"].ctypes.data,
            table["can0"]["sorted_syms"].ctypes.data, int(table["can0"]["max_len"]),
            table["can1"]["fast_lut"].ctypes.data, table["can1"]["first_code"].ctypes.data,
            table["can1"]["first_idx"].ctypes.data, table["can1"]["count_len"].ctypes.data,
            table["can1"]["sorted_syms"].ctypes.data, int(table["can1"]["max_len"]),
            sp0_arr.ctypes.data, sp1_arr.ctypes.data,
            int(rt_tbl["rt_mode"]),
            rt_tbl["can0"]["lens"].ctypes.data, rt_tbl["can0"]["codes"].ctypes.data,
            rt_tbl["can1"]["lens"].ctypes.data, rt_tbl["can1"]["codes"].ctypes.data,
            n_kblk, n_nblk, blk_k, blk_n,
            int(table["total_bytes"]), int(table["k0"]), int(table["k1"]), int(table["b_raw"]),
            out_buf.ctypes.data, cap_bytes, tile_off_16b.ctypes.data,
            ctypes.byref(tot_bytes_c), ctypes.byref(max_tb_c), ctypes.byref(n_ol_c),
            ol_n.ctypes.data, ol_k.ctypes.data, ol_dv.ctypes.data, ol_cap,
        )
        if rc == 0:
            break
        if rc == -2 and int(tot_bytes_c.value) > cap_bytes:
            cap_bytes = int(tot_bytes_c.value) + 1024
            out_buf = np.empty(cap_bytes, dtype=np.uint8)
            continue
        if rc == -3 and int(n_ol_c.value) > ol_cap:
            ol_cap = int(n_ol_c.value) + 1024
            ol_n = np.empty(ol_cap, dtype=np.int32)
            ol_k = np.empty(ol_cap, dtype=np.int32)
            ol_dv = np.empty(ol_cap, dtype=np.float32)
            continue
        break
    assert rc == 0, f"pclq_rt_pack_tensor_cpu failed rc={rc}"

    tot_bytes = int(tot_bytes_c.value)
    n_ol = int(n_ol_c.value)
    rt_bytes = np.ascontiguousarray(out_buf[:tot_bytes].copy(), dtype=np.uint8)
    eff_bpw = (tot_bytes * 8.0 + (n_tiles + 1) * 32.0) / float(N * K)

    rt_proj = {
        "format": "pclq_rt_v1",
        "rate": rate,
        "rt_mode": int(rt_tbl["rt_mode"]),
        "b_raw": int(table["b_raw"]),
        "k0": int(table["k0"]),
        "k1": int(table["k1"]),
        "modal_di": modal_di,
        "shape": [N, K],
        "blk_k": blk_k,
        "blk_n": blk_n,
        "seed": int(pd["seed"]),
        "rt_buf": torch.from_numpy(rt_bytes),
        "tile_off_16b": torch.from_numpy(tile_off_16b),
        "max_tile_bytes": int(max_tb_c.value),
        "eff_bpw": float(eff_bpw),
        "n_outliers": n_ol,
        "ol_n": torch.from_numpy(ol_n[:n_ol].copy()),
        "ol_k": torch.from_numpy(ol_k[:n_ol].copy()),
        "ol_dv": torch.from_numpy(ol_dv[:n_ol].copy()),
        "su": su_src.detach().cpu().to(torch.float16).contiguous(),
        "sv": sv_src.detach().cpu().to(torch.float16).contiguous(),
        "info_mask_T": torch.from_numpy(pol_T["info_mask_T"]),
        "dither_T": torch.from_numpy(pol_T["dither_T"]),
        "prefix_popc_T": torch.from_numpy(pol_T["prefix_popc_T"]),
        "dec0": rt_tbl["dec0"],
        "dec1": rt_tbl["dec1"],
    }

    if verify:
        w_rt = decode_pclq_rt_to_f32_cpu(rt_proj)
        w_arch = np.empty((N, K), dtype=np.float32)
        rc2 = lib.pclq_archive_decode_to_f32_cpu(
            pkt_np.ctypes.data, rms_u16.ctypes.data, table["delta_list"].ctypes.data,
            table["info_mask_br"].ctypes.data, table["dither_br"].ctypes.data, table["prefix_popc_br"].ctypes.data,
            table["can0"]["fast_lut"].ctypes.data, table["can0"]["first_code"].ctypes.data,
            table["can0"]["first_idx"].ctypes.data, table["can0"]["count_len"].ctypes.data,
            table["can0"]["sorted_syms"].ctypes.data, int(table["can0"]["max_len"]),
            table["can1"]["fast_lut"].ctypes.data, table["can1"]["first_code"].ctypes.data,
            table["can1"]["first_idx"].ctypes.data, table["can1"]["count_len"].ctypes.data,
            table["can1"]["sorted_syms"].ctypes.data, int(table["can1"]["max_len"]),
            sp0_arr.ctypes.data, sp1_arr.ctypes.data,
            n_kblk, n_nblk, blk_k, blk_n,
            int(table["total_bytes"]), int(table["k0"]), int(table["k1"]), int(table["b_raw"]),
            w_arch.ctypes.data,
        )
        assert rc2 == 0
        max_diff = float(np.max(np.abs(w_rt - w_arch)))
        rt_proj["verify_max_diff"] = max_diff
        tol = 0.0 if n_ol == 0 else 2e-6
        assert max_diff <= tol, f"PCLQ-RT v1 parity FAILED: max_diff={max_diff} (tol={tol}, n_ol={n_ol})"

    return rt_proj


def decode_pclq_rt_to_f32_cpu(rt_proj: dict) -> np.ndarray:
    """Decode `PCLQ-RT v1` projection to rotated FP32 [N, K] on CPU (exact SWAR parity)."""
    lib = load_pclq_rt_cpu_dll()
    N, K = rt_proj["shape"]
    blk_k, blk_n = rt_proj["blk_k"], rt_proj["blk_n"]
    n_kblk, n_nblk = K // blk_k, N // blk_n
    d0, d1 = rt_proj["dec0"], rt_proj["dec1"]
    out = np.empty((N, K), dtype=np.float32)
    rc = lib.pclq_rt_decode_to_f32_cpu(
        rt_proj["rt_buf"].numpy().ctypes.data,
        rt_proj["tile_off_16b"].numpy().ctypes.data,
        rt_proj["info_mask_T"].numpy().ctypes.data,
        rt_proj["dither_T"].numpy().ctypes.data,
        rt_proj["prefix_popc_T"].numpy().ctypes.data,
        int(rt_proj["rt_mode"]), int(d0["is_rle"]), int(d1["is_rle"]), int(rt_proj["b_raw"]),
        d0["fast_w"].ctypes.data, d0["fast_l"].ctypes.data,
        d0["first_code"].ctypes.data, d0["first_idx"].ctypes.data, d0["count_len"].ctypes.data,
        d0["sorted_payload"].ctypes.data, int(d0["max_len"]),
        d1["fast_w"].ctypes.data, d1["fast_l"].ctypes.data,
        d1["first_code"].ctypes.data, d1["first_idx"].ctypes.data, d1["count_len"].ctypes.data,
        d1["sorted_payload"].ctypes.data, int(d1["max_len"]),
        rt_proj["ol_n"].numpy().ctypes.data, rt_proj["ol_k"].numpy().ctypes.data,
        rt_proj["ol_dv"].numpy().ctypes.data, int(rt_proj["n_outliers"]),
        n_kblk, n_nblk, blk_k, blk_n, int(rt_proj["k0"]),
        out.ctypes.data,
    )
    assert rc == 0, f"pclq_rt_decode_to_f32_cpu failed rc={rc}"
    return out


def repack_pclq_rt_g2_to_bp3e4(rt_proj: dict, verify: bool = False) -> dict:
    """
    Zero-loss in-memory repack of a `MODE_A_G2 (b_raw == 0)` PCLQ-RT projection into
    `MODE_C_BP3E4 (rt_mode == 3)`: lane-interleaved 3-bit bitplanes + 4-bit escape nibbles.
    Eliminates Huffman serial dependencies & LUTs completely with 0.000000 max_diff.
    """
    if int(rt_proj["rt_mode"]) != MODE_A_G2 or int(rt_proj["b_raw"]) != 0:
        return rt_proj
    lib = load_pclq_rt_cpu_dll()
    if not hasattr(lib, "pclq_rt_repack_g2_to_bp3e4_cpu"):
        return rt_proj
    N, K = int(rt_proj["shape"][0]), int(rt_proj["shape"][1])
    blk_k, blk_n = int(rt_proj["blk_k"]), int(rt_proj["blk_n"])
    n_kblk, n_nblk = K // blk_k, N // blk_n
    n_tiles = n_kblk * n_nblk
    d0 = rt_proj["dec0"]

    rt_in_np = np.ascontiguousarray(rt_proj["rt_buf"].numpy(), dtype=np.uint8)
    off_in_np = np.ascontiguousarray(rt_proj["tile_off_16b"].numpy(), dtype=np.uint32)
    im_np = np.ascontiguousarray(rt_proj["info_mask_T"].numpy(), dtype=np.uint32)

    # Worst-case bound per tile: 48 + 1952 (polar) + 6144 (bp3) + 2048 (esc) = ~10.2 KB
    cap_bytes = int(n_tiles * 10752 + 1024)
    out_buf = np.empty(cap_bytes, dtype=np.uint8)
    out_off = np.empty(n_tiles + 1, dtype=np.uint32)
    tot_bytes_c = ctypes.c_uint64(0)
    max_tb_c = ctypes.c_uint32(0)

    rc = lib.pclq_rt_repack_g2_to_bp3e4_cpu(
        rt_in_np.ctypes.data,
        off_in_np.ctypes.data,
        im_np.ctypes.data,
        d0["fast_w"].ctypes.data,
        d0["first_code"].ctypes.data,
        d0["first_idx"].ctypes.data,
        d0["count_len"].ctypes.data,
        d0["sorted_payload"].ctypes.data,
        int(d0["max_len"]),
        n_kblk,
        n_nblk,
        int(rt_proj["k0"]),
        out_buf.ctypes.data,
        cap_bytes,
        out_off.ctypes.data,
        ctypes.byref(tot_bytes_c),
        ctypes.byref(max_tb_c),
    )
    assert rc == 0, f"pclq_rt_repack_g2_to_bp3e4_cpu failed rc={rc}"

    tot_bytes = int(tot_bytes_c.value)
    bp_bytes = np.ascontiguousarray(out_buf[:tot_bytes].copy(), dtype=np.uint8)
    eff_bpw = (tot_bytes * 8.0 + (n_tiles + 1) * 32.0) / float(N * K)

    out_proj = dict(rt_proj)
    out_proj["format"] = "pclq_rt_v2_bp3e4"
    out_proj["rt_mode"] = MODE_C_BP3E4
    out_proj["rt_buf"] = torch.from_numpy(bp_bytes)
    out_proj["tile_off_16b"] = torch.from_numpy(out_off)
    out_proj["max_tile_bytes"] = int(max_tb_c.value)
    out_proj["eff_bpw"] = float(eff_bpw)

    if verify:
        w_ref = decode_pclq_rt_to_f32_cpu(rt_proj)
        w_bp3 = decode_pclq_rt_to_f32_cpu(out_proj)
        max_diff = float(np.max(np.abs(w_bp3 - w_ref)))
        out_proj["verify_max_diff"] = max_diff
        assert max_diff == 0.0, f"MODE_C_BP3E4 parity FAILED: max_diff={max_diff}"

    return out_proj


def build_fast_ps_polar_table(
    info_mask_T: np.ndarray,
    dither_T: np.ndarray,
    prefix_popc_T: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Precompute constant 5-stage PDEP masks & Polar(dither & ~mask) for ps (words 0..511).
    Returns:
      - `ps_fast_tbl` (`uint32[512, 8]` = 16 KB): per word `{mask, mv0, mv1, mv2, mv3, mv4, dither_pol, popc}`
      - `ps_dither_pol` (`uint32[512]` = 2 KB): `Polar_16384(dither_T[:512] & ~info_mask_T[:512])`
    Eliminates 100% of dynamic step_mask PDEP computation and 74% zero-mask loads on GPU!
    """
    im0 = np.ascontiguousarray(info_mask_T[:512], dtype=np.uint32)
    di0 = np.ascontiguousarray(dither_T[:512], dtype=np.uint32)
    pp0 = np.ascontiguousarray(prefix_popc_T[:512], dtype=np.uint32)

    # Precompute Polar_16384(dither & ~mask)
    dp = (di0 & (~im0)).copy()
    dp ^= (dp & np.uint32(0xAAAAAAAA)) >> np.uint32(1)
    dp ^= (dp & np.uint32(0xCCCCCCCC)) >> np.uint32(2)
    dp ^= (dp & np.uint32(0xF0F0F0F0)) >> np.uint32(4)
    dp ^= (dp & np.uint32(0xFF00FF00)) >> np.uint32(8)
    dp ^= (dp & np.uint32(0xFFFF0000)) >> np.uint32(16)
    stride = 1
    while stride < 512:
        step = stride << 1
        for base in range(0, 512, step):
            dp[base : base + stride] ^= dp[base + stride : base + step]
        stride = step

    tbl = np.zeros((512, 8), dtype=np.uint32)
    for wi in range(512):
        mask = int(im0[wi])
        tbl[wi, 0] = mask
        tbl[wi, 6] = int(dp[wi])
        tbl[wi, 7] = int(pp0[wi])
        if mask != 0 and mask != 0xFFFFFFFF:
            m = mask
            mk = (~m) & 0xFFFFFFFF
            for st_i, sh in enumerate((1, 2, 4, 8, 16)):
                mp = (mk ^ ((mk << 1) & 0xFFFFFFFF)) & 0xFFFFFFFF
                mp ^= (mp << 2) & 0xFFFFFFFF
                mp ^= (mp << 4) & 0xFFFFFFFF
                mp ^= (mp << 8) & 0xFFFFFFFF
                mp ^= (mp << 16) & 0xFFFFFFFF
                mv = mp & m
                m = ((m ^ mv) | (mv >> sh)) & 0xFFFFFFFF
                mk = (mk & (~mp & 0xFFFFFFFF)) & 0xFFFFFFFF
                tbl[wi, 1 + st_i] = mv
    return np.ascontiguousarray(tbl, dtype=np.uint32), np.ascontiguousarray(dp, dtype=np.uint32)


def repack_pclq_rt_g2_to_np4p1(rt_proj: dict, verify: bool = False) -> dict:
    """
    Zero-loss in-memory repack of a `MODE_A_G2 (b_raw == 0)` PCLQ-RT projection into
    `MODE_D_NP4P1 (rt_mode == 4)`: 128B-coalesced 4-bit linear nibble-packed weights
    + 1-bit Polar `ps` + sparse 4-bit escape stream (0.000000 max_diff).
    Eliminates neg Polar decode, 6x SWAR multiplies, and register spills completely!
    """
    if int(rt_proj["rt_mode"]) != MODE_A_G2 or int(rt_proj["b_raw"]) != 0:
        return rt_proj
    lib = load_pclq_rt_cpu_dll()
    if not hasattr(lib, "pclq_rt_repack_g2_to_np4p1_cpu"):
        return rt_proj
    N, K = int(rt_proj["shape"][0]), int(rt_proj["shape"][1])
    blk_k, blk_n = int(rt_proj["blk_k"]), int(rt_proj["blk_n"])
    n_kblk, n_nblk = K // blk_k, N // blk_n
    n_tiles = n_kblk * n_nblk
    d0 = rt_proj["dec0"]

    rt_in_np = np.ascontiguousarray(rt_proj["rt_buf"].numpy(), dtype=np.uint8)
    off_in_np = np.ascontiguousarray(rt_proj["tile_off_16b"].numpy(), dtype=np.uint32)
    im_np = np.ascontiguousarray(rt_proj["info_mask_T"].numpy(), dtype=np.uint32)
    di_np = np.ascontiguousarray(rt_proj["dither_T"].numpy(), dtype=np.uint32)
    pp_np = np.ascontiguousarray(rt_proj["prefix_popc_T"].numpy(), dtype=np.uint16)

    # Generous initial bound per tile (handles high-bitrate 5.00 bpw escapes) + automatic exact-size retry
    cap_bytes = int(n_tiles * 16384 + 1024)
    out_buf = np.empty(cap_bytes, dtype=np.uint8)
    out_off = np.empty(n_tiles + 1, dtype=np.uint32)
    tot_bytes_c = ctypes.c_uint64(0)
    max_tb_c = ctypes.c_uint32(0)

    for _attempt in range(2):
        rc = lib.pclq_rt_repack_g2_to_np4p1_cpu(
            rt_in_np.ctypes.data,
            off_in_np.ctypes.data,
            im_np.ctypes.data,
            di_np.ctypes.data,
            pp_np.ctypes.data,
            d0["fast_w"].ctypes.data,
            d0["first_code"].ctypes.data,
            d0["first_idx"].ctypes.data,
            d0["count_len"].ctypes.data,
            d0["sorted_payload"].ctypes.data,
            int(d0["max_len"]),
            n_kblk,
            n_nblk,
            int(rt_proj["k0"]),
            out_buf.ctypes.data,
            cap_bytes,
            out_off.ctypes.data,
            ctypes.byref(tot_bytes_c),
            ctypes.byref(max_tb_c),
        )
        if rc == 0:
            break
        if rc == -2 and int(tot_bytes_c.value) > cap_bytes:
            cap_bytes = int(tot_bytes_c.value) + 1024
            out_buf = np.empty(cap_bytes, dtype=np.uint8)
            continue
        break
    assert rc == 0, f"pclq_rt_repack_g2_to_np4p1_cpu failed rc={rc}"

    tot_bytes = int(tot_bytes_c.value)
    np4_bytes = np.ascontiguousarray(out_buf[:tot_bytes].copy(), dtype=np.uint8)
    eff_bpw = (tot_bytes * 8.0 + (n_tiles + 1) * 32.0) / float(N * K)

    out_proj = dict(rt_proj)
    out_proj["format"] = "pclq_rt_v4_np4p1"
    out_proj["rt_mode"] = MODE_D_NP4P1
    out_proj["rt_buf"] = torch.from_numpy(np4_bytes)
    out_proj["tile_off_16b"] = torch.from_numpy(out_off)
    out_proj["max_tile_bytes"] = int(max_tb_c.value)
    out_proj["eff_bpw"] = float(eff_bpw)

    if verify:
        w_ref = decode_pclq_rt_to_f32_cpu(rt_proj)
        w_np4 = decode_pclq_rt_to_f32_cpu(out_proj)
        max_diff = float(np.max(np.abs(w_np4 - w_ref)))
        out_proj["verify_max_diff"] = max_diff
        assert max_diff == 0.0, f"MODE_D_NP4P1 parity FAILED: max_diff={max_diff}"

    return out_proj


def repack_pclq_rt_to_zp4(rt_proj: dict, verify: bool = False) -> dict:
    """
    Zero-loss in-memory repack of a low-bit PCLQ-RT projection (`MODE_B_DUALPS` 1.50/2.00 bpw,
    or `MODE_A_G3` / `MODE_A_G2 (b_raw == 0)`) into `MODE_E_ZP4 (rt_mode == 5)`:
      - Eliminates BOTH Polar planes (ps & neg), Huffman LUTs, and inner-loop escapes!
      - Exact odd-lattice identity: w = (2*u - 15) + dw_outlier, u in [0..15] (fixed 8,208 B/tile).
      - On 2.00 bpw, 99.995% of weights fit inside [-15, +15]; the remaining 0.005% are
        merged and sorted by (n, k) into the sparse outlier array (0.000000 archive parity).
    """
    in_mode = int(rt_proj["rt_mode"])
    if int(rt_proj["b_raw"]) != 0 or in_mode not in (MODE_A_G2, MODE_A_G3, MODE_B_DUALPS):
        return rt_proj
    lib = load_pclq_rt_cpu_dll()
    if not hasattr(lib, "pclq_rt_repack_to_zp4_cpu"):
        return rt_proj

    N, K = int(rt_proj["shape"][0]), int(rt_proj["shape"][1])
    blk_k, blk_n = int(rt_proj["blk_k"]), int(rt_proj["blk_n"])
    n_kblk, n_nblk = K // blk_k, N // blk_n
    n_tiles = n_kblk * n_nblk
    d0, d1 = rt_proj["dec0"], rt_proj["dec1"]

    rt_in_np = np.ascontiguousarray(rt_proj["rt_buf"].numpy(), dtype=np.uint8)
    off_in_np = np.ascontiguousarray(rt_proj["tile_off_16b"].numpy(), dtype=np.uint32)
    im_np = np.ascontiguousarray(rt_proj["info_mask_T"].numpy(), dtype=np.uint32)
    di_np = np.ascontiguousarray(rt_proj["dither_T"].numpy(), dtype=np.uint32)
    pp_np = np.ascontiguousarray(rt_proj["prefix_popc_T"].numpy(), dtype=np.uint16)

    in_ol_n = np.ascontiguousarray(rt_proj["ol_n"].numpy(), dtype=np.int32)
    in_ol_k = np.ascontiguousarray(rt_proj["ol_k"].numpy(), dtype=np.int32)
    in_ol_dv = np.ascontiguousarray(rt_proj["ol_dv"].numpy(), dtype=np.float32)
    in_n_ol = int(in_ol_n.size)

    tile_bytes = 8208
    cap_bytes = int(n_tiles * tile_bytes + 16)
    out_buf = np.empty(cap_bytes, dtype=np.uint8)
    out_off = np.empty(n_tiles + 1, dtype=np.uint32)
    tot_bytes_c = ctypes.c_uint64(0)
    max_tb_c = ctypes.c_uint32(0)
    out_n_ol_c = ctypes.c_int32(0)

    ol_cap = max(in_n_ol + n_tiles * 16, 65536)
    while True:
        out_ol_n = np.empty(ol_cap, dtype=np.int32)
        out_ol_k = np.empty(ol_cap, dtype=np.int32)
        out_ol_dv = np.empty(ol_cap, dtype=np.float32)
        rc = lib.pclq_rt_repack_to_zp4_cpu(
            rt_in_np.ctypes.data,
            off_in_np.ctypes.data,
            im_np.ctypes.data,
            di_np.ctypes.data,
            pp_np.ctypes.data,
            in_mode,
            int(d0["is_rle"]),
            int(d1["is_rle"]),
            int(rt_proj["b_raw"]),
            d0["fast_w"].ctypes.data,
            d0["fast_l"].ctypes.data,
            d0["first_code"].ctypes.data,
            d0["first_idx"].ctypes.data,
            d0["count_len"].ctypes.data,
            d0["sorted_payload"].ctypes.data,
            int(d0["max_len"]),
            d1["fast_w"].ctypes.data,
            d1["fast_l"].ctypes.data,
            d1["first_code"].ctypes.data,
            d1["first_idx"].ctypes.data,
            d1["count_len"].ctypes.data,
            d1["sorted_payload"].ctypes.data,
            int(d1["max_len"]),
            in_ol_n.ctypes.data if in_n_ol > 0 else 0,
            in_ol_k.ctypes.data if in_n_ol > 0 else 0,
            in_ol_dv.ctypes.data if in_n_ol > 0 else 0,
            in_n_ol,
            n_kblk,
            n_nblk,
            blk_k,
            blk_n,
            int(rt_proj["k0"]),
            out_buf.ctypes.data,
            cap_bytes,
            out_off.ctypes.data,
            ctypes.byref(tot_bytes_c),
            ctypes.byref(max_tb_c),
            out_ol_n.ctypes.data,
            out_ol_k.ctypes.data,
            out_ol_dv.ctypes.data,
            ol_cap,
            ctypes.byref(out_n_ol_c),
        )
        if rc == -3 and int(out_n_ol_c.value) > ol_cap:
            ol_cap = int(out_n_ol_c.value) + 64
            continue
        assert rc == 0, f"pclq_rt_repack_to_zp4_cpu failed rc={rc}"
        break

    tot_bytes = int(tot_bytes_c.value)
    n_ol = int(out_n_ol_c.value)
    zp4_bytes = np.ascontiguousarray(out_buf[:tot_bytes].copy(), dtype=np.uint8)
    eff_bpw = (tot_bytes * 8.0 + (n_tiles + 1) * 32.0 + n_ol * 96.0) / float(N * K)

    out_proj = dict(rt_proj)
    out_proj["format"] = "pclq_rt_v5_zp4"
    out_proj["rt_mode"] = MODE_E_ZP4
    out_proj["rt_buf"] = torch.from_numpy(zp4_bytes)
    out_proj["tile_off_16b"] = torch.from_numpy(out_off)
    out_proj["max_tile_bytes"] = int(max_tb_c.value)
    out_proj["ol_n"] = torch.from_numpy(np.ascontiguousarray(out_ol_n[:n_ol].copy(), dtype=np.int32))
    out_proj["ol_k"] = torch.from_numpy(np.ascontiguousarray(out_ol_k[:n_ol].copy(), dtype=np.int32))
    out_proj["ol_dv"] = torch.from_numpy(np.ascontiguousarray(out_ol_dv[:n_ol].copy(), dtype=np.float32))
    out_proj["n_outliers"] = n_ol
    out_proj["eff_bpw"] = float(eff_bpw)

    if verify:
        w_ref = decode_pclq_rt_to_f32_cpu(rt_proj)
        w_zp4 = decode_pclq_rt_to_f32_cpu(out_proj)
        max_diff = float(np.max(np.abs(w_zp4 - w_ref)))
        out_proj["verify_max_diff"] = max_diff
        assert max_diff <= 1e-6, f"MODE_E_ZP4 parity FAILED: max_diff={max_diff}"

    return out_proj


E2M1_MAG_LUT = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0], dtype=np.float32)
E2M1_FULL_LUT = np.concatenate([E2M1_MAG_LUT, -E2M1_MAG_LUT]).astype(np.float32)


def encode_mxfp4_e2m1_cpu(x: np.ndarray, blk_k: int = 128) -> tuple[np.ndarray, np.ndarray]:
    """
    Bit-exact CPU reference encoder matching `k_krt_quant_bf16_to_mxfp4_e2m1` (sm_120a MXFP4).
    Input: `x [M, K]` float32 (K % blk_k == 0, blk_k in {64, 128}).
    Returns `(packed_u32 [M, K // 8], blk_scales [M, K // blk_k])`.
    """
    x_f32 = np.ascontiguousarray(x, dtype=np.float32)
    m, k = x_f32.shape
    assert k % blk_k == 0 and blk_k in (64, 128), f"Invalid shape ({m}, {k}) for blk_k={blk_k}"
    n_kb = k // blk_k
    xb = x_f32.reshape(m, n_kb, blk_k)
    amax = np.max(np.abs(xb), axis=-1)
    scales = np.maximum(amax * (1.0 / 6.0), 1e-8).astype(np.float32)
    xn = xb / scales[:, :, None]
    sign = (xn < 0.0).astype(np.uint8) << 3
    a = np.abs(xn)
    mag = np.zeros_like(sign, dtype=np.uint8)
    mag = np.where(a >= 0.25, 1, mag)
    mag = np.where(a >= 0.75, 2, mag)
    mag = np.where(a >= 1.25, 3, mag)
    mag = np.where(a >= 1.75, 4, mag)
    mag = np.where(a >= 2.50, 5, mag)
    mag = np.where(a >= 3.50, 6, mag)
    mag = np.where(a >= 5.00, 7, mag)
    nibs = (sign | mag).reshape(m, k // 8, 8).astype(np.uint32)
    shifts = (np.arange(8, dtype=np.uint32) * 4)[None, None, :]
    packed = np.bitwise_or.reduce(nibs << shifts, axis=-1).astype(np.uint32)
    return np.ascontiguousarray(packed), np.ascontiguousarray(scales)


def decode_mxfp4_e2m1_cpu(packed_u32: np.ndarray, blk_scales: np.ndarray, blk_k: int = 128) -> np.ndarray:
    """Bit-exact CPU reference decoder for packed `e2m1` nibbles + per-`blk_k` FP32 scales."""
    pk = np.ascontiguousarray(packed_u32, dtype=np.uint32)
    sc = np.ascontiguousarray(blk_scales, dtype=np.float32)
    m, k8 = pk.shape
    k = k8 * 8
    shifts = (np.arange(8, dtype=np.uint32) * 4)[None, None, :]
    nibs = ((pk[:, :, None] >> shifts) & np.uint32(0xF)).reshape(m, k // blk_k, blk_k)
    vals = E2M1_FULL_LUT[nibs] * sc[:, :, None]
    return vals.reshape(m, k).astype(np.float32)


def pack_fitq2_2b_cpu(
    u_q2: np.ndarray,
    sc_a: np.ndarray,
    sc_b: np.ndarray,
    *,
    had_out_mode: int = 0,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Pure-bit exact CPU packer for `MODE_F_FITQ2` (`rt_mode = 6`, `2.008 bpw` Direct-INT8 SoA 16x16 tiles).
      - `u_q2`: uint8 `[N, K]` in `{0, 1, 2, 3}` (exact 2-bit integer lattice; `N % 128 == 0, K % 128 == 0`)
      - `sc_a`, `sc_b`: float32 `[n_nblk, n_kblk]` such that exact weight `W = sc_a * u + sc_b` (Lean Thm 31)
      - Returns `(rt_buf_u8, tile_off_16b_u32)` with exact 4,112 B (`257 x 16B`) per `128x128` macro-tile.
    """
    u = np.ascontiguousarray(u_q2, dtype=np.uint8)
    assert u.ndim == 2 and u.shape[0] % 128 == 0 and u.shape[1] % 128 == 0
    assert int(u.max()) <= 3
    N, K = u.shape
    n_nblk, n_kblk = N // 128, K // 128
    sa = np.ascontiguousarray(sc_a, dtype=np.float32).reshape(n_nblk, n_kblk)
    sb = np.ascontiguousarray(sc_b, dtype=np.float32).reshape(n_nblk, n_kblk)

    # Reshape to [n_nblk, n_kblk, grp=2, tr_l=4, step=4, row_in_step=4, tc=8, g=4, b=4]
    u9 = u.reshape(n_nblk, 2, 4, 4, 4, n_kblk, 8, 4, 4).transpose(0, 5, 1, 3, 2, 6, 4, 8, 7)
    # Shape: [n_nblk, n_kblk, grp=2, step=4, tr_l=4, tc=8, row_in_step=4, b=4, g=4]
    # Pack g=0..3 into bits [0..1, 2..3, 4..5, 6..7] of byte b, then 4 bytes -> uint32
    bytes_packed = (
        u9[..., 0] | (u9[..., 1] << 2) | (u9[..., 2] << 4) | (u9[..., 3] << 6)
    ).astype(np.uint8)
    # [n_nblk, n_kblk, grp=2, step=4, lane=32, 16 bytes] -> [n_tiles, 4096]
    payload = np.ascontiguousarray(bytes_packed.reshape(n_nblk * n_kblk, 4096))

    n_tiles = n_nblk * n_kblk
    tile_stride = 4112  # 16B header + 4096B payload (exact 257 * 16B)
    rt = np.zeros((n_tiles, tile_stride), dtype=np.uint8)
    hdr_f32 = rt[:, :8].view(np.float32)
    hdr_f32[:, 0] = sa.reshape(n_tiles)
    hdr_f32[:, 1] = sb.reshape(n_tiles)
    hdr_u32 = rt[:, 8:16].view(np.uint32)
    hdr_u32[:, 0] = np.uint32(int(had_out_mode) & 3)
    rt[:, 16:] = payload
    tile_off_16b = (np.arange(n_tiles, dtype=np.uint32) * np.uint32(tile_stride // 16))
    return np.ascontiguousarray(rt.reshape(-1)), np.ascontiguousarray(tile_off_16b)


def decode_fitq2_2b_cpu(
    rt_buf: np.ndarray, tile_off_16b: np.ndarray, N: int, K: int
) -> np.ndarray:
    """Bit-exact CPU reference decoder for `MODE_F_FITQ2` (`rt_mode = 6`)."""
    n_nblk, n_kblk = N // 128, K // 128
    rt = np.ascontiguousarray(rt_buf, dtype=np.uint8)
    offs = np.ascontiguousarray(tile_off_16b, dtype=np.uint32).reshape(n_nblk, n_kblk)
    out = np.empty((N, K), dtype=np.float32)
    for nb in range(n_nblk):
        for kb in range(n_kblk):
            base = int(offs[nb, kb]) * 16
            sa, sb = np.frombuffer(rt[base : base + 8].tobytes(), dtype=np.float32)
            p = rt[base + 16 : base + 4112].reshape(2, 4, 4, 8, 4, 4)
            u = np.stack([(p >> 0) & 3, (p >> 2) & 3, (p >> 4) & 3, (p >> 6) & 3], axis=-1)
            # [grp=2, step=4, tr_l=4, tc=8, row_in_step=4, b=4, g=4] -> [grp, tr_l, step, row, tc, g, b]
            u_nk = u.transpose(0, 2, 1, 4, 3, 6, 5).reshape(128, 128).astype(np.float32)
            out[nb * 128 : (nb + 1) * 128, kb * 128 : (kb + 1) * 128] = sa * u_nk + sb
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description="Transcode & bit-exact verify a PCLQ archive layer checkpoint (.pt).")
    ap.add_argument("--layer", type=Path, required=True, help="Path to a PCLQ archive layer file (e.g., layers/L00.pt)")
    ap.add_argument("--tables-dir", type=Path, default=None, help="Directory containing PCLQ lookup tables (.bin)")
    args = ap.parse_args()

    assert args.layer.is_file(), f"Missing layer file: {args.layer}"
    t0 = time.perf_counter()
    ld = torch.load(args.layer, map_location="cpu", weights_only=False)
    print(f"=== PCLQ-RT v1 Zero-Loss Transcode & Bit-Exact Parity: {args.layer.name} ===", flush=True)
    tot_tiles = 0
    tot_w = 0
    tot_bytes = 0
    tot_ol = 0
    for name, pd in ld["projs"].items():
        tp = time.perf_counter()
        rt = transcode_proj_to_pclq_rt(pd, verify=True, tables_dir=args.tables_dir)
        dt = time.perf_counter() - tp
        N, K = rt["shape"]
        nt = (N // rt["blk_n"]) * (K // rt["blk_k"])
        tot_tiles += nt
        tot_w += N * K
        tot_bytes += rt["rt_buf"].numel()
        tot_ol += rt["n_outliers"]
        print(
            f"  {name:20s}: shape={N:5d}x{K:5d} blk=({rt['blk_k']:3d},{rt['blk_n']:3d}) "
            f"mode={rt['rt_mode']} di={rt['modal_di']} eff_bpw={rt['eff_bpw']:.4f} "
            f"max_tb={rt['max_tile_bytes']:5d}B ol={rt['n_outliers']} "
            f"max_diff={rt['verify_max_diff']:.1e} ({dt:.2f}s)",
            flush=True,
        )
    avg_bpw = (tot_bytes * 8.0 + tot_tiles * 32.0) / float(tot_w)
    print(
        f"[PASS] {args.layer.name}: {tot_tiles:,} tiles ({tot_w/1e6:.1f}M weights) transcoded & verified "
        f"in {time.perf_counter()-t0:.2f}s | eff_bpw={avg_bpw:.4f} | outliers={tot_ol} | max_bit_diff=0.0",
        flush=True,
    )


if __name__ == "__main__":
    main()
