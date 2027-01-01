"""
PCLQ N=16,384 Lookup Table Loader (Pure Python / NumPy)
=======================================================
Loads binary Polar-Coded Lattice Quantization tables (`DP160001` format)
and deterministically derives canonical prefix decode tables & bit-reversed
Polar masks for `PCLQ-RT v1` transcoding.
"""
from __future__ import annotations

import math
import os
import struct
from pathlib import Path

import numpy as np

N16K = 16384
FAST_BITS = 10
FAST_SIZE = 1 << FAST_BITS
MAX_CANON_STRIDE = 22

DEFAULT_TABLES_DIR = Path(__file__).resolve().parent.parent / "tables"


def resolve_table_path(
    rate: float,
    tables_dir: Path | str | None = None,
    fallback_dirs: list[Path | str] | tuple[Path | str, ...] | None = None,
) -> Path:
    """Resolve the binary table file for `rate` from explicit dir, `PCLQ_TABLES_DIR`, `<repo>/tables`, or fallback dirs (e.g. `model_dir`)."""
    tag = f"{round(float(rate), 2):.2f}".replace(".", "p") + "b"
    search_dirs: list[Path] = []
    if tables_dir is not None:
        search_dirs.append(Path(tables_dir))
    env_dir = os.environ.get("PCLQ_TABLES_DIR")
    if env_dir:
        search_dirs.append(Path(env_dir))
    search_dirs.append(DEFAULT_TABLES_DIR)
    if fallback_dirs:
        for fd in fallback_dirs:
            if fd is not None:
                search_dirs.append(Path(fd))

    seen: set[Path] = set()
    checked: list[Path] = []
    for base in search_dirs:
        try:
            key = base.resolve()
        except OSError:
            key = base
        if key in seen:
            continue
        seen.add(key)
        checked.append(base)
        for name in (f"pclq_n16k_{tag}.bin", f"dualps_n16k_{tag}.bin"):
            cand = base / name
            if cand.is_file():
                return cand
    raise FileNotFoundError(
        f"Missing PCLQ table for rate={rate:.2f}b "
        f"(looked for pclq_n16k_{tag}.bin / dualps_n16k_{tag}.bin in {[str(d) for d in checked]}; "
        f"set PCLQ_TABLES_DIR or pass tables_dir)"
    )


def _bitrev14_table() -> np.ndarray:
    idx = np.arange(N16K, dtype=np.int32)
    rev = np.zeros(N16K, dtype=np.int32)
    for b in range(14):
        rev = (rev << 1) | ((idx >> b) & 1)
    return rev


def _pack_16k_bitrev(bits_nat: np.ndarray, rev14: np.ndarray) -> np.ndarray:
    bits_br = bits_nat[rev14].reshape(512, 32)
    shifts = (np.uint32(1) << np.arange(32, dtype=np.uint32))[None, :]
    return (bits_br.astype(np.uint32) * shifts).sum(axis=1, dtype=np.uint32)


def build_canonical_tables_all_di(lens_flat: np.ndarray, n_dl: int, stride: int) -> dict:
    """Deterministically derive canonical prefix codes + 2-stage decode tables from code lengths."""
    lens_2d = lens_flat.reshape(n_dl, stride)
    max_len = int(lens_2d.max())
    assert 1 <= max_len <= 20, f"Unsupported max_len={max_len}"

    codes = np.zeros((n_dl, stride), dtype=np.uint32)
    fast_lut = np.zeros((n_dl, FAST_SIZE), dtype=np.uint32)
    first_code = np.zeros((n_dl, MAX_CANON_STRIDE), dtype=np.uint32)
    first_idx = np.zeros((n_dl, MAX_CANON_STRIDE), dtype=np.uint16)
    count_len = np.zeros((n_dl, MAX_CANON_STRIDE), dtype=np.uint16)
    sorted_syms = np.zeros((n_dl, stride), dtype=np.uint16)

    for di in range(n_dl):
        lv = lens_2d[di]
        order = np.argsort(lv.astype(np.int32) * (stride + 1) + np.arange(stride, dtype=np.int32))
        sorted_syms[di] = order.astype(np.uint16)
        cnts = np.bincount(lv, minlength=max_len + 1)
        code = 0
        idx = 0
        fl = fast_lut[di]
        cd = codes[di]
        for l in range(1, max_len + 1):
            c_l = int(cnts[l])
            first_code[di, l] = code
            first_idx[di, l] = idx
            count_len[di, l] = c_l
            if c_l > 0:
                if l <= FAST_BITS:
                    shift = FAST_BITS - l
                    fill = 1 << shift
                    for k in range(c_l):
                        sym = int(order[idx + k])
                        cd[sym] = code
                        base = code << shift
                        fl[base : base + fill] = (sym << 5) | l
                        code += 1
                else:
                    for k in range(c_l):
                        sym = int(order[idx + k])
                        cd[sym] = code
                        code += 1
                idx += c_l
            code <<= 1

    return {
        "max_len": max_len,
        "codes": codes.reshape(-1),
        "fast_lut": fast_lut.reshape(-1),
        "first_code": first_code.reshape(-1),
        "first_idx": first_idx.reshape(-1),
        "count_len": count_len.reshape(-1),
        "sorted_syms": sorted_syms.reshape(-1),
    }


def load_pclq_n16k_table(bin_path: Path) -> dict:
    """Load a binary PCLQ N=16,384 table (`DP160001` format) for transcoding."""
    raw = Path(bin_path).read_bytes()
    assert raw[:8] == b"DP160001", f"Bad table magic in {bin_path}"
    off = 8
    rate, d_sh = struct.unpack_from("<ff", raw, off)
    off += 8
    n_dl, payload_budget_bits, b_raw, di_warm, k0, k1 = struct.unpack_from("<iiiiii", raw, off)
    off += 24
    sp0 = struct.unpack_from("<11i", raw, off)
    off += 44
    sp1 = struct.unpack_from("<11i", raw, off)
    off += 44

    i0 = np.frombuffer(raw, dtype=np.uint8, count=N16K, offset=off).copy()
    off += N16K
    d0 = np.frombuffer(raw, dtype=np.uint8, count=N16K, offset=off).copy()
    off += N16K
    i1 = np.frombuffer(raw, dtype=np.uint8, count=N16K, offset=off).copy()
    off += N16K
    d1 = np.frombuffer(raw, dtype=np.uint8, count=N16K, offset=off).copy()
    off += N16K

    delta_list = np.frombuffer(raw, dtype=np.float32, count=n_dl, offset=off).copy()
    off += n_dl * 4
    st0, st1 = sp0[10], sp1[10]
    lens0 = np.frombuffer(raw, dtype=np.uint8, count=n_dl * st0, offset=off).copy()
    off += n_dl * st0
    lens1 = np.frombuffer(raw, dtype=np.uint8, count=n_dl * st1, offset=off).copy()
    off += n_dl * st1
    est0 = np.frombuffer(raw, dtype=np.float32, count=n_dl * 65, offset=off).copy()
    off += n_dl * 65 * 4
    est1 = np.frombuffer(raw, dtype=np.float32, count=n_dl * 65, offset=off).copy()
    off += n_dl * 65 * 4
    assert off == len(raw), f"Unexpected trailing bytes in {bin_path}"

    total_bits = int(round(float(rate) * N16K))
    assert total_bits % 8 == 0
    total_bytes = total_bits // 8
    assert total_bits - 8 - k0 - k1 - b_raw * N16K == payload_budget_bits

    rev14 = _bitrev14_table()
    im0_br = _pack_16k_bitrev(i0, rev14)
    im1_br = _pack_16k_bitrev(i1, rev14)
    di0_br = _pack_16k_bitrev(d0, rev14)
    di1_br = _pack_16k_bitrev(d1, rev14)
    info_mask_br = np.concatenate([im0_br, im1_br])
    dither_br = np.concatenate([di0_br, di1_br])

    def _prefix_popc(masks_u32: np.ndarray) -> np.ndarray:
        pc = np.array([int(x).bit_count() for x in masks_u32], dtype=np.int32)
        pref = np.zeros(len(masks_u32), dtype=np.uint16)
        pref[1:] = np.cumsum(pc[:-1], dtype=np.uint16)
        return pref

    pp0 = _prefix_popc(im0_br)
    pp1 = _prefix_popc(im1_br)
    assert int(pp0[-1]) + int(im0_br[-1]).bit_count() == k0
    assert int(pp1[-1]) + int(im1_br[-1]).bit_count() == k1
    prefix_popc_br = np.concatenate([pp0, pp1])

    can0 = build_canonical_tables_all_di(lens0, n_dl, st0)
    can1 = build_canonical_tables_all_di(lens1, n_dl, st1)

    log_d0, log_d1 = math.log(float(delta_list[0])), math.log(float(delta_list[-1]))
    inv_log_step = float(n_dl - 1) / (log_d1 - log_d0)

    return {
        "rate": float(rate),
        "d_sh": float(d_sh),
        "n_dl": int(n_dl),
        "total_bytes": int(total_bytes),
        "payload_budget_bits": int(payload_budget_bits),
        "b_raw": int(b_raw),
        "di_warm": int(di_warm),
        "k0": int(k0),
        "k1": int(k1),
        "sp0": sp0,
        "sp1": sp1,
        "delta_list": delta_list,
        "lens0": lens0,
        "lens1": lens1,
        "est0": est0,
        "est1": est1,
        "info_mask_br": info_mask_br,
        "dither_br": dither_br,
        "prefix_popc_br": prefix_popc_br,
        "can0": can0,
        "can1": can1,
        "log_delta0": float(log_d0),
        "inv_log_step": float(inv_log_step),
    }
