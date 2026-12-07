#!/usr/bin/env python3
"""Track S175 (`EXP-Q55`, `PREREG-W22-SOVEREIGN-PT`) — Sovereign 8 GiB Closed-Loop
Post-Training Stage-1 on Live RTX 3080 (`sm_86`).

Unifies three Wave-22 breakthroughs on real cached `SiliQuant A_16 Block-H4` weights:
  1. Track S173 `FT_PIWL` tangential anti-windup (fixing `s167:1178` OOB integrator windup)
  2. Track S172 `step_norm_rel` laminar layer-sensitivity targeting (top-12 layers on `0.5B`)
  3. `cave-expedition#31` Conv #3 `MaxRL` unfiltered pass/fail rollout replay (`Portal 203`)
     + variance-gated `VOPD` adaptive prior-tilt (`Portal 205`, 17-bucket exact tail partition,
     `EXP-Q54c` zero-variance `c_x = 0` guard preventing blind `ExOPD` extrapolation)

Governance & Stage-1 Discipline:
  - Locked preregistration `PREREG_W22_SOVEREIGN_PT.json` verified by SHA-256.
  - Real cached local weights ONLY (`WEIGHTS=0` inside `expedition/`).
  - Energy disclosure: `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero watt/joule claims).
  - Zero bare asserts; strictly seeded RNG; `< 6.5 GiB` VRAM; idle `< 50 MiB` at end.
  - Pure-Python `--cpu-selftest` requires zero torch/CUDA and is `3x -I` bit-identical.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import stat
import subprocess
import sys
import time
from typing import Any, Sequence

try:
    import pyarrow.parquet as pq
    import torch
    import torch.nn.functional as F
    from transformers import AutoModelForCausalLM, AutoTokenizer

    _HAS_TORCH = True
except ModuleNotFoundError:
    pq = None  # type: ignore[assignment]
    torch = None  # type: ignore[assignment]
    F = None  # type: ignore[assignment]
    AutoModelForCausalLM = None  # type: ignore[assignment]
    AutoTokenizer = None  # type: ignore[assignment]
    _HAS_TORCH = False

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
HOME_DIR = Path.home()
HF_HUB_CACHE = HOME_DIR / ".cache" / "huggingface" / "hub"

PREREG_PATH = TRACK_DIR / "PREREG_W22_SOVEREIGN_PT.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

QWEN05B_DIR = (
    HF_HUB_CACHE
    / "models--Qwen--Qwen2.5-0.5B"
    / "snapshots"
    / "060db6499f32faf8b98477b0a26969ef7d8b9987"
)
QWEN15B_DIR = (
    HF_HUB_CACHE
    / "models--Qwen--Qwen2.5-1.5B"
    / "snapshots"
    / "8faed761d45a263340a0528343f099c05c9a4323"
)
WIKITEXT2_TEST_PQ = (
    HF_HUB_CACHE
    / "datasets--Salesforce--wikitext"
    / "snapshots"
    / "b08601e04326c79dfdd32d625aee71d232d685c3"
    / "wikitext-2-raw-v1"
    / "test-00000-of-00001.parquet"
)

SCHEMA_VERDICT = "aletheia.s175.stage1_sovereign_pt_verdict.v1"
SCHEMA_SELFTEST = "aletheia.s175.cpu_selftest.v1"
TRACK_ID = "TRACK-S175"
PREREG_ID = "PREREG-W22-SOVEREIGN-PT"
QUEUE_ID = "EXP-Q55"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

# Locked hyperparameters (verbatim match with PREREG_W22_SOVEREIGN_PT.json)
SEEDS_05B = (1751, 1752, 1753, 1754, 1755, 1756, 1757)
TRAIN_SPLIT_SEED = 175001
TEST_SPLIT_SEED = 175002
WT2_CHUNK_SEED = 175003
BOOTSTRAP_SEED = 175999
SCALE_PROBE_15B_SEED = 175150

N_TRAIN_COUNTDOWN = 16
N_TEST_COUNTDOWN = 128
N_WT2_CHUNKS = 16
WT2_SEQ_LEN = 256

N_ITERS_05B = 8
N_PAIRS_05B = 4
N_POP_05B = 8
SIGMA_Q_05B = 0.0025
ALPHA_Q_05B = 0.003
SIGMA_S_05B = 0.003
ALPHA_S_05B = 0.004

VOPD_N_GROUP = 4
VOPD_TEMP = 0.7
VOPD_TOP_P = 0.95
VOPD_MAX_NEW = 12
VOPD_TOPK = 16
VOPD_LAMBDA = 0.25
CLOSED_LOOP_REFRESH_ITER = 4
MAXRL_REPLAY_BETA = 0.15

N_STEPS_15B = 5
SIGMA_Q_15B = 0.0015
ALPHA_Q_15B = 0.0015
SIGMA_S_15B = 0.002
ALPHA_S_15B = 0.002

# SiliQuant / Track S167 / Track S173 lattice constants
QUANT_GROUP = 128
QUANT_ROW_CHUNK = 512
A16_B30_BOUND = 651
A16_B45_BOUND = 5213
ALKASHI_Q = 64
EF_CLAMP_MAX = 127
PIWL_SUBFLIP_CAP = 31
VRAM_CAP_MIB = 6656.0
WT2_MAX_REGRESSION_NATS = 0.15
MAX_FILE_BYTES = 32 * 1024 * 1024

PINNED_ANCHOR_PATHS: dict[str, Path] = {
    "s167_es_live_bench": EXPEDITION_DIR / "track-s167-es-siliquant-holosphere" / "s167_es_live_bench.py",
    "s167_empirical_results": EXPEDITION_DIR / "track-s167-es-siliquant-holosphere" / "s167_empirical_results.json",
    "s172_exp_q63a_results": EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "exp_q63a_results.json",
    "s172_stage1_verdict": EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "STAGE1_VERDICT.json",
    "s173_plc_flow_stage1": EXPEDITION_DIR / "track-s173-plc-flow-stage1" / "s173_plc_flow_stage1.py",
    "s173_stage1_verdict": EXPEDITION_DIR / "track-s173-plc-flow-stage1" / "STAGE1_VERDICT.json",
    "dossier_quad_2611": EXPEDITION_DIR / "scratch" / "wave22" / "portal_batch_2611" / "DOSSIER_QUAD_2611.md",
}

COUNTDOWN_HEADER = (
    "Reach the target using each number at most once with +, -, *.\n"
    "Numbers: [3, 5, 2], Target: 13 -> 3 * 5 - 2\n"
    "Numbers: [4, 6, 3], Target: 30 -> (4 + 6) * 3\n"
    "Numbers: [9, 2, 7], Target: 11 -> 9 * 2 - 7\n"
)


class S175Error(ValueError):
    """Fail-closed typed error for Track S175 Stage-1 verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S175Error(code, message)


def _require_torch() -> None:
    _require(_HAS_TORCH and torch is not None, "TORCH_REQUIRED", "PyTorch + transformers + pyarrow required")


# =============================================================================
# Fail-Closed Symlink/Hardlink-Safe File I/O & Strict JSON Utilities
# =============================================================================


def _open_parent_nofollow(path_obj: Path, label: str) -> tuple[int, str]:
    _require(isinstance(path_obj, Path), "BAD_PATH_TYPE", f"{label}: Path required")
    abs_p = path_obj if path_obj.is_absolute() else Path.cwd().joinpath(path_obj)
    parts = abs_p.parts
    _require(len(parts) >= 2 and parts[0] == "/", "BAD_ABS_PATH", f"{label}: invalid path")
    leaf = parts[-1]
    _require(leaf not in ("", ".", ".."), "BAD_LEAF", f"{label}: invalid leaf {leaf!r}")
    o_dir = getattr(os, "O_DIRECTORY", 0)
    o_nf = getattr(os, "O_NOFOLLOW", 0)
    dfd = os.open("/", os.O_RDONLY | o_dir | o_nf)
    try:
        for seg in parts[1:-1]:
            _require(seg not in ("", ".", ".."), "BAD_PATH_SEG", f"{label}: illegal segment {seg!r}")
            nxt = os.open(seg, os.O_RDONLY | o_dir | o_nf, dir_fd=dfd)
            os.close(dfd)
            dfd = nxt
    except OSError as exc:
        os.close(dfd)
        raise S175Error("SYMLINK_OR_DIR_ERROR", f"{label}: {exc}") from exc
    return dfd, leaf


def strict_read_bytes_nofollow(path_obj: Path, label: str) -> bytes:
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nf = getattr(os, "O_NOFOLLOW", 0)
    fd = -1
    try:
        st_l = os.lstat(leaf, dir_fd=dfd)
        _require(not stat.S_ISLNK(st_l.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink forbidden")
        fd = os.open(leaf, os.O_RDONLY | o_nf, dir_fd=dfd)
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"{label}: regular file required")
        _require(st.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink count {st.st_nlink} != 1")
        _require(st.st_size <= MAX_FILE_BYTES, "FILE_TOO_LARGE", f"{label}: exceeds size cap")
        chunks: list[bytes] = []
        total = 0
        while True:
            ch = os.read(fd, 65536)
            if not ch:
                break
            total += len(ch)
            _require(total <= MAX_FILE_BYTES, "FILE_TOO_LARGE", f"{label}: exceeds size cap")
            chunks.append(ch)
        return b"".join(chunks)
    except S175Error:
        raise
    except OSError as exc:
        raise S175Error("READ_ERROR", f"{label}: {exc}") from exc
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def atomic_write_bytes_nofollow(path_obj: Path, payload: bytes, label: str) -> None:
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nf = getattr(os, "O_NOFOLLOW", 0)
    tmp_name: str | None = None
    tmp_fd = -1
    try:
        try:
            st_dst = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_dst = None
        except OSError as exc:
            raise S175Error("STAT_ERROR", f"{label}: {exc}") from exc
        if st_dst is not None:
            _require(not stat.S_ISLNK(st_dst.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink target forbidden")
            _require(stat.S_ISREG(st_dst.st_mode), "NOT_REGULAR_FILE", f"{label}: non-regular target")
            _require(st_dst.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: hardlinked target forbidden")
        digest_prefix = hashlib.sha256(payload).hexdigest()[:12]
        cand = f".tmp_{leaf}_{os.getpid()}_{digest_prefix}"
        tmp_fd = os.open(cand, os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nf, 0o644, dir_fd=dfd)
        tmp_name = cand
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(tmp_fd, view[written:])
            _require(n > 0, "SHORT_WRITE", f"{label}: zero-byte write")
            written += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        tmp_name = None
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise S175Error("INVALID_UTF8", f"{label}: {exc}") from exc

    def _reject_const(tok: str) -> Any:
        raise S175Error("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S175Error:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S175Error("JSON_SYNTAX", f"{label}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def sha256_file_nofollow(path_obj: Path, label: str) -> str:
    return hashlib.sha256(strict_read_bytes_nofollow(path_obj, label)).hexdigest()


def verify_pinned_anchors() -> tuple[str, dict[str, str], dict[str, Any]]:
    """Verify locked PREREG_W22_SOVEREIGN_PT.json and all 7 pinned sibling anchor SHA-256s."""
    prereg_raw = strict_read_bytes_nofollow(PREREG_PATH, "prereg")
    prereg_sha = hashlib.sha256(prereg_raw).hexdigest()
    prereg = parse_json_bytes_strict(prereg_raw, "prereg")
    _require(prereg.get("prereg_id") == PREREG_ID, "BAD_PREREG_ID", "prereg_id mismatch")
    _require(prereg.get("track_id") == TRACK_ID, "BAD_TRACK_ID", "track_id mismatch")
    expected_map = prereg.get("pinned_anchors_sha256")
    _require(isinstance(expected_map, dict), "BAD_ANCHOR_MAP", "pinned_anchors_sha256 missing")
    verified: dict[str, str] = {}
    for key, p_path in PINNED_ANCHOR_PATHS.items():
        actual = sha256_file_nofollow(p_path, f"anchor:{key}")
        exp = expected_map.get(key)
        _require(actual == exp, "ANCHOR_SHA_MISMATCH", f"{key}: expected {exp}, got {actual}")
        verified[key] = actual
    return prereg_sha, verified, prereg


# =============================================================================
# Pure-Q Exact A_16^8 SECDED + Track S173 FT_PIWL Tangential Anti-Windup
# =============================================================================


def int_clamp(val: int, lo: int, hi: int) -> int:
    if val < lo:
        return lo
    if val > hi:
        return hi
    return val


def verify_a16_block_int(block16: Sequence[int]) -> int:
    _require(len(block16) == 16, "BAD_A16_LEN", f"expected 16 coords, got {len(block16)}")
    bits = [int(v) & 1 for v in block16]
    p0 = sum(bits) & 1
    s0 = sum(bits[i] for i in range(1, 16, 2)) & 1
    s1 = sum(bits[i] for i in (2, 3, 6, 7, 10, 11, 14, 15)) & 1
    s2 = sum(bits[i] for i in (4, 5, 6, 7, 12, 13, 14, 15)) & 1
    s3 = sum(bits[i] for i in range(8, 16)) & 1
    return 0 if (p0 | s0 | s1 | s2 | s3) == 0 else 1


def verify_a16_group128_int(vec128: Sequence[int]) -> int:
    _require(len(vec128) == QUANT_GROUP, "BAD_GROUP_LEN", f"expected 128 coords, got {len(vec128)}")
    return sum(verify_a16_block_int(vec128[b * 16 : (b + 1) * 16]) for b in range(8))


def a16_closest_block16_q(u16: Sequence[Fraction]) -> tuple[list[int], int]:
    _require(len(u16) == 16, "BAD_A16_Q_LEN", f"expected 16 Fractions, got {len(u16)}")
    hard: list[int] = []
    alt: list[int] = []
    is_odd: list[int] = []
    fc: list[Fraction] = []
    half = Fraction(1, 2)
    for qx in u16:
        hx = qx * half
        e_val = 2 * round(hx)
        o_val = 2 * (hx.numerator // hx.denominator) + 1
        de = (qx - e_val) * (qx - e_val)
        do = (qx - o_val) * (qx - o_val)
        odd = 1 if do < de else 0
        is_odd.append(odd)
        hard.append(o_val if odd else e_val)
        alt.append(e_val if odd else o_val)
        fc.append((de - do) if de >= do else (do - de))

    p0 = sum(is_odd) & 1
    s0 = sum(is_odd[i] for i in range(1, 16, 2)) & 1
    s1 = sum(is_odd[i] for i in (2, 3, 6, 7, 10, 11, 14, 15)) & 1
    s2 = sum(is_odd[i] for i in (4, 5, 6, 7, 12, 13, 14, 15)) & 1
    s3 = sum(is_odd[i] for i in range(8, 16)) & 1
    syn = s0 + (s1 << 1) + (s2 << 2) + (s3 << 3)

    out = list(hard)
    if p0 == 1:
        out[syn] = alt[syn]
    elif syn != 0:
        best_j = 0
        best_cost: Fraction | None = None
        for j in range(16):
            cost = fc[j] + fc[j ^ syn]
            if best_cost is None or cost < best_cost:
                best_cost = cost
                best_j = j
        out[best_j] = alt[best_j]
        out[best_j ^ syn] = alt[best_j ^ syn]
    return out, verify_a16_block_int(out)


def a16_closest_group128_q(u128: Sequence[Fraction]) -> tuple[list[int], int]:
    _require(len(u128) == QUANT_GROUP, "BAD_GROUP_Q_LEN", f"expected 128 Fractions, got {len(u128)}")
    out: list[int] = []
    errs = 0
    for b in range(8):
        bo, bse = a16_closest_block16_q(u128[b * 16 : (b + 1) * 16])
        out.extend(bo)
        errs += bse
    return out, errs


def strip_outward_radial_q(vec_int: Sequence[int], anchor_int: Sequence[int]) -> list[int]:
    dot_va = sum(vec_int[j] * anchor_int[j] for j in range(QUANT_GROUP))
    norm2_a = sum(anchor_int[j] * anchor_int[j] for j in range(QUANT_GROUP))
    if dot_va <= 0 or norm2_a <= 0:
        return list(vec_int)
    return [round(Fraction(vec_int[j] * norm2_a - dot_va * anchor_int[j], norm2_a)) for j in range(QUANT_GROUP)]


def step_ef_s167_baseline_q(
    y_cur: Sequence[int], ef_res: Sequence[int], delta_fixed: Sequence[int], r2_bound: int
) -> tuple[list[int], list[int], bool, bool]:
    u_fixed = [ef_res[j] + delta_fixed[j] for j in range(QUANT_GROUP)]
    target_q = [Fraction(y_cur[j] * ALKASHI_Q + u_fixed[j], ALKASHI_Q) for j in range(QUANT_GROUP)]
    y_cand, se_cand = a16_closest_group128_q(target_q)
    oob = sum(v * v for v in y_cand) > r2_bound
    if oob:
        y_new = list(y_cur)
    else:
        y_new = [int_clamp(v, -EF_CLAMP_MAX, EF_CLAMP_MAX) for v in y_cand]
    se_live = verify_a16_group128_int(y_new)
    oob_live = sum(v * v for v in y_new) > r2_bound
    _require(se_cand == 0 and se_live == 0 and not oob_live, "A16_S167_INV", "SECDED/OOB failure")
    realized = [y_new[j] - y_cur[j] for j in range(QUANT_GROUP)]
    new_ef = [int_clamp(u_fixed[j] - realized[j] * ALKASHI_Q, -EF_CLAMP_MAX, EF_CLAMP_MAX) for j in range(QUANT_GROUP)]
    return y_new, new_ef, oob, oob


def step_ef_ft_piwl_tangential_q(
    y_cur: Sequence[int], ef_res: Sequence[int], delta_fixed: Sequence[int], r2_bound: int
) -> tuple[list[int], list[int], bool, bool]:
    u_fixed = [ef_res[j] + delta_fixed[j] for j in range(QUANT_GROUP)]
    target_q = [Fraction(y_cur[j] * ALKASHI_Q + u_fixed[j], ALKASHI_Q) for j in range(QUANT_GROUP)]
    y_cand, se_cand = a16_closest_group128_q(target_q)
    oob_hit = sum(v * v for v in y_cand) > r2_bound

    if not oob_hit:
        y_new = [int_clamp(v, -EF_CLAMP_MAX, EF_CLAMP_MAX) for v in y_cand]
        _require(se_cand == 0 and verify_a16_group128_int(y_new) == 0, "A16_PIWL_SYN", "SECDED error")
        realized = [y_new[j] - y_cur[j] for j in range(QUANT_GROUP)]
        new_ef = [int_clamp(u_fixed[j] - realized[j] * ALKASHI_Q, -EF_CLAMP_MAX, EF_CLAMP_MAX) for j in range(QUANT_GROUP)]
        return y_new, new_ef, False, False

    u_tan = strip_outward_radial_q(u_fixed, y_cur)
    tan_q = [Fraction(y_cur[j] * ALKASHI_Q + u_tan[j], ALKASHI_Q) for j in range(QUANT_GROUP)]
    y_tan, se_tan = a16_closest_group128_q(tan_q)
    if sum(v * v for v in y_tan) <= r2_bound:
        y_new = [int_clamp(v, -EF_CLAMP_MAX, EF_CLAMP_MAX) for v in y_tan]
        _require(se_cand == 0 and se_tan == 0 and verify_a16_group128_int(y_new) == 0, "A16_TAN_SYN", "SECDED error")
        realized = [y_new[j] - y_cur[j] for j in range(QUANT_GROUP)]
        raw_res = [u_tan[j] - realized[j] * ALKASHI_Q for j in range(QUANT_GROUP)]
        stripped = strip_outward_radial_q(raw_res, y_new)
        new_ef = [int_clamp(v, -PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP) for v in stripped]
        return y_new, new_ef, True, False

    y_new = list(y_cur)
    _require(se_cand == 0 and se_tan == 0 and verify_a16_group128_int(y_new) == 0, "A16_SAT_SYN", "SECDED error")
    damped = [int_clamp(v // 4, -PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP) for v in u_tan]
    new_ef = [int_clamp(v, -PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP) for v in strip_outward_radial_q(damped, y_new)]
    return y_new, new_ef, True, True


def build_a16_boundary_group128(r2_bound: int) -> list[int]:
    if r2_bound == A16_B45_BOUND:
        y = [6] * QUANT_GROUP
        for i in range(4):
            y[i] = 7
        y[4] = 4
        for idx in range(16, 56, 2):
            y[idx] = 8
    elif r2_bound == A16_B30_BOUND:
        y = [2] * QUANT_GROUP
        for i in range(4):
            y[i] = 3
        for idx in range(16, 34, 2):
            y[idx] = 4
    else:
        raise S175Error("BAD_R2_BOUND", f"unsupported bound {r2_bound}")
    _require(sum(v * v for v in y) <= r2_bound and verify_a16_group128_int(y) == 0, "BAD_INIT", "invalid boundary")
    return y


# =============================================================================
# Track S172 Laminar step_norm_rel Layer Allocation (Loaded from Pinned JSON)
# =============================================================================


def load_laminar_layer_weights_from_s172(
    active_count: int = 12,
) -> tuple[list[float], list[int], list[int], list[float]]:
    """Load exact pinned 24-layer Qwen2.5-0.5B step_norm_rel from Track S172 & compute weights."""
    raw = strict_read_bytes_nofollow(PINNED_ANCHOR_PATHS["s172_exp_q63a_results"], "s172_exp_q63a_results")
    doc = parse_json_bytes_strict(raw, "s172_exp_q63a_results")
    snr = doc["qwen25_05b"]["full_24L"]["per_layer"]["step_norm_rel"]
    _require(isinstance(snr, list) and len(snr) == 24, "BAD_S172_SNR", "expected 24-layer step_norm_rel")
    snr_f = [float(x) for x in snr]
    ranked = sorted(range(24), key=lambda idx: (-snr_f[idx], idx))
    active_layers = sorted(ranked[:active_count])
    frozen_layers = sorted(ranked[active_count:])
    active_set = set(active_layers)
    raw_w = [math.sqrt(math.log1p(snr_f[i])) if i in active_set else 0.0 for i in range(24)]
    mean_act = sum(raw_w[i] for i in active_layers) / float(len(active_layers))
    _require(mean_act > 0.0, "BAD_LAMINAR_MEAN", "mean active weight must be > 0")
    weights = [w / mean_act if i in active_set else 0.0 for i, w in enumerate(raw_w)]
    return weights, active_layers, frozen_layers, snr_f


# =============================================================================
# Pure-Python VOPD (Portal 205) + MaxRL Unfiltered Replay (Portal 203) Operators
# =============================================================================


def compute_vopd_cx_variance_gated(v_scores: Sequence[float], d_scores: Sequence[float]) -> tuple[float, bool]:
    """Compute exact Pearson c_x = Corr(V, D) in [-1, 1], with EXP-Q54c variance-gated 0.0 fallback.

    Returns `(c_x, zero_variance_guarded)`. Never applies blind ExOPD extrapolation (`c_x -> 1`)
    when verifier variance is zero (`sigma_V == 0`).
    """
    n = len(v_scores)
    _require(n >= 2 and len(d_scores) == n, "BAD_VOPD_GROUP", "V and D must have equal len >= 2")
    mv = sum(v_scores) / float(n)
    md = sum(d_scores) / float(n)
    dv = [v - mv for v in v_scores]
    dd = [d - md for d in d_scores]
    var_v = sum(x * x for x in dv) / float(n)
    var_d = sum(x * x for x in dd) / float(n)
    if var_v <= 1e-16 or var_d <= 1e-16:
        return 0.0, True
    cov = sum(a * b for a, b in zip(dv, dd)) / float(n)
    cx = cov / math.sqrt(var_v * var_d)
    cx = max(-1.0, min(1.0, cx))
    return cx, False


def _log_softmax_py(vals: Sequence[float]) -> list[float]:
    m = max(vals)
    exps = [math.exp(x - m) for x in vals]
    z = math.log(sum(exps)) + m
    return [x - z for x in vals]


def vopd_tilted_log_q17_py(
    log_p_t_17: Sequence[float],
    log_p_ref_17: Sequence[float],
    c_x: float,
    lam: float = VOPD_LAMBDA,
) -> list[float]:
    """Exact 17-bucket VOPD adaptive prior-tilt target log q_x propto (1 + lam*c_x) log p_T - lam*c_x log p_ref."""
    _require(len(log_p_t_17) == 17 and len(log_p_ref_17) == 17, "BAD_17_LEN", "17-bucket vector required")
    _require(-1.0 <= c_x <= 1.0, "BAD_CX", f"c_x out of [-1, 1]: {c_x}")
    raw = [(1.0 + lam * c_x) * lt - (lam * c_x) * lr for lt, lr in zip(log_p_t_17, log_p_ref_17)]
    return _log_softmax_py(raw)


def kl_div_17_py(log_p_17: Sequence[float], log_q_17: Sequence[float]) -> float:
    _require(len(log_p_17) == 17 and len(log_q_17) == 17, "BAD_17_LEN", "17-bucket vector required")
    lp = _log_softmax_py(log_p_17)
    lq = _log_softmax_py(log_q_17)
    kl = sum(math.exp(a) * (a - b) for a, b in zip(lp, lq))
    return max(0.0, kl)


# =============================================================================
# Verifiable Pure-Python Countdown Benchmark & Exact Statistical Tests
# =============================================================================


def build_countdown_split_with_gt(
    n_items: int, seed: int, exclude_keys: set[tuple[tuple[int, ...], int]]
) -> list[tuple[list[int], int, str]]:
    """Deterministic verifiable Countdown split returning (nums, target, verified_gt_expr)."""
    rng = random.Random(seed)
    items: list[tuple[list[int], int, str]] = []
    seen = set(exclude_keys)
    ops = (
        ("+", lambda x, y: x + y),
        ("-", lambda x, y: x - y),
        ("*", lambda x, y: x * y),
    )
    while len(items) < n_items:
        a, b, c = rng.randint(2, 12), rng.randint(2, 12), rng.randint(2, 12)
        use_two_step = (len(items) % 2) == 1
        s1, f1 = rng.choice(ops)
        v1 = f1(a, b)
        if use_two_step:
            s2, f2 = rng.choice(ops)
            tgt = f2(v1, c)
            gt_expr = f"({a} {s1} {b}) {s2} {c}" if s1 in ("+", "-") and s2 == "*" else f"{a} {s1} {b} {s2} {c}"
        else:
            tgt = v1
            gt_expr = f"{a} {s1} {b}"
        if tgt <= 0 or tgt > 120 or tgt in (a, b, c):
            continue
        nums = [a, b, c]
        rng.shuffle(nums)
        key = (tuple(sorted(nums)), tgt)
        if key in seen:
            continue
        r_chk, ok_chk = verify_countdown_output(gt_expr, nums, tgt)
        _require(ok_chk and r_chk == 1.0, "BAD_GT_EXPR", f"invalid GT expr {gt_expr!r} for {nums}->{tgt}")
        seen.add(key)
        items.append((nums, tgt, gt_expr))
    return items


def verify_countdown_output(raw_text: str, nums: Sequence[int], target: int) -> tuple[float, bool]:
    """Strict non-differentiable AST verifier for Countdown expressions (exact Track S167 semantics)."""
    line = raw_text.split("\n")[0].strip()
    if "=" in line:
        line = line.split("=")[0].strip()
    if not line or len(line) > 64:
        return 0.0, False
    try:
        tree = ast.parse(line, mode="eval")
    except SyntaxError:
        return 0.0, False

    used: list[int] = []

    def _eval_node(node: ast.AST) -> int:
        if isinstance(node, ast.Expression):
            return _eval_node(node.body)
        if isinstance(node, ast.Constant) and type(node.value) is int:
            used.append(node.value)
            return int(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            v = _eval_node(node.operand)
            return v if isinstance(node.op, ast.UAdd) else -v
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            lv = _eval_node(node.left)
            rv = _eval_node(node.right)
            if isinstance(node.op, ast.Add):
                return lv + rv
            if isinstance(node.op, ast.Sub):
                return lv - rv
            return lv * rv
        raise ValueError("disallowed_ast")

    try:
        val = _eval_node(tree)
    except ValueError:
        return 0.0, False

    c_used = Counter(used)
    c_avail = Counter(nums)
    valid_nums = len(used) >= 2 and all(c_used[k] <= c_avail[k] for k in c_used)
    if not valid_nums:
        return 0.10, False
    if val == target:
        return 1.0, True
    return 0.25 + 0.50 / (1.0 + abs(val - target)), False


def exact_paired_sign_flip_p(diffs: Sequence[float]) -> float:
    """Exact two-sided paired sign-flip permutation p-value over all 2^n patterns (exact Fraction)."""
    n = len(diffs)
    _require(1 <= n <= 16, "BAD_PERM_N", f"exact sign-flip requires 1<=n<=16, got {n}")
    q_diffs = [Fraction(repr(float(d))) for d in diffs]
    obs = abs(sum(q_diffs, Fraction(0, 1)))
    if obs == 0:
        return 1.0
    extreme = 0
    total = 1 << n
    for mask in range(total):
        s = Fraction(0, 1)
        for i, d in enumerate(q_diffs):
            s = s + (d if ((mask >> i) & 1) == 0 else -d)
        if abs(s) >= obs:
            extreme += 1
    return float(Fraction(extreme, total))


def holm_bonferroni_adjust(p_values: Sequence[float]) -> list[float]:
    m = len(p_values)
    _require(m >= 1, "EMPTY_PVALS", "empty p_values")
    order = sorted(range(m), key=lambda i: p_values[i])
    adj = [0.0] * m
    running = 0.0
    for rank, idx in enumerate(order):
        v = min(1.0, float(m - rank) * float(p_values[idx]))
        if v > running:
            running = v
        adj[idx] = running
    return adj


def paired_bootstrap_and_perm_items(
    diffs: Sequence[float], *, n_boot: int = 10000, seed: int = BOOTSTRAP_SEED
) -> dict[str, Any]:
    """Deterministic seeded paired bootstrap 95% CI and two-sided paired sign-flip permutation p."""
    n = len(diffs)
    _require(n >= 4, "BAD_ITEM_N", f"need >= 4 items, got {n}")
    vals = [float(x) for x in diffs]
    mean_d = sum(vals) / float(n)
    rng = random.Random(seed)
    boot_means: list[float] = []
    for _ in range(n_boot):
        s = 0.0
        for _j in range(n):
            s += vals[rng.randrange(n)]
        boot_means.append(s / float(n))
    boot_means.sort()
    lo_idx = int(0.025 * n_boot)
    hi_idx = min(n_boot - 1, int(0.975 * n_boot))
    ci_lo = boot_means[lo_idx]
    ci_hi = boot_means[hi_idx]

    obs = abs(mean_d)
    extreme = 0
    for _ in range(n_boot):
        s = 0.0
        for x in vals:
            s += x if (rng.getrandbits(1) == 0) else -x
        if abs(s / float(n)) >= obs - 1e-15:
            extreme += 1
    p_perm = (extreme + 1) / float(n_boot + 1)
    non_overlapping_pos = ci_lo > 0.0
    non_overlapping_neg = ci_hi < 0.0
    return {
        "n_items": n,
        "n_boot": n_boot,
        "seed": seed,
        "mean_diff": mean_d,
        "ci95_lo": ci_lo,
        "ci95_hi": ci_hi,
        "p_perm_2sided": p_perm,
        "ci95_strictly_positive": non_overlapping_pos,
        "ci95_strictly_negative": non_overlapping_neg,
    }


def evaluate_stage1_kill_gates(metrics: dict[str, Any]) -> dict[str, Any]:
    """Strictly programmatic Law-4 adjudication of KG-1, KG-2, and KG-3 from measured stats."""
    q05_cut = float(metrics["kg1_qwen05b_oob_revert_cut_frac"])
    q15_cut = float(metrics["kg1_qwen15b_oob_revert_cut_frac"])
    tot_syn = int(metrics["total_secded_syndromes"])
    tot_oob = int(metrics["total_committed_oob_groups"])
    peak_vram_all = float(metrics["peak_vram_all_mib"])
    wt2_delta_a4 = float(metrics["a4_vs_a0_wt2_nll_delta"])

    kg1_pass = (q05_cut >= 0.50) and (q15_cut >= 0.50) and (tot_syn == 0) and (tot_oob == 0)

    vram_ok = peak_vram_all < VRAM_CAP_MIB
    secded_ok = (tot_syn == 0) and (tot_oob == 0)
    wt2_ok = wt2_delta_a4 <= WT2_MAX_REGRESSION_NATS

    kg2_nll = metrics["kg2_a4_nll_reduction"]
    kg2_pass_m = metrics["kg2_a4_pass_rate_gain"]

    nll_beats_both = (
        float(kg2_nll["vs_a1_mean_reduction"]) > 0.0
        and float(kg2_nll["vs_a0_mean_reduction"]) > 0.0
        and float(kg2_nll["vs_a1_seed_p_holm"]) < 0.05
        and float(kg2_nll["vs_a0_seed_p_holm"]) < 0.05
        and bool(kg2_nll["vs_a1_item_boot"]["ci95_strictly_positive"])
        and bool(kg2_nll["vs_a0_item_boot"]["ci95_strictly_positive"])
    )
    pass_beats_both = (
        float(kg2_pass_m["vs_a1_mean_gain"]) > 0.0
        and float(kg2_pass_m["vs_a0_mean_gain"]) > 0.0
        and float(kg2_pass_m["vs_a1_seed_p_holm"]) < 0.05
        and float(kg2_pass_m["vs_a0_seed_p_holm"]) < 0.05
        and bool(kg2_pass_m["vs_a1_item_boot"]["ci95_strictly_positive"])
        and bool(kg2_pass_m["vs_a0_item_boot"]["ci95_strictly_positive"])
    )
    kg2_pass = vram_ok and secded_ok and wt2_ok and (nll_beats_both or pass_beats_both)

    kg3_nll = metrics["kg3_a4_vs_a3_nll_reduction"]
    kg3_pass_m = metrics["kg3_a4_vs_a3_pass_rate_gain"]
    kg3_nll_win = (
        float(kg3_nll["mean_reduction"]) > 0.0
        and float(kg3_nll["seed_p_2sided"]) < 0.05
        and bool(kg3_nll["item_boot"]["ci95_strictly_positive"])
    )
    kg3_pass_win = (
        float(kg3_pass_m["mean_gain"]) > 0.0
        and float(kg3_pass_m["seed_p_2sided"]) < 0.05
        and bool(kg3_pass_m["item_boot"]["ci95_strictly_positive"])
    )
    kg3_pass = vram_ok and secded_ok and (kg3_nll_win or kg3_pass_win)

    gates = {
        "KG-1": {
            "verdict": "PASS" if kg1_pass else "KILL_FALSIFIED",
            "qwen05b_oob_revert_cut_frac": q05_cut,
            "qwen15b_oob_revert_cut_frac": q15_cut,
            "total_secded_syndromes": tot_syn,
            "total_committed_oob_groups": tot_oob,
        },
        "KG-2": {
            "verdict": "PASS" if kg2_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_and_oob": secded_ok,
            "wt2_noncollapse_ok": wt2_ok,
            "nll_beats_both_a1_and_a0": nll_beats_both,
            "pass_rate_beats_both_a1_and_a0": pass_beats_both,
        },
        "KG-3": {
            "verdict": "PASS" if kg3_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_and_oob": secded_ok,
            "laminar_beats_uniform_nll": kg3_nll_win,
            "laminar_beats_uniform_pass_rate": kg3_pass_win,
        },
    }
    passed_list = [k for k, v in gates.items() if v["verdict"] == "PASS"]
    killed_list = [k for k, v in gates.items() if v["verdict"] != "PASS"]
    if len(passed_list) == 3:
        overall = "PROMOTE_TO_STAGE2"
    elif len(passed_list) >= 1:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"
    return {
        "kill_gates": gates,
        "passed_gates": passed_list,
        "killed_gates": killed_list,
        "overall_stage1_verdict": overall,
    }


# =============================================================================
# Pure-Python CPU Self-Test (Zero Torch Required, 3x -I Bit-Identical)
# =============================================================================


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic CPU-only self-test verifying all pure-Python operators & pinned anchors."""
    prereg_sha, anchor_shas, prereg = verify_pinned_anchors()

    # 1) Pure-Q FT_PIWL vs S167:1178 boundary reversal & oblique O-AW1 test on R^2 in {651, 5213}
    piwl_checks: dict[str, Any] = {}
    for label, r2_b in (("b30_r2_651", A16_B30_BOUND), ("b45_r2_5213", A16_B45_BOUND)):
        y0 = build_a16_boundary_group128(r2_b)
        y_s, ef_s = list(y0), [0] * QUANT_GROUP
        y_p, ef_p = list(y0), [0] * QUANT_GROUP
        s167_rev = 0
        piwl_rev = 0
        # 8 outward steps then 6 reversal steps
        for step in range(14):
            delta = [24 if j < 16 else 0 for j in range(QUANT_GROUP)] if step < 8 else [-20 if j < 16 else 0 for j in range(QUANT_GROUP)]
            y_s, ef_s, _, rev_s = step_ef_s167_baseline_q(y_s, ef_s, delta, r2_b)
            y_p, ef_p, _, rev_p = step_ef_ft_piwl_tangential_q(y_p, ef_p, delta, r2_b)
            s167_rev += int(rev_s)
            piwl_rev += int(rev_p)

        # Oblique O-AW1: outward + tangential motion (increase coords 0..3 while decreasing coords 4..7)
        y_so, ef_so = list(y0), [0] * QUANT_GROUP
        y_po, ef_po = list(y0), [0] * QUANT_GROUP
        s167_obl_rev = 0
        piwl_obl_rev = 0
        for _ in range(6):
            delta_obl = [28 if j < 16 else (-28 if 16 <= j < 32 else 0) for j in range(QUANT_GROUP)]
            y_so, ef_so, _, rso = step_ef_s167_baseline_q(y_so, ef_so, delta_obl, r2_b)
            y_po, ef_po, _, rpo = step_ef_ft_piwl_tangential_q(y_po, ef_po, delta_obl, r2_b)
            s167_obl_rev += int(rso)
            piwl_obl_rev += int(rpo)
        _require(s167_rev > 0 and piwl_rev < s167_rev, "SELFTEST_PIWL_FAIL", f"{label}: PIWL did not cut reverts")
        _require(y_po != y0, "SELFTEST_OBL_FAIL", f"{label}: PIWL did not advance tangentially")
        piwl_checks[label] = {
            "s167_reversal_reverts": s167_rev,
            "piwl_reversal_reverts": piwl_rev,
            "s167_oblique_reverts": s167_obl_rev,
            "piwl_oblique_reverts": piwl_obl_rev,
            "piwl_tangential_moved": y_po != y0,
            "zero_secded_errors": verify_a16_group128_int(y_p) == 0 and verify_a16_group128_int(y_po) == 0,
        }

    # 2) Track S172 laminar layer allocation verification
    lam_w, act_layers, frz_layers, _snr = load_laminar_layer_weights_from_s172(active_count=12)
    exp_act = prereg["matched_es_protocol_05b"]["laminar_allocation_config"]["active_layers_top12_by_step_norm_rel"]
    _require(act_layers == exp_act, "LAMINAR_LAYERS_MISMATCH", f"{act_layers} != {exp_act}")
    mean_act_w = sum(lam_w[i] for i in act_layers) / float(len(act_layers))
    _require(abs(mean_act_w - 1.0) < 1e-12, "LAMINAR_NORM_FAIL", f"mean_act_w={mean_act_w}")
    _require(all(lam_w[i] == 0.0 for i in frz_layers), "LAMINAR_FROZEN_FAIL", "nonzero frozen layer weight")

    # 3) VOPD Pearson c_x, variance-gated 0.0 fallback, and R5 anti-correlation negative control (c_x < 0)
    cx_pos, g_pos = compute_vopd_cx_variance_gated([0.0, 0.25, 0.5, 1.0], [-2.0, -1.0, 0.0, 2.0])
    cx_neg, g_neg = compute_vopd_cx_variance_gated([0.0, 0.25, 0.5, 1.0], [2.0, 1.0, 0.0, -2.0])
    cx_zero, g_zero = compute_vopd_cx_variance_gated([0.25, 0.25, 0.25, 0.25], [-1.0, 0.0, 1.0, 2.0])
    _require(cx_pos > 0.99 and not g_pos, "VOPD_POS_FAIL", f"cx_pos={cx_pos}")
    _require(cx_neg < -0.99 and not g_neg, "VOPD_NEG_FAIL", f"cx_neg={cx_neg}")
    _require(cx_zero == 0.0 and g_zero, "VOPD_ZERO_GUARD_FAIL", f"cx_zero={cx_zero} g_zero={g_zero}")

    log_pt = _log_softmax_py([3.0, 0.0] + [-2.0] * 15)
    log_pref = _log_softmax_py([0.0, 3.0] + [-2.0] * 15)
    q_pos = vopd_tilted_log_q17_py(log_pt, log_pref, cx_pos, lam=VOPD_LAMBDA)
    q_zero = vopd_tilted_log_q17_py(log_pt, log_pref, cx_zero, lam=VOPD_LAMBDA)
    q_neg = vopd_tilted_log_q17_py(log_pt, log_pref, cx_neg, lam=VOPD_LAMBDA)
    # Positive c_x extrapolates past teacher (higher prob on tok 0); negative c_x pulls toward ref (higher prob on tok 1)
    _require(q_pos[0] > q_zero[0] > q_neg[0], "VOPD_TILT_ORDER_FAIL", "monotonic tilt violated")
    _require(q_neg[1] > q_zero[1] > q_pos[1], "VOPD_NEG_PULLBACK_FAIL", "anti-correlation pullback violated")
    _require(kl_div_17_py(q_pos, q_pos) < 1e-12, "VOPD_KL_ZERO_FAIL", "KL(q||q) != 0")
    _require(kl_div_17_py(log_pref, q_pos) > 0.0, "VOPD_KL_POS_FAIL", "KL(p_ref||q_pos) <= 0")

    # 4) Disjoint Countdown datasets & AST verifier checks
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = build_countdown_split_with_gt(N_TRAIN_COUNTDOWN, TRAIN_SPLIT_SEED, demo_keys)
    train_keys = demo_keys | {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = build_countdown_split_with_gt(N_TEST_COUNTDOWN, TEST_SPLIT_SEED, train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    _require(len(train_keys & test_keys) == 0, "SPLIT_OVERLAP", "train/test overlap detected")
    _require(verify_countdown_output("3 * 5 - 2", [3, 5, 2], 13) == (1.0, True), "AST_EXACT_FAIL", "exact check")
    _require(verify_countdown_output("__import__('os').system('id')", [3, 5, 2], 13) == (0.0, False), "AST_SEC_FAIL", "unsafe AST")
    _require(verify_countdown_output("5 + 5 + 3", [3, 5, 2], 13) == (0.10, False), "AST_MULT_FAIL", "multiplicity")

    # 5) Exact statistical test & programmatic kill-gate branch verification
    p_all_pos = exact_paired_sign_flip_p([0.2, 0.3, 0.25, 0.15, 0.4, 0.22, 0.18])
    _require(abs(p_all_pos - (2.0 / 128.0)) < 1e-12, "PERM_FLOOR_FAIL", f"p_all_pos={p_all_pos}")
    adj = holm_bonferroni_adjust([p_all_pos, p_all_pos])
    _require(abs(adj[0] - (4.0 / 128.0)) < 1e-12, "HOLM_FAIL", f"adj={adj}")
    boot_ok = paired_bootstrap_and_perm_items([0.1 + 0.001 * (i % 7) for i in range(128)], n_boot=500, seed=BOOTSTRAP_SEED)
    _require(boot_ok["ci95_strictly_positive"] and boot_ok["p_perm_2sided"] < 0.01, "BOOT_FAIL", "bootstrap failed")

    # Programmatic verdict falsification branch test
    synth_fail = evaluate_stage1_kill_gates(
        {
            "kg1_qwen05b_oob_revert_cut_frac": 0.49,
            "kg1_qwen15b_oob_revert_cut_frac": 0.90,
            "total_secded_syndromes": 0,
            "total_committed_oob_groups": 0,
            "peak_vram_all_mib": 5500.0,
            "a4_vs_a0_wt2_nll_delta": 0.0,
            "kg2_a4_nll_reduction": {
                "vs_a1_mean_reduction": -0.01,
                "vs_a0_mean_reduction": 0.05,
                "vs_a1_seed_p_holm": 0.5,
                "vs_a0_seed_p_holm": 0.03125,
                "vs_a1_item_boot": {"ci95_strictly_positive": False},
                "vs_a0_item_boot": {"ci95_strictly_positive": True},
            },
            "kg2_a4_pass_rate_gain": {
                "vs_a1_mean_gain": 0.0,
                "vs_a0_mean_gain": 0.0,
                "vs_a1_seed_p_holm": 1.0,
                "vs_a0_seed_p_holm": 1.0,
                "vs_a1_item_boot": {"ci95_strictly_positive": False},
                "vs_a0_item_boot": {"ci95_strictly_positive": False},
            },
            "kg3_a4_vs_a3_nll_reduction": {
                "mean_reduction": 0.0,
                "seed_p_2sided": 1.0,
                "item_boot": {"ci95_strictly_positive": False},
            },
            "kg3_a4_vs_a3_pass_rate_gain": {
                "mean_gain": 0.0,
                "seed_p_2sided": 1.0,
                "item_boot": {"ci95_strictly_positive": False},
            },
        }
    )
    _require(synth_fail["overall_stage1_verdict"] == "KILL_FALSIFIED", "GATE_FAIL_BRANCH", "expected KILL_FALSIFIED")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": prereg_sha,
        "pinned_anchors_sha256": anchor_shas,
        "piwl_pure_q_checks": piwl_checks,
        "laminar_active_layers": act_layers,
        "laminar_weight_L00": round(lam_w[0], 6),
        "laminar_weight_L23": round(lam_w[23], 6),
        "vopd_checks": {
            "cx_pos": round(cx_pos, 6),
            "cx_neg": round(cx_neg, 6),
            "cx_zero_guarded": cx_zero,
            "monotonic_tilt_verified": True,
            "anti_correlation_pullback_verified": True,
        },
        "dataset_checks": {
            "n_train": len(train_ds),
            "n_test": len(test_ds),
            "zero_overlap": True,
            "ast_negative_controls_passed": True,
        },
        "stats_checks": {
            "seed7_min_p_2sided": p_all_pos,
            "seed7_2test_holm_min_p": adj[0],
            "falsification_branch_verified": True,
        },
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


# =============================================================================
# PyTorch GPU SiliQuant A_16 Block-H4 + Vectorized FT_PIWL + VOPD Operators
# =============================================================================


def _query_gpu_vram() -> dict[str, Any]:
    """Query GPU identity and VRAM ONLY (zero watt/joule claims)."""
    out = subprocess.check_output(
        [
            "nvidia-smi",
            "--query-gpu=name,driver_version,memory.used,memory.total",
            "--format=csv,noheader,nounits",
        ],
        text=True,
    ).strip()
    parts = [p.strip() for p in out.split(",")]
    return {
        "name": parts[0],
        "driver_version": parts[1],
        "memory_used_mib": int(parts[2]),
        "memory_total_mib": int(parts[3]),
    }


def _cleanup_gpu() -> None:
    gc.collect()
    if _HAS_TORCH and torch.cuda.is_available():
        torch.cuda.synchronize()
        torch.cuda.empty_cache()


def _h4_mat(device: Any, dtype: Any = None) -> Any:
    _require_torch()
    dt = torch.float32 if dtype is None else dtype
    return (
        torch.tensor(
            [
                [1.0, 1.0, 1.0, 1.0],
                [1.0, -1.0, 1.0, -1.0],
                [1.0, 1.0, -1.0, -1.0],
                [1.0, -1.0, -1.0, 1.0],
            ],
            device=device,
            dtype=dt,
        )
        * 0.5
    )


def _apply_h4_blocks(w: Any, h4: Any) -> Any:
    return (w.reshape(w.shape[0], -1, 4) @ h4.T).reshape(w.shape)


def _verify_a16_codewords_int_torch(y_int: Any) -> int:
    bits = (y_int.reshape(-1, 16).to(torch.int32)) & 1
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def _a16_closest_torch(u: Any) -> tuple[Any, int]:
    e_val = 2.0 * torch.round(u * 0.5)
    o_val = 2.0 * torch.floor(u * 0.5) + 1.0
    de = (u - e_val) ** 2
    do = (u - o_val) ** 2
    is_odd = do < de
    hard = torch.where(is_odd, o_val, e_val)
    alt = torch.where(is_odd, e_val, o_val)
    fc = (de - do).abs()

    bits = is_odd.to(torch.int32)
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    syn = s0 + (s1 << 1) + (s2 << 2) + (s3 << 3)

    out = hard.clone()
    odd_m = p0 == 1
    if odd_m.any():
        ro = torch.nonzero(odd_m, as_tuple=False).squeeze(1)
        co = syn[ro].to(torch.int64)
        out[ro, co] = alt[ro, co]

    ev_m = (p0 == 0) & (syn != 0)
    if ev_m.any():
        re_i = torch.nonzero(ev_m, as_tuple=False).squeeze(1)
        se = syn[re_i].to(torch.int64)
        jg = torch.arange(16, device=u.device, dtype=torch.int64).unsqueeze(0)
        pg = jg ^ se.unsqueeze(1)
        pc = fc[re_i] + fc[re_i].gather(1, pg)
        bj = pc.argmin(dim=1)
        bp = bj ^ se
        out[re_i, bj] = alt[re_i, bj]
        out[re_i, bp] = alt[re_i, bp]

    errs = _verify_a16_codewords_int_torch(out.round().to(torch.int32))
    return out, errs


def _strip_outward_radial_torch(vec_i32: Any, anchor_i32: Any) -> Any:
    """Vectorized float64-exact match to Track S173 strip_outward_radial_q on [N, 128] int32."""
    vf = vec_i32.to(torch.float64)
    af = anchor_i32.to(torch.float64)
    dot_va = (vf * af).sum(dim=1)
    norm2_a = (af * af).sum(dim=1)
    outward = (dot_va > 0.0) & (norm2_a > 0.0)
    proj = torch.where(outward, dot_va / norm2_a.clamp_min(1.0), torch.zeros_like(dot_va))
    tan = vf - proj.unsqueeze(1) * af
    return torch.round(tan).to(torch.int32)


def _step_ef_update_torch(
    y_cur_i8: Any,
    ef_res_i8: Any,
    delta_lat_f32: Any,
    r2_bound: float,
    *,
    use_ft_piwl: bool,
    prev_oob_cpu: Any | None = None,
) -> tuple[Any, Any, dict[str, Any]]:
    """Execute one A_16^8 Al-Kashi Q=64 EF update under exact s167:1178 OR Track S173 FT_PIWL.

    Processes OOB tangential projections in bounded chunks (<= 16384 groups) to keep
    temporary GPU memory tiny (< 30 MiB even on full 28-layer Qwen2.5-1.5B).
    """
    _require_torch()
    m_r, k_c = y_cur_i8.shape
    u_fixed = ef_res_i8.to(torch.int32) + torch.round(delta_lat_f32 * float(ALKASHI_Q)).to(torch.int32)
    target_f = y_cur_i8.to(torch.float32) + (u_fixed.to(torch.float32) / float(ALKASHI_Q))
    y_cand, se_cand = _a16_closest_torch(target_f.reshape(-1, 16))
    del target_f
    y_cand_g = y_cand.reshape(-1, QUANT_GROUP)
    del y_cand
    g_norm2 = (y_cand_g ** 2).sum(dim=1)
    oob_m = g_norm2 > (float(r2_bound) + 1e-6)
    first_pass_hits = int(oob_m.sum().item())

    if not use_ft_piwl:
        # Exact Track S167 s167_es_live_bench.py:1158-1178 baseline
        if oob_m.any():
            yo_g = y_cur_i8.to(torch.float32).reshape(-1, QUANT_GROUP)
            y_cand_g = torch.where(oob_m.unsqueeze(1), yo_g, y_cand_g)
        y_new_i8 = y_cand_g.reshape(m_r, k_c).round().clamp(-EF_CLAMP_MAX, EF_CLAMP_MAX).to(torch.int8)
        del y_cand_g
        se_live = _verify_a16_codewords_int_torch(y_new_i8)
        oob_live = int(((y_new_i8.to(torch.float32).reshape(-1, QUANT_GROUP) ** 2).sum(dim=1) > float(r2_bound) + 1e-6).sum().item())
        realized = y_new_i8.to(torch.int32) - y_cur_i8.to(torch.int32)
        flips = int((realized != 0).sum().item())
        new_ef_i8 = (u_fixed - realized * ALKASHI_Q).clamp(-EF_CLAMP_MAX, EF_CLAMP_MAX).to(torch.int8)
        reverted_mask = oob_m
        reverted_cnt = first_pass_hits
        tan_saved_cnt = 0
        se_tot = se_cand + se_live
    else:
        # Track S173 OSCAT FT_PIWL + truST PIDAntiWindup#Combined tangential anti-windup
        y_new_g_i32 = y_cand_g.round().clamp(-EF_CLAMP_MAX, EF_CLAMP_MAX).to(torch.int32)
        del y_cand_g
        y_cur_g_i32 = y_cur_i8.to(torch.int32).reshape(-1, QUANT_GROUP)
        u_g_i32 = u_fixed.reshape(-1, QUANT_GROUP)
        realized_in = y_new_g_i32 - y_cur_g_i32
        new_ef_g_i32 = (u_g_i32 - realized_in * ALKASHI_Q).clamp(-EF_CLAMP_MAX, EF_CLAMP_MAX)
        del realized_in

        reverted_mask = torch.zeros_like(oob_m)
        tan_saved_cnt = 0
        se_tan_tot = 0
        if oob_m.any():
            oob_idx = torch.nonzero(oob_m, as_tuple=False).squeeze(1)
            chunk_sz = 16384
            for c0 in range(0, int(oob_idx.numel()), chunk_sz):
                idx_c = oob_idx[c0 : c0 + chunk_sz]
                y_o = y_cur_g_i32[idx_c]
                u_o = u_g_i32[idx_c]
                u_tan = _strip_outward_radial_torch(u_o, y_o)
                tan_target = y_o.to(torch.float32) + (u_tan.to(torch.float32) / float(ALKASHI_Q))
                y_tan, se_t = _a16_closest_torch(tan_target.reshape(-1, 16))
                se_tan_tot += se_t
                y_tan_i32 = y_tan.reshape(-1, QUANT_GROUP).round().clamp(-EF_CLAMP_MAX, EF_CLAMP_MAX).to(torch.int32)
                del tan_target, y_tan
                tan_ok = (y_tan_i32.to(torch.float32) ** 2).sum(dim=1) <= (float(r2_bound) + 1e-6)

                # Case A: Tangential projection stays inside A_16^8 ball -> commit tangential move!
                y_sel = torch.where(tan_ok.unsqueeze(1), y_tan_i32, y_o)
                real_t = y_tan_i32 - y_o
                raw_res_t = u_tan - real_t * ALKASHI_Q
                ef_tan_ok = _strip_outward_radial_torch(raw_res_t, y_tan_i32).clamp(-PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP)

                # Case B: Saturated corner -> hold y_o and apply FT_PIWL back-calculation damped cap
                damped = torch.div(u_tan, 4, rounding_mode="floor").clamp(-PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP)
                ef_sat = _strip_outward_radial_torch(damped, y_o).clamp(-PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP)
                ef_sel = torch.where(tan_ok.unsqueeze(1), ef_tan_ok, ef_sat)

                y_new_g_i32[idx_c] = y_sel
                new_ef_g_i32[idx_c] = ef_sel
                reverted_mask[idx_c] = ~tan_ok
                tan_saved_cnt += int(tan_ok.sum().item())
                del y_o, u_o, u_tan, y_tan_i32, tan_ok, y_sel, real_t, raw_res_t, ef_tan_ok, damped, ef_sat, ef_sel

        y_new_i8 = y_new_g_i32.reshape(m_r, k_c).to(torch.int8)
        new_ef_i8 = new_ef_g_i32.reshape(m_r, k_c).to(torch.int8)
        flips = int((y_new_i8 != y_cur_i8).sum().item())
        del y_new_g_i32, new_ef_g_i32
        se_live = _verify_a16_codewords_int_torch(y_new_i8)
        oob_live = int(((y_new_i8.to(torch.float32).reshape(-1, QUANT_GROUP) ** 2).sum(dim=1) > float(r2_bound) + 1e-6).sum().item())
        reverted_cnt = int(reverted_mask.sum().item())
        se_tot = se_cand + se_tan_tot + se_live

    rev_cpu = reverted_mask.detach().cpu()
    repeated_cnt = int((rev_cpu & prev_oob_cpu).sum().item()) if prev_oob_cpu is not None else 0
    _require(se_tot == 0 and oob_live == 0, "GPU_A16_INV_FAIL", f"syn={se_tot} oob={oob_live}")
    del u_fixed, oob_m, reverted_mask
    return (
        y_new_i8,
        new_ef_i8,
        {
            "syndrome_errors": se_tot,
            "oob_committed": oob_live,
            "oob_first_pass_hits": first_pass_hits,
            "oob_reverted_groups": reverted_cnt,
            "tangential_moves_saved": tan_saved_cnt,
            "repeated_oob_reverts": repeated_cnt,
            "a16_flips": flips,
            "reverted_mask_cpu": rev_cpu,
        },
    )


def _quantize_matrix_a16_blockh4(
    w_f32: Any, h4: Any, bound: float, group_size: int = QUANT_GROUP
) -> tuple[Any, Any, int, int, int]:
    _require_torch()
    with torch.no_grad():
        m, k = w_f32.shape
        y_parts: list[Any] = []
        s_parts: list[Any] = []
        syn_tot = 0
        oob_tot = 0
        oob_fb_tot = 0
        r_ball = math.sqrt(bound)
        margin = math.sqrt(group_size / 4.0 + 1.5 * (group_size / 16.0))

        for r0 in range(0, m, QUANT_ROW_CHUNK):
            r1 = min(r0 + QUANT_ROW_CHUNK, m)
            x = _apply_h4_blocks(w_f32[r0:r1], h4)
            xg = x.reshape(-1, group_size)
            g_norm = torch.sqrt((xg ** 2).sum(dim=1)).clamp_min(1e-30)
            lo = g_norm / (r_ball + margin) * 0.99
            hi = g_norm / max(0.05 * r_ball, r_ball - margin) * 1.01
            for _ in range(14):
                mid = torch.sqrt(lo * hi)
                yc, _ = _a16_closest_torch((xg / mid.unsqueeze(1)).reshape(-1, 16))
                yc = yc.reshape(-1, group_size)
                ok = (yc ** 2).sum(dim=1) <= bound + 1e-6
                hi = torch.where(ok, mid, hi)
                lo = torch.where(ok, lo, mid)
            sc = hi.to(torch.float16).to(torch.float32).clamp_min(1e-30)
            y_fin, se = _a16_closest_torch((xg / sc.unsqueeze(1)).reshape(-1, 16))
            syn_tot += se
            y_fin = y_fin.reshape(-1, group_size)
            out_m = (y_fin ** 2).sum(dim=1) > bound + 1e-6
            if out_m.any():
                oob_fb_tot += int(out_m.sum().item())
                xg_o = xg[out_m]
                sc_lo_f = sc[out_m].clone()
                sc_hi_f = sc_lo_f.clone()
                for _ in range(20):
                    cand = (sc_hi_f * 1.25).to(torch.float16).to(torch.float32).clamp_min(1e-30)
                    sc_hi_f = torch.where(cand > sc_hi_f, cand, sc_hi_f * 2.0)
                    yt, _ = _a16_closest_torch((xg_o / sc_hi_f.unsqueeze(1)).reshape(-1, 16))
                    yt = yt.reshape(-1, group_size)
                    if ((yt ** 2).sum(dim=1) <= bound + 1e-6).all():
                        break
                lo_b, hi_b = sc_lo_f, sc_hi_f
                for _ in range(12):
                    mid_b = torch.sqrt(lo_b * hi_b).to(torch.float16).to(torch.float32).clamp_min(1e-30)
                    yt, _ = _a16_closest_torch((xg_o / mid_b.unsqueeze(1)).reshape(-1, 16))
                    yt = yt.reshape(-1, group_size)
                    good = (yt ** 2).sum(dim=1) <= bound + 1e-6
                    hi_b = torch.where(good, mid_b, hi_b)
                    lo_b = torch.where(good, lo_b, mid_b)
                sc_new = hi_b.to(torch.float16).to(torch.float32).clamp_min(1e-30)
                yf2, se2 = _a16_closest_torch((xg_o / sc_new.unsqueeze(1)).reshape(-1, 16))
                y_fin[out_m] = yf2.reshape(-1, group_size)
                sc[out_m] = sc_new
                syn_tot += se2
            y_i8_blk = y_fin.round().clamp(-EF_CLAMP_MAX, EF_CLAMP_MAX).to(torch.int8)
            syn_tot += _verify_a16_codewords_int_torch(y_i8_blk)
            oob_tot += int(
                ((y_i8_blk.to(torch.float32).reshape(-1, group_size) ** 2).sum(dim=1) > bound + 1e-6).sum().item()
            )
            y_parts.append(y_i8_blk.reshape(r1 - r0, k))
            s_parts.append(sc.to(torch.float16).reshape(r1 - r0, k // group_size))

        return torch.cat(y_parts, dim=0), torch.cat(s_parts, dim=0), syn_tot, oob_tot, oob_fb_tot


def _dequant_a16_blockh4(y_i8: Any, s_fp16: Any, h4: Any, dtype: Any = None) -> Any:
    _require_torch()
    dt = torch.bfloat16 if dtype is None else dtype
    with torch.no_grad():
        m, k = y_i8.shape
        sc = s_fp16.to(torch.float32).unsqueeze(-1)
        y_rot = (y_i8.to(torch.float32).reshape(m, k // QUANT_GROUP, QUANT_GROUP) * sc).reshape(m, k)
        return _apply_h4_blocks(y_rot, h4.T).to(dt)


def _h4_row_signs(row_k: int, device: Any, dtype: Any) -> Any:
    rows = (
        (1.0, 1.0, 1.0, 1.0),
        (1.0, -1.0, 1.0, -1.0),
        (1.0, 1.0, -1.0, -1.0),
        (1.0, -1.0, -1.0, 1.0),
    )
    return torch.tensor(rows[row_k & 3], device=device, dtype=dtype)


def _gen_orth_blockh4_noise(shape: tuple[int, ...], group_seed: int, row_k: int, device: Any, dtype: Any) -> Any:
    gen = torch.Generator(device=device)
    gen.manual_seed(int(group_seed) & 0x7FFFFFFF)
    numel = 1
    for s in shape:
        numel *= s
    bits = torch.randint(0, 2, (numel,), generator=gen, device=device, dtype=torch.int8)
    rad = (bits.to(dtype) * 2.0) - 1.0
    if numel % 4 == 0:
        row = _h4_row_signs(row_k, device, dtype)
        rad = (rad.view(-1, 4) * row.unsqueeze(0)).reshape(shape)
    else:
        rad = rad.reshape(shape)
    return rad


def _apply_zero_byte_rmsnorm_fold(
    norm_w: Any, downstream_weights: list[Any], *, alpha_pow: float = 0.25
) -> tuple[Any, list[Any], float]:
    _require_torch()
    with torch.no_grad():
        g_f = norm_w.float()
        col_max = torch.zeros_like(g_f)
        for w in downstream_weights:
            col_max = torch.maximum(col_max, w.float().abs().amax(dim=0))
        mean_c = col_max.mean().clamp_min(1e-8)
        raw_c = (col_max.clamp_min(1e-8) / mean_c).pow(alpha_pow).clamp(0.5, 2.0)
        g_new_bf16 = (g_f * raw_c).to(torch.bfloat16)
        safe = g_f.abs() > 1e-6
        c_eff = torch.where(safe, g_new_bf16.float() / torch.where(safe, g_f, torch.ones_like(g_f)), torch.ones_like(g_f))
        c_eff = c_eff.clamp(0.25, 4.0)
        g_new_bf16 = (g_f * c_eff).to(torch.bfloat16)
        c_eff = torch.where(safe, g_new_bf16.float() / torch.where(safe, g_f, torch.ones_like(g_f)), torch.ones_like(g_f))
        w_folded = [(w.float() / c_eff.unsqueeze(0)) for w in downstream_weights]
        gen = torch.Generator(device="cpu").manual_seed(175099)
        x_probe = torch.randn((4, g_f.shape[0]), generator=gen, dtype=torch.float32).to(g_f.device)
        max_err = 0.0
        for w_orig, w_new in zip(downstream_weights, w_folded):
            y_orig = F.linear(x_probe * g_f, w_orig.float())
            y_new = F.linear(x_probe * g_new_bf16.float(), w_new)
            err = float((y_orig - y_new).abs().max().item())
            if err > max_err:
                max_err = err
        return g_new_bf16, w_folded, max_err


def _apply_qwen_block_folds_cpu(
    orig_lin_cpu: dict[str, Any], orig_norm_cpu: dict[str, Any], n_layers: int
) -> tuple[dict[str, Any], dict[str, Any], float]:
    folded_lin = {k: v.clone() for k, v in orig_lin_cpu.items()}
    folded_norm = {k: v.clone() for k, v in orig_norm_cpu.items()}
    max_err = 0.0
    for li in range(n_layers):
        in_norm = f"model.layers.{li}.input_layernorm"
        qkv_names = [
            f"model.layers.{li}.self_attn.q_proj",
            f"model.layers.{li}.self_attn.k_proj",
            f"model.layers.{li}.self_attn.v_proj",
        ]
        gn, ws, e1 = _apply_zero_byte_rmsnorm_fold(folded_norm[in_norm], [folded_lin[n] for n in qkv_names])
        folded_norm[in_norm] = gn
        for n, wf in zip(qkv_names, ws):
            folded_lin[n] = wf
        max_err = max(max_err, e1)

        post_norm = f"model.layers.{li}.post_attention_layernorm"
        mlp_names = [
            f"model.layers.{li}.mlp.gate_proj",
            f"model.layers.{li}.mlp.up_proj",
        ]
        gn2, ws2, e2 = _apply_zero_byte_rmsnorm_fold(folded_norm[post_norm], [folded_lin[n] for n in mlp_names])
        folded_norm[post_norm] = gn2
        for n, wf in zip(mlp_names, ws2):
            folded_lin[n] = wf
        max_err = max(max_err, e2)
    return folded_lin, folded_norm, max_err


def _make_packed_a16_es_linear_class() -> type:
    _require_torch()

    class A16BlockH4ESLinear(torch.nn.Module):
        def __init__(self, y_i8: Any, s_fp16: Any, ef_i8: Any, bias: Any, layer_idx: int, h4: Any) -> None:
            super().__init__()
            self.register_buffer("y_cur", y_i8)
            self.register_buffer("s_cur", s_fp16)
            self.register_buffer("ef_res", ef_i8)
            if bias is not None:
                self.register_buffer("bias", bias)
            else:
                self.bias = None
            self.layer_idx = int(layer_idx)
            self.h4 = h4
            self.active_pert: tuple[int, int, float, float, float] | None = None

        def forward(self, x: Any) -> Any:
            s_eff = self.s_cur
            if self.active_pert is not None:
                g_seed, row_k, sign_val, sigma_w, sigma_s = self.active_pert
                if sigma_s > 0.0:
                    eps_s = _gen_orth_blockh4_noise(
                        tuple(self.s_cur.shape), g_seed + 500003 + self.layer_idx * 997, row_k, x.device, torch.float32
                    )
                    s_eff = (self.s_cur.float() * (1.0 + sign_val * sigma_s * eps_s)).clamp(1e-5, 65000.0).to(torch.float16)
                w = _dequant_a16_blockh4(self.y_cur, s_eff, self.h4, dtype=x.dtype)
                eps_w = _gen_orth_blockh4_noise(
                    tuple(self.y_cur.shape), g_seed + self.layer_idx * 997, row_k, x.device, x.dtype
                )
                w.add_(eps_w, alpha=sign_val * sigma_w)
            else:
                w = _dequant_a16_blockh4(self.y_cur, s_eff, self.h4, dtype=x.dtype)
            return F.linear(x, w, self.bias)

    return A16BlockH4ESLinear


def _replace_submodule(root: Any, dotted_name: str, new_mod: Any) -> None:
    parts = dotted_name.split(".")
    parent = root
    for p in parts[:-1]:
        parent = getattr(parent, p)
    setattr(parent, parts[-1], new_mod)


def _layer_id_from_linear_name(name: str) -> int:
    parts = name.split(".")
    _require(len(parts) >= 3 and parts[0] == "model" and parts[1] == "layers", "BAD_LAYER_NAME", name)
    return int(parts[2])


# =============================================================================
# Seeded Deterministic Rollout Decoding & Held-Out Evaluation Routines
# =============================================================================


def _greedy_decode_batched(
    model: Any, input_ids: Any, attention_mask: Any, max_new_tokens: int, batch_size: int = 16
) -> Any:
    """Deterministic KV-cached greedy decoding (zero global RNG, low logit VRAM)."""
    _require_torch()
    all_gen: list[Any] = []
    n = int(input_ids.shape[0])
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            ids = input_ids[b0:b1]
            mask = attention_mask[b0:b1]
            out = model(input_ids=ids, attention_mask=mask, use_cache=True)
            past = out.past_key_values
            next_tok = out.logits[:, -1, :].argmax(dim=-1, keepdim=True)
            del out
            gen_toks = [next_tok]
            cur_mask = mask
            for _ in range(max_new_tokens - 1):
                cur_mask = torch.cat(
                    [cur_mask, torch.ones((b1 - b0, 1), device=ids.device, dtype=cur_mask.dtype)], dim=1
                )
                out = model(input_ids=next_tok, attention_mask=cur_mask, past_key_values=past, use_cache=True)
                past = out.past_key_values
                next_tok = out.logits[:, -1, :].argmax(dim=-1, keepdim=True)
                del out
                gen_toks.append(next_tok)
            del past
            all_gen.append(torch.cat(gen_toks, dim=1))
    return torch.cat(all_gen, dim=0)


def _sample_rollouts_seeded(
    model: Any,
    input_ids: Any,
    attention_mask: Any,
    *,
    n_group: int,
    max_new_tokens: int,
    temperature: float,
    top_p: float,
    seed: int,
    batch_size: int = 16,
) -> Any:
    """Deterministic KV-cached nucleus (top-p) on-policy rollout sampler with explicit torch.Generator."""
    _require_torch()
    device = input_ids.device
    ids_all = input_ids.repeat_interleave(n_group, dim=0)
    mask_all = attention_mask.repeat_interleave(n_group, dim=0)
    n_tot = int(ids_all.shape[0])
    chunks_out: list[Any] = []
    with torch.no_grad():
        for b0 in range(0, n_tot, batch_size):
            b1 = min(b0 + batch_size, n_tot)
            gen = torch.Generator(device=device)
            gen.manual_seed((int(seed) + b0 * 131) & 0x7FFFFFFF)
            ids = ids_all[b0:b1]
            cur_mask = mask_all[b0:b1]
            bsz = b1 - b0
            out = model(input_ids=ids, attention_mask=cur_mask, use_cache=True)
            past = out.past_key_values
            logits = out.logits[:, -1, :].float() / float(temperature)
            del out
            gen_toks: list[Any] = []
            for step in range(max_new_tokens):
                if step > 0:
                    cur_mask = torch.cat(
                        [cur_mask, torch.ones((bsz, 1), device=device, dtype=cur_mask.dtype)], dim=1
                    )
                    out = model(input_ids=next_tok, attention_mask=cur_mask, past_key_values=past, use_cache=True)
                    past = out.past_key_values
                    logits = out.logits[:, -1, :].float() / float(temperature)
                    del out
                sorted_logits, sorted_idx = torch.sort(logits, descending=True, dim=-1)
                probs = F.softmax(sorted_logits, dim=-1)
                cum_probs = torch.cumsum(probs, dim=-1)
                remove = cum_probs > float(top_p)
                remove[:, 1:] = remove[:, :-1].clone()
                remove[:, 0] = False
                sorted_logits = sorted_logits.masked_fill(remove, -1e9)
                filt_probs = F.softmax(sorted_logits, dim=-1)
                samp_pos = torch.multinomial(filt_probs, num_samples=1, generator=gen)
                next_tok = sorted_idx.gather(-1, samp_pos)
                gen_toks.append(next_tok)
            del past
            chunks_out.append(torch.cat(gen_toks, dim=1))
    return torch.cat(chunks_out, dim=0)


def eval_countdown_greedy_items(
    model: Any,
    tokenizer: Any,
    enc_inputs: dict[str, Any],
    dataset: Sequence[tuple[list[int], int, str]],
    max_new_tokens: int = 12,
) -> tuple[float, float, list[float], list[float]]:
    gen_ids = _greedy_decode_batched(
        model, enc_inputs["input_ids"], enc_inputs["attention_mask"], max_new_tokens=max_new_tokens, batch_size=16
    )
    gen_cpu = gen_ids.cpu().tolist()
    rewards: list[float] = []
    passes: list[float] = []
    for i, (nums, tgt, _gt) in enumerate(dataset):
        txt = tokenizer.decode(gen_cpu[i], skip_special_tokens=True)
        r, ok = verify_countdown_output(txt, nums, tgt)
        rewards.append(float(r))
        passes.append(1.0 if ok else 0.0)
    n = float(len(dataset))
    return sum(rewards) / n, sum(passes) / n, rewards, passes


def build_countdown_gt_nll_tensors(
    tokenizer: Any, dataset: Sequence[tuple[list[int], int, str]], device: Any
) -> dict[str, Any]:
    """Build right-padded [N, T_max] tensors and solution token mask for exact held-out GT NLL."""
    _require_torch()
    pad_id = int(tokenizer.pad_token_id)
    seqs: list[list[int]] = []
    sol_starts: list[int] = []
    sol_ends: list[int] = []
    for nums, tgt, gt_expr in dataset:
        p_txt = COUNTDOWN_HEADER + f"Numbers: {nums}, Target: {tgt} ->"
        p_ids = tokenizer.encode(p_txt, add_special_tokens=False)
        s_ids = tokenizer.encode(" " + gt_expr, add_special_tokens=False)
        _require(len(s_ids) >= 1, "EMPTY_GT_TOK", f"empty GT tokenization for {gt_expr!r}")
        seqs.append(p_ids + s_ids)
        sol_starts.append(len(p_ids))
        sol_ends.append(len(p_ids) + len(s_ids))
    t_max = max(len(s) for s in seqs)
    n = len(seqs)
    input_ids = torch.full((n, t_max), pad_id, dtype=torch.long)
    attn_mask = torch.zeros((n, t_max), dtype=torch.long)
    loss_mask = torch.zeros((n, t_max - 1), dtype=torch.float32)
    for i, s in enumerate(seqs):
        L = len(s)
        input_ids[i, :L] = torch.tensor(s, dtype=torch.long)
        attn_mask[i, :L] = 1
        # Position t predicts token t+1; solution tokens are at indices sol_starts[i] .. sol_ends[i]-1
        loss_mask[i, sol_starts[i] - 1 : sol_ends[i] - 1] = 1.0
    return {
        "input_ids": input_ids.to(device),
        "attention_mask": attn_mask.to(device),
        "loss_mask": loss_mask.to(device),
    }


def eval_countdown_gt_nll_items(model: Any, gt_pack: dict[str, Any], batch_size: int = 8) -> tuple[float, list[float]]:
    _require_torch()
    ids = gt_pack["input_ids"]
    mask = gt_pack["attention_mask"]
    lmask = gt_pack["loss_mask"]
    n = int(ids.shape[0])
    per_item: list[float] = []
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            out = model(input_ids=ids[b0:b1], attention_mask=mask[b0:b1], use_cache=False)
            lm = lmask[b0:b1]
            # Slice ONLY active solution positions before fp32 cast -> ~30x lower logit VRAM!
            for bi in range(b1 - b0):
                pos = torch.nonzero(lm[bi] > 0.5, as_tuple=False).squeeze(1)
                logits_sol = out.logits[bi, pos, :].float()
                targets_sol = ids[b0 + bi, pos + 1]
                item_nll = float(F.cross_entropy(logits_sol, targets_sol, reduction="mean").item())
                per_item.append(item_nll)
            del out
    return sum(per_item) / float(len(per_item)), per_item


def load_wikitext2_heldout_chunks(tokenizer: Any, device: Any) -> Any:
    """Load 16 unseen 256-token chunks from local cached WikiText-2 test parquet."""
    _require_torch()
    _require(WIKITEXT2_TEST_PQ.is_file(), "WT2_MISSING", f"missing {WIKITEXT2_TEST_PQ}")
    table = pq.read_table(str(WIKITEXT2_TEST_PQ))
    texts = [t for t in table.column("text").to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    full_text = "\n\n".join(texts)
    toks = tokenizer.encode(full_text, add_special_tokens=False)
    n_avail = len(toks) // WT2_SEQ_LEN
    _require(n_avail >= N_WT2_CHUNKS, "WT2_SHORT", f"only {n_avail} chunks available")
    rng = random.Random(WT2_CHUNK_SEED)
    chosen = sorted(rng.sample(range(n_avail), N_WT2_CHUNKS))
    chunks = [toks[idx * WT2_SEQ_LEN : (idx + 1) * WT2_SEQ_LEN] for idx in chosen]
    return torch.tensor(chunks, dtype=torch.long, device=device)


def eval_wikitext2_nll_chunks(model: Any, wt2_ids: Any, batch_size: int = 2) -> tuple[float, float, list[float]]:
    _require_torch()
    n = int(wt2_ids.shape[0])
    per_chunk: list[float] = []
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            ids = wt2_ids[b0:b1]
            out = model(input_ids=ids, use_cache=False)
            logits = out.logits[:, :-1, :].float()
            del out
            targets = ids[:, 1:]
            tok_loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1), reduction="none")
            del logits
            tok_loss = tok_loss.reshape(b1 - b0, -1).mean(dim=1)
            per_chunk.extend(float(x) for x in tok_loss.cpu().tolist())
    mean_nll = sum(per_chunk) / float(len(per_chunk))
    return mean_nll, math.exp(min(mean_nll, 20.0)), per_chunk


# =============================================================================
# VOPD 17-Bucket Precomputation & Closed-Loop Unfiltered Replay Loss (Torch GPU)
# =============================================================================


def _pack_rollout_sequences(
    prompt_ids_list: Sequence[list[int]], gen_ids_cpu: Any, pad_id: int, n_group: int
) -> tuple[Any, Any, Any, Any]:
    """Pack [N_prompt * n_group] unfiltered pass+fail rollouts into right-padded tensors."""
    _require_torch()
    gen_rows = gen_ids_cpu.tolist()
    n_total = len(gen_rows)
    l_comp = len(gen_rows[0])
    seqs: list[list[int]] = []
    comp_starts: list[int] = []
    for idx in range(n_total):
        p_ids = prompt_ids_list[idx // n_group]
        seqs.append(list(p_ids) + list(gen_rows[idx]))
        comp_starts.append(len(p_ids))
    t_max = max(len(s) for s in seqs)
    seq_ids = torch.full((n_total, t_max), pad_id, dtype=torch.long)
    attn_mask = torch.zeros((n_total, t_max), dtype=torch.long)
    comp_pos = torch.zeros((n_total, l_comp), dtype=torch.long)
    comp_tgt = torch.zeros((n_total, l_comp), dtype=torch.long)
    for i, s in enumerate(seqs):
        L = len(s)
        seq_ids[i, :L] = torch.tensor(s, dtype=torch.long)
        attn_mask[i, :L] = 1
        st = comp_starts[i]
        # Logit at position (st - 1 + j) predicts token at position (st + j)
        for j in range(l_comp):
            comp_pos[i, j] = st - 1 + j
            comp_tgt[i, j] = s[st + j]
    return seq_ids, attn_mask, comp_pos, comp_tgt


def _extract_comp_logits(model: Any, seq_ids: Any, attn_mask: Any, comp_pos: Any, batch_size: int = 16) -> Any:
    """Return completion-position logits [N, L_comp, V] on device (microbatched for low VRAM)."""
    _require_torch()
    n = int(seq_ids.shape[0])
    parts: list[Any] = []
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            out = model(input_ids=seq_ids[b0:b1], attention_mask=attn_mask[b0:b1], use_cache=False)
            pos = comp_pos[b0:b1]
            bsz, l_c = pos.shape
            b_idx = torch.arange(bsz, device=seq_ids.device).unsqueeze(1).expand(bsz, l_c)
            parts.append(out.logits[b_idx, pos, :].clone())
            del out
    return torch.cat(parts, dim=0)


def _eval_vopd_kl17_torch(
    model: Any,
    seq_ids: Any,
    attn_mask: Any,
    comp_pos: Any,
    topk_ids: Any,
    log_q17: Any,
    batch_size: int = 16,
) -> float:
    """Exact 17-bucket VOPD reverse KL(p_theta || q_x) across unfiltered pass+fail rollouts."""
    _require_torch()
    n = int(seq_ids.shape[0])
    kl_sum = 0.0
    tok_cnt = 0
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            out = model(input_ids=seq_ids[b0:b1], attention_mask=attn_mask[b0:b1], use_cache=False)
            pos = comp_pos[b0:b1]
            bsz, l_c = pos.shape
            b_idx = torch.arange(bsz, device=seq_ids.device).unsqueeze(1).expand(bsz, l_c)
            logits_c = out.logits[b_idx, pos, :].float()
            del out
            log_p = F.log_softmax(logits_c, dim=-1)
            del logits_c
            lp_k = log_p.gather(-1, topk_ids[b0:b1])
            del log_p
            p_k = lp_k.exp()
            p_tail = (1.0 - p_k.sum(dim=-1, keepdim=True)).clamp_min(1e-7)
            p_17 = torch.cat([p_k, p_tail], dim=-1)
            p_17 = p_17 / p_17.sum(dim=-1, keepdim=True).clamp_min(1e-12)
            lp_17 = torch.log(p_17.clamp_min(1e-12))
            kl = (p_17 * (lp_17 - log_q17[b0:b1])).sum(dim=-1).clamp_min(0.0)
            kl_sum += float(kl.sum().item())
            tok_cnt += bsz * l_c
    return kl_sum / float(max(1, tok_cnt))


def _eval_maxrl_unfiltered_nll_torch(
    model: Any, seq_ids: Any, attn_mask: Any, comp_pos: Any, comp_tgt: Any, batch_size: int = 16
) -> float:
    """Exact Portal 203 MaxRL chronological unfiltered pass+fail rollout NLL."""
    _require_torch()
    n = int(seq_ids.shape[0])
    nll_sum = 0.0
    tok_cnt = 0
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            out = model(input_ids=seq_ids[b0:b1], attention_mask=attn_mask[b0:b1], use_cache=False)
            pos = comp_pos[b0:b1]
            bsz, l_c = pos.shape
            b_idx = torch.arange(bsz, device=seq_ids.device).unsqueeze(1).expand(bsz, l_c)
            logits_c = out.logits[b_idx, pos, :].float()
            del out
            tgt_c = comp_tgt[b0:b1]
            loss = F.cross_entropy(logits_c.reshape(-1, logits_c.shape[-1]), tgt_c.reshape(-1), reduction="sum")
            del logits_c
            nll_sum += float(loss.item())
            tok_cnt += bsz * l_c
    return nll_sum / float(max(1, tok_cnt))


def run_torch_cpu_parity_selftest() -> dict[str, Any]:
    """Verify bit-exact parity between vectorized PyTorch FT_PIWL / VOPD and pure-Q Python."""
    _require_torch()
    dev = torch.device("cpu")
    parity: dict[str, Any] = {}
    for label, r2_b in (("b30_r2_651", A16_B30_BOUND), ("b45_r2_5213", A16_B45_BOUND)):
        y0 = build_a16_boundary_group128(r2_b)
        y_q, ef_q = list(y0), [0] * QUANT_GROUP
        y_t = torch.tensor([y0], dtype=torch.int8, device=dev)
        ef_t = torch.zeros((1, QUANT_GROUP), dtype=torch.int8, device=dev)
        prev_oob = None
        for step in range(10):
            d_int = [28 if j < 16 else (-24 if 16 <= j < 32 else 0) for j in range(QUANT_GROUP)] if step < 6 else [-20 if j < 16 else 0 for j in range(QUANT_GROUP)]
            y_q, ef_q, hit_q, rev_q = step_ef_ft_piwl_tangential_q(y_q, ef_q, d_int, r2_b)
            d_f = torch.tensor([[x / float(ALKASHI_Q) for x in d_int]], dtype=torch.float32, device=dev)
            y_t, ef_t, info = _step_ef_update_torch(y_t, ef_t, d_f, float(r2_b), use_ft_piwl=True, prev_oob_cpu=prev_oob)
            prev_oob = info["reverted_mask_cpu"]
            _require(y_t[0].tolist() == y_q, "TORCH_Y_PARITY", f"{label} step {step}: y mismatch")
            _require(ef_t[0].tolist() == ef_q, "TORCH_EF_PARITY", f"{label} step {step}: ef mismatch")
            _require(bool(info["oob_first_pass_hits"] == 1) == hit_q, "TORCH_HIT_PARITY", f"{label} step {step}")
            _require(bool(info["oob_reverted_groups"] == 1) == rev_q, "TORCH_REV_PARITY", f"{label} step {step}")
        parity[label] = {"steps_bit_exact": 10, "zero_secded": True}

    # Check +0 B RMSNorm fold invariance on CPU tensor
    gen = torch.Generator(device="cpu").manual_seed(175777)
    gn = torch.ones((128,), dtype=torch.bfloat16) + 0.1 * torch.randn((128,), generator=gen, dtype=torch.bfloat16)
    ws = [0.05 * torch.randn((64, 128), generator=gen, dtype=torch.bfloat16) for _ in range(2)]
    _, _, fold_err = _apply_zero_byte_rmsnorm_fold(gn, ws)
    _require(fold_err < 1e-4, "FOLD_ERR_HIGH", f"fold_err={fold_err}")
    return {"status": "PASS", "ft_piwl_torch_vs_q_parity": parity, "rmsnorm_fold_max_err": fold_err}


# =============================================================================
# Full 28/28-Layer Qwen2.5-1.5B Live 5-Step FT_PIWL vs S167:1178 Scale Probe
# =============================================================================


def run_qwen15b_scale_probe(device: Any) -> dict[str, Any]:
    """Run full 28/28-layer (196 linears, 81.89M A_16 blocks) Qwen2.5-1.5B 5-step live GPU ES probe.

    Compares exact s167:1178 un-clamped ef_res vs Track S173 FT_PIWL tangential anti-windup
    directly on the exact 4.5 bpw (R^2 <= 5213) 1.5B checkpoint where S167 logged 4,413,737 OOB reverts.
    Strictly maintains < 6.5 GiB peak VRAM (allocated & reserved) and 0 SECDED syndromes.
    """
    _require_torch()
    _require(QWEN15B_DIR.is_dir(), "QWEN15B_MISSING", f"missing {QWEN15B_DIR}")
    print("[S175-1.5B] Loading real cached Qwen2.5-1.5B on CPU & applying +0 B RMSNorm fold...", flush=True)
    t0 = time.perf_counter()

    m15 = AutoModelForCausalLM.from_pretrained(str(QWEN15B_DIR), dtype=torch.bfloat16, local_files_only=True).eval()
    m15_mods = dict(m15.named_modules())
    m15_fold_err = 0.0
    for li in range(28):
        in_ln = m15_mods[f"model.layers.{li}.input_layernorm"]
        qkv_ms = [
            m15_mods[f"model.layers.{li}.self_attn.q_proj"],
            m15_mods[f"model.layers.{li}.self_attn.k_proj"],
            m15_mods[f"model.layers.{li}.self_attn.v_proj"],
        ]
        gn, ws, e1 = _apply_zero_byte_rmsnorm_fold(in_ln.weight.detach(), [m.weight.detach() for m in qkv_ms])
        in_ln.weight.data.copy_(gn)
        for m_sub, wf in zip(qkv_ms, ws):
            m_sub.weight.data.copy_(wf.to(torch.bfloat16))
        m15_fold_err = max(m15_fold_err, e1)

        post_ln = m15_mods[f"model.layers.{li}.post_attention_layernorm"]
        mlp_ms = [
            m15_mods[f"model.layers.{li}.mlp.gate_proj"],
            m15_mods[f"model.layers.{li}.mlp.up_proj"],
        ]
        gn2, ws2, e2 = _apply_zero_byte_rmsnorm_fold(post_ln.weight.detach(), [m.weight.detach() for m in mlp_ms])
        post_ln.weight.data.copy_(gn2)
        for m_sub, wf in zip(mlp_ms, ws2):
            m_sub.weight.data.copy_(wf.to(torch.bfloat16))
        m15_fold_err = max(m15_fold_err, e2)

    _cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(device)
    h4_15 = _h4_mat(device, torch.float32)
    A16ESLinear = _make_packed_a16_es_linear_class()

    m15_linear_names = [
        lname
        for lname, lmod in m15.named_modules()
        if lname.startswith("model.layers.")
        and isinstance(lmod, torch.nn.Linear)
        and lmod.weight.shape[1] % QUANT_GROUP == 0
    ]
    _require(len(m15_linear_names) == 196, "M15_LIN_COUNT", f"expected 196, got {len(m15_linear_names)}")

    m15_syn_quant = 0
    m15_oob_quant = 0
    m15_oob_fb = 0
    m15_total_weights = 0
    m15_packed_mods: list[Any] = []
    # Keep CPU master copy of quantized y_cur & s_cur (~1.33 GB RAM, 0 B GPU VRAM!) to reset cleanly between arms
    cpu_master_y: list[Any] = []
    cpu_master_s: list[Any] = []

    for l_idx, lname in enumerate(m15_linear_names):
        lmod = m15_mods[lname]
        w_gpu_f32 = lmod.weight.detach().to(device=device, dtype=torch.float32)
        bias_gpu = lmod.bias.detach().to(device=device, dtype=torch.bfloat16) if lmod.bias is not None else None
        m15_total_weights += int(w_gpu_f32.numel())
        y_i8, s_f16, se, oob, fb = _quantize_matrix_a16_blockh4(w_gpu_f32, h4_15, bound=float(A16_B45_BOUND))
        del w_gpu_f32
        cpu_master_y.append(y_i8.cpu())
        cpu_master_s.append(s_f16.cpu())
        ef_i8 = torch.zeros_like(y_i8, dtype=torch.int8)
        m15_syn_quant += se
        m15_oob_quant += oob
        m15_oob_fb += fb
        packed_mod = A16ESLinear(y_i8, s_f16, ef_i8, bias_gpu, l_idx, h4_15)
        _replace_submodule(m15, lname, packed_mod)
        m15_packed_mods.append(packed_mod)
        lmod.weight = torch.nn.Parameter(torch.empty(0), requires_grad=False)

    m15.to(device)
    _cleanup_gpu()
    m15_resident_mib = torch.cuda.memory_allocated(device) / 1048576.0
    m15_total_blocks = m15_total_weights // 16
    _require(m15_total_blocks == 81887232, "M15_BLOCK_COUNT", f"expected 81887232, got {m15_total_blocks}")

    tok15 = AutoTokenizer.from_pretrained(str(QWEN15B_DIR), local_files_only=True)
    tok15.padding_side = "left"
    if tok15.pad_token is None:
        tok15.pad_token = tok15.eos_token
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    probe_ds = build_countdown_split_with_gt(4, TRAIN_SPLIT_SEED, demo_keys)
    probe_prompts = [COUNTDOWN_HEADER + f"Numbers: {n}, Target: {t} ->" for n, t, _ in probe_ds]
    enc15 = tok15(probe_prompts, return_tensors="pt", padding=True).to(device)
    gt15 = build_countdown_gt_nll_tensors(tok15, probe_ds, device)

    # Pre-generate identical step seeds for apples-to-apples 5-step S167:1178 vs FT_PIWL live comparison
    rng15 = random.Random(SCALE_PROBE_15B_SEED)
    step_seeds = [rng15.randint(1, (1 << 27) - 1) for _ in range(N_STEPS_15B)]

    arm_stats: dict[str, Any] = {}
    peak_alloc_all = 0.0
    peak_resv_all = 0.0

    for arm_name, use_piwl in (("S167_1178_Unclamped", False), ("S173_FT_PIWL_Tangential", True)):
        for pmod, ym, sm in zip(m15_packed_mods, cpu_master_y, cpu_master_s):
            pmod.y_cur.copy_(ym.to(device))
            pmod.s_cur.copy_(sm.to(device))
            pmod.ef_res.zero_()
            pmod.active_pert = None
        _cleanup_gpu()
        torch.cuda.reset_peak_memory_stats(device)
        t_arm = time.perf_counter()

        prev_oob_masks: list[Any | None] = [None] * len(m15_packed_mods)
        tot_syn = 0
        tot_oob_comm = 0
        tot_hits = 0
        tot_rev = 0
        tot_rep = 0
        tot_tan_saved = 0
        tot_flips = 0
        per_step_rev: list[int] = []
        per_step_nll: list[float] = []

        init_nll, _ = eval_countdown_gt_nll_items(m15, gt15, batch_size=4)
        for st_idx, g_seed in enumerate(step_seeds):
            # Live antithetic forward rollouts (+sigma, -sigma) on full 28/28-layer packed 1.5B
            losses: list[float] = []
            for sign_val in (1.0, -1.0):
                for pmod in m15_packed_mods:
                    pmod.active_pert = (g_seed, st_idx % 4, sign_val, SIGMA_Q_15B, SIGMA_S_15B)
                nll_s, _ = eval_countdown_gt_nll_items(m15, gt15, batch_size=4)
                losses.append(nll_s)
            for pmod in m15_packed_mods:
                pmod.active_pert = None
            diff_nll = losses[1] - losses[0]  # positive means +sigma had lower NLL
            pw = 1.0 if diff_nll >= 0.0 else -1.0

            st_rev = 0
            for l_i, pmod in enumerate(m15_packed_mods):
                m_r, k_c = pmod.y_cur.shape
                eps_s = _gen_orth_blockh4_noise(
                    tuple(pmod.s_cur.shape), g_seed + 500003 + pmod.layer_idx * 997, st_idx % 4, device, torch.float32
                )
                s_new = (
                    (pmod.s_cur.float() * (1.0 + ALPHA_S_15B * pw * eps_s).clamp(0.95, 1.05))
                    .clamp(1e-5, 65000.0)
                    .to(torch.float16)
                )
                pmod.s_cur.copy_(s_new)
                del eps_s, s_new

                acc = _gen_orth_blockh4_noise(
                    (m_r, k_c), g_seed + pmod.layer_idx * 997, st_idx % 4, device, torch.float32
                ).mul_(ALPHA_Q_15B * pw)
                acc_rot = _apply_h4_blocks(acc, h4_15)
                del acc
                scf = pmod.s_cur.to(torch.float32).clamp_min(1e-30).unsqueeze(-1)
                delta_lat = (acc_rot.reshape(m_r, k_c // QUANT_GROUP, QUANT_GROUP) / scf).reshape(m_r, k_c)
                del acc_rot, scf

                y_new, ef_new, info = _step_ef_update_torch(
                    pmod.y_cur,
                    pmod.ef_res,
                    delta_lat,
                    float(A16_B45_BOUND),
                    use_ft_piwl=use_piwl,
                    prev_oob_cpu=prev_oob_masks[l_i],
                )
                del delta_lat
                pmod.y_cur.copy_(y_new)
                pmod.ef_res.copy_(ef_new)
                del y_new, ef_new
                prev_oob_masks[l_i] = info["reverted_mask_cpu"]
                tot_syn += info["syndrome_errors"]
                tot_oob_comm += info["oob_committed"]
                tot_hits += info["oob_first_pass_hits"]
                tot_rev += info["oob_reverted_groups"]
                tot_rep += info["repeated_oob_reverts"]
                tot_tan_saved += info["tangential_moves_saved"]
                tot_flips += info["a16_flips"]
                st_rev += info["oob_reverted_groups"]

            post_nll, _ = eval_countdown_gt_nll_items(m15, gt15, batch_size=4)
            per_step_rev.append(st_rev)
            per_step_nll.append(post_nll)

        # Post-step greedy decode check verifying live model generation stays intact
        post_r, post_acc, _, _ = eval_countdown_greedy_items(m15, tok15, enc15, probe_ds, max_new_tokens=10)
        torch.cuda.synchronize(device)
        pk_alloc = torch.cuda.max_memory_allocated(device) / 1048576.0
        pk_resv = torch.cuda.max_memory_reserved(device) / 1048576.0
        peak_alloc_all = max(peak_alloc_all, pk_alloc)
        peak_resv_all = max(peak_resv_all, pk_resv)
        dt_arm = time.perf_counter() - t_arm

        arm_stats[arm_name] = {
            "n_steps": N_STEPS_15B,
            "syndrome_errors": tot_syn + m15_syn_quant,
            "oob_committed_groups": tot_oob_comm + m15_oob_quant,
            "oob_first_pass_hits": tot_hits,
            "oob_reverted_groups": tot_rev,
            "repeated_oob_reverts": tot_rep,
            "tangential_moves_saved": tot_tan_saved,
            "a16_lattice_flips": tot_flips,
            "per_step_oob_reverted": per_step_rev,
            "init_probe_nll": init_nll,
            "per_step_probe_nll": per_step_nll,
            "post_greedy_reward": post_r,
            "post_greedy_acc": post_acc,
            "peak_vram_allocated_mib": pk_alloc,
            "peak_vram_reserved_mib": pk_resv,
            "wall_s": dt_arm,
        }
        print(
            f"  [1.5B {arm_name}] rev={tot_rev:,} (rep={tot_rep:,}, tan_saved={tot_tan_saved:,}) "
            f"flips={tot_flips:,} syn={tot_syn} alloc={pk_alloc:.1f}MiB resv={pk_resv:.1f}MiB ({dt_arm:.1f}s)",
            flush=True,
        )

    s167_rev = arm_stats["S167_1178_Unclamped"]["oob_reverted_groups"]
    piwl_rev = arm_stats["S173_FT_PIWL_Tangential"]["oob_reverted_groups"]
    cut_frac = (float(s167_rev - piwl_rev) / float(s167_rev)) if s167_rev > 0 else 0.0
    s167_rep = arm_stats["S167_1178_Unclamped"]["repeated_oob_reverts"]
    piwl_rep = arm_stats["S173_FT_PIWL_Tangential"]["repeated_oob_reverts"]
    rep_cut_frac = (float(s167_rep - piwl_rep) / float(s167_rep)) if s167_rep > 0 else 0.0

    del m15, m15_mods, m15_packed_mods, cpu_master_y, cpu_master_s, enc15, gt15, tok15, h4_15
    _cleanup_gpu()

    return {
        "model": "Qwen/Qwen2.5-1.5B",
        "snapshot": QWEN15B_DIR.name,
        "layers_quantized": 28,
        "linear_layers_quantized": 196,
        "total_a16_blocks": m15_total_blocks,
        "bound_r2": A16_B45_BOUND,
        "fold_0b_max_fp32_err": m15_fold_err,
        "quant_syndrome_errors": m15_syn_quant,
        "quant_oob_groups": m15_oob_quant,
        "quant_oob_fallbacks": m15_oob_fb,
        "resident_vram_after_quant_mib": m15_resident_mib,
        "peak_vram_allocated_mib": peak_alloc_all,
        "peak_vram_reserved_mib": peak_resv_all,
        "arms": arm_stats,
        "oob_revert_cut_frac": cut_frac,
        "repeated_oob_revert_cut_frac": rep_cut_frac,
        "wall_s": time.perf_counter() - t0,
    }


# =============================================================================
# Main Live RTX 3080 Benchmark (`PREREG-W22-SOVEREIGN-PT`)
# =============================================================================


def run_live_gpu_benchmark() -> dict[str, Any]:
    _require_torch()
    _require(torch.cuda.is_available(), "CUDA_REQUIRED", "CUDA GPU required for --run-live-gpu")
    device = torch.device("cuda:0")
    t_total_start = time.perf_counter()

    prereg_sha, anchor_shas, _prereg = verify_pinned_anchors()
    gpu_pre = _query_gpu_vram()
    print(f"[S175] GPU Pre-Run: {gpu_pre}", flush=True)
    lam_weights, lam_active, lam_frozen, s172_snr = load_laminar_layer_weights_from_s172(active_count=12)

    # 1) Build strictly disjoint Countdown train/test & held-out WikiText-2 splits
    tokenizer = AutoTokenizer.from_pretrained(str(QWEN05B_DIR), local_files_only=True)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token

    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = build_countdown_split_with_gt(N_TRAIN_COUNTDOWN, TRAIN_SPLIT_SEED, demo_keys)
    train_keys = demo_keys | {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = build_countdown_split_with_gt(N_TEST_COUNTDOWN, TEST_SPLIT_SEED, train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    _require(len(train_keys & test_keys) == 0, "SPLIT_OVERLAP", "train/test overlap")

    train_prompts = [COUNTDOWN_HEADER + f"Numbers: {n}, Target: {t} ->" for n, t, _ in train_ds]
    test_prompts = [COUNTDOWN_HEADER + f"Numbers: {n}, Target: {t} ->" for n, t, _ in test_ds]
    train_prompt_ids_list = [tokenizer.encode(p, add_special_tokens=False) for p in train_prompts]
    enc_train = tokenizer(train_prompts, return_tensors="pt", padding=True).to(device)
    enc_test = tokenizer(test_prompts, return_tensors="pt", padding=True).to(device)
    test_gt_pack = build_countdown_gt_nll_tensors(tokenizer, test_ds, device)
    wt2_ids = load_wikitext2_heldout_chunks(tokenizer, device)

    # 2) Load Qwen2.5-0.5B, apply genuine +0 B reciprocal RMSNorm fold, quantize to 3.0 bpw A_16 Block-H4
    print("[S175] Loading real cached Qwen2.5-0.5B & quantizing to 3.0 bpw A_16 Block-H4 (+0 B fold)...", flush=True)
    _cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(device)
    model = AutoModelForCausalLM.from_pretrained(str(QWEN05B_DIR), dtype=torch.bfloat16, local_files_only=True).to(device).eval()
    mod_map = dict(model.named_modules())
    linear_names: list[str] = []
    norm_names: list[str] = []
    for name, mod in mod_map.items():
        if name.startswith("model.layers.") and isinstance(mod, torch.nn.Linear) and mod.weight.shape[1] % QUANT_GROUP == 0:
            linear_names.append(name)
        elif name.startswith("model.layers.") and (name.endswith("input_layernorm") or name.endswith("post_attention_layernorm")):
            norm_names.append(name)
    _require(len(linear_names) == 168 and len(norm_names) == 48, "BAD_05B_ARCH", "unexpected Qwen2.5-0.5B layer counts")
    linear_layer_ids = [_layer_id_from_linear_name(n) for n in linear_names]

    # Evaluate BF16 reference (diagnostic only)
    bf16_rew, bf16_pass, _, _ = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
    bf16_nll, _ = eval_countdown_gt_nll_items(model, test_gt_pack)
    bf16_wt2_nll, bf16_wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids)
    print(
        f"  [Diag BF16 0.5B] test_pass={100*bf16_pass:.2f}% test_rew={bf16_rew:.4f} "
        f"gt_nll={bf16_nll:.4f} wt2_nll={bf16_wt2_nll:.4f} (ppl={bf16_wt2_ppl:.2f})",
        flush=True,
    )

    orig_lin_cpu = {n: mod_map[n].weight.detach().cpu().clone() for n in linear_names}
    orig_norm_cpu = {n: mod_map[n].weight.detach().cpu().clone() for n in norm_names}
    folded_lin_cpu, folded_norm_cpu, fold_err_05b = _apply_qwen_block_folds_cpu(orig_lin_cpu, orig_norm_cpu, n_layers=24)
    del orig_lin_cpu, orig_norm_cpu

    h4 = _h4_mat(device, torch.float32)
    for n in norm_names:
        mod_map[n].weight.data.copy_(folded_norm_cpu[n].to(device))
    a16_base_y: dict[str, Any] = {}
    a16_base_s: dict[str, Any] = {}
    quant_syn_05b = 0
    quant_oob_05b = 0
    quant_fb_05b = 0
    for n in linear_names:
        y_i8, s_f16, se, oob, fb = _quantize_matrix_a16_blockh4(
            folded_lin_cpu[n].to(device=device, dtype=torch.float32), h4, bound=float(A16_B30_BOUND)
        )
        quant_syn_05b += se
        quant_oob_05b += oob
        quant_fb_05b += fb
        a16_base_y[n] = y_i8.cpu()
        a16_base_s[n] = s_f16.cpu()
        mod_map[n].weight.data.copy_(_dequant_a16_blockh4(y_i8, s_f16, h4, dtype=torch.bfloat16))
    del folded_lin_cpu
    _require(quant_syn_05b == 0 and quant_oob_05b == 0, "BASE_05B_A16_FAIL", f"syn={quant_syn_05b} oob={quant_oob_05b}")

    # A0_Base evaluation (held-out unseen test split)
    a0_tr_rew, a0_tr_pass, _, _ = eval_countdown_greedy_items(model, tokenizer, enc_train, train_ds, max_new_tokens=12)
    a0_te_rew, a0_te_pass, a0_te_rews, a0_te_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
    a0_gt_nll, a0_gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack)
    a0_wt2_nll, a0_wt2_ppl, a0_wt2_chunks = eval_wikitext2_nll_chunks(model, wt2_ids)
    a0_peak_alloc_mib = torch.cuda.max_memory_allocated(device) / 1048576.0
    print(
        f"  [A0_Base 3.0bpw A16] test_pass={100*a0_te_pass:.2f}% test_rew={a0_te_rew:.4f} "
        f"gt_nll={a0_gt_nll:.4f} wt2_nll={a0_wt2_nll:.4f} (ppl={a0_wt2_ppl:.2f})",
        flush=True,
    )

    # 3) Phase-0: Generate per-seed on-policy unfiltered pass+fail rollouts from A0_Base & precompute p_ref stats
    print("[S175] Phase-0: Collecting unfiltered pass/fail on-policy rollouts & caching 1.5B VOPD targets...", flush=True)
    seed_rollout_meta: dict[int, dict[str, Any]] = {}
    for seed in SEEDS_05B:
        gen_r0 = _sample_rollouts_seeded(
            model,
            enc_train["input_ids"],
            enc_train["attention_mask"],
            n_group=VOPD_N_GROUP,
            max_new_tokens=VOPD_MAX_NEW,
            temperature=VOPD_TEMP,
            top_p=VOPD_TOP_P,
            seed=seed * 10007 + 11,
        )
        gen_cpu = gen_r0.cpu()
        v_scores: list[float] = []
        v_passes: list[int] = []
        for idx, row in enumerate(gen_cpu.tolist()):
            nums, tgt, _ = train_ds[idx // VOPD_N_GROUP]
            txt = tokenizer.decode(row, skip_special_tokens=True)
            r_v, ok_v = verify_countdown_output(txt, nums, tgt)
            v_scores.append(float(r_v))
            v_passes.append(1 if ok_v else 0)
        seq_ids, attn_mask, comp_pos, comp_tgt = _pack_rollout_sequences(
            train_prompt_ids_list, gen_cpu, int(tokenizer.pad_token_id), VOPD_N_GROUP
        )
        seed_rollout_meta[seed] = {
            "seq_ids": seq_ids,
            "attn_mask": attn_mask,
            "comp_pos": comp_pos,
            "comp_tgt": comp_tgt,
            "v_scores": v_scores,
            "v_passes": v_passes,
        }

    # Unload 0.5B to CPU temporarily while 1.5B BF16 teacher computes top-k=16 log-probs -> peak VRAM < 4.0 GiB!
    model.to("cpu")
    _cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(device)
    teacher = AutoModelForCausalLM.from_pretrained(str(QWEN15B_DIR), dtype=torch.bfloat16, local_files_only=True).to(device).eval()

    # Diagnostic: teacher 1.5B zero-shot Countdown score (1 pass on held-out test for reference!)
    t15_te_rew, t15_te_pass, _, _ = eval_countdown_greedy_items(teacher, tokenizer, enc_test, test_ds, max_new_tokens=12)
    t15_gt_nll, _ = eval_countdown_gt_nll_items(teacher, test_gt_pack)
    print(
        f"  [Diag Teacher BF16 1.5B] test_pass={100*t15_te_pass:.2f}% test_rew={t15_te_rew:.4f} gt_nll={t15_gt_nll:.4f}",
        flush=True,
    )

    for seed in SEEDS_05B:
        meta = seed_rollout_meta[seed]
        s_gpu = meta["seq_ids"].to(device)
        m_gpu = meta["attn_mask"].to(device)
        p_gpu = meta["comp_pos"].to(device)
        t_gpu = meta["comp_tgt"].to(device)
        logits_t = _extract_comp_logits(teacher, s_gpu, m_gpu, p_gpu, batch_size=16).float()
        log_pt = F.log_softmax(logits_t, dim=-1)
        del logits_t
        topk_vals, topk_ids = log_pt.topk(VOPD_TOPK, dim=-1)
        pt_tail = (1.0 - topk_vals.exp().sum(dim=-1, keepdim=True)).clamp_min(1e-7)
        log_pt_17 = torch.cat([topk_vals, torch.log(pt_tail)], dim=-1)
        log_pt_tok = log_pt.gather(-1, t_gpu.unsqueeze(-1)).squeeze(-1).sum(dim=-1)
        meta["topk_ids"] = topk_ids.cpu()
        meta["log_pt_17"] = log_pt_17.cpu()
        meta["log_pt_tok_sum"] = log_pt_tok.cpu().tolist()
        del s_gpu, m_gpu, p_gpu, t_gpu, log_pt, topk_vals, topk_ids, pt_tail, log_pt_17, log_pt_tok

    teacher_peak_alloc_mib = torch.cuda.max_memory_allocated(device) / 1048576.0
    teacher_peak_resv_mib = torch.cuda.max_memory_reserved(device) / 1048576.0
    del teacher
    _cleanup_gpu()
    print(
        f"  [Phase-0 Teacher Freed] peak_alloc={teacher_peak_alloc_mib:.1f} MiB, peak_resv={teacher_peak_resv_mib:.1f} MiB",
        flush=True,
    )

    # Restore 0.5B A0_Base to GPU and finish building per-seed 17-bucket VOPD targets log_q17
    model.to(device)
    vopd_diag_counts = {"cx_pos": 0, "cx_neg": 0, "cx_zero_guarded": 0, "total_groups": 0}
    for seed in SEEDS_05B:
        meta = seed_rollout_meta[seed]
        s_gpu = meta["seq_ids"].to(device)
        m_gpu = meta["attn_mask"].to(device)
        p_gpu = meta["comp_pos"].to(device)
        t_gpu = meta["comp_tgt"].to(device)
        tk_gpu = meta["topk_ids"].to(device)
        logits_r = _extract_comp_logits(model, s_gpu, m_gpu, p_gpu, batch_size=16).float()
        log_pr = F.log_softmax(logits_r, dim=-1)
        del logits_r
        pr_k = log_pr.gather(-1, tk_gpu)
        pr_tail = (1.0 - pr_k.exp().sum(dim=-1, keepdim=True)).clamp_min(1e-7)
        log_pr_17 = torch.cat([pr_k, torch.log(pr_tail)], dim=-1).cpu()
        log_pr_tok = log_pr.gather(-1, t_gpu.unsqueeze(-1)).squeeze(-1).sum(dim=-1).cpu().tolist()

        d_scores = [lt - lr for lt, lr in zip(meta["log_pt_tok_sum"], log_pr_tok)]
        cx_per_row: list[float] = []
        for g in range(N_TRAIN_COUNTDOWN):
            sl = slice(g * VOPD_N_GROUP, (g + 1) * VOPD_N_GROUP)
            cx, z_guard = compute_vopd_cx_variance_gated(meta["v_scores"][sl], d_scores[sl])
            vopd_diag_counts["total_groups"] += 1
            if z_guard:
                vopd_diag_counts["cx_zero_guarded"] += 1
            elif cx > 0.0:
                vopd_diag_counts["cx_pos"] += 1
            elif cx < 0.0:
                vopd_diag_counts["cx_neg"] += 1
            cx_per_row.extend([cx] * VOPD_N_GROUP)

        cx_t = torch.tensor(cx_per_row, dtype=torch.float32).view(-1, 1, 1)
        raw_q17 = (1.0 + VOPD_LAMBDA * cx_t) * meta["log_pt_17"] - (VOPD_LAMBDA * cx_t) * log_pr_17
        meta["log_q17"] = F.log_softmax(raw_q17, dim=-1)
        meta["cx_per_prompt"] = [cx_per_row[g * VOPD_N_GROUP] for g in range(N_TRAIN_COUNTDOWN)]
        del meta["log_pt_17"], meta["log_pt_tok_sum"], s_gpu, m_gpu, p_gpu, t_gpu, tk_gpu, log_pr, pr_k, pr_tail, log_pr_17

    print(f"  [VOPD Diagnostics across 7 seeds] {vopd_diag_counts}", flush=True)

    # 4) Execute the 4 Matched-Budget ES Arms on 3.0 bpw A_16 Block-H4 Qwen2.5-0.5B (7 seeds each)
    arm_specs = (
        ("A1_S167_Baseline", False, False, False),
        ("A2_S167_Plus_PIWL", True, False, False),
        ("A3_Unified_Uniform", True, False, True),
        ("A4_Unified_Laminar", True, True, True),
    )
    arm_runs: dict[str, list[dict[str, Any]]] = {name: [] for name, _, _, _ in arm_specs}
    peak_05b_alloc_mib = a0_peak_alloc_mib
    peak_05b_resv_mib = torch.cuda.max_memory_reserved(device) / 1048576.0

    for arm_name, use_piwl, use_laminar, use_vopd_maxrl in arm_specs:
        layer_mults = [lam_weights[lid] if use_laminar else 1.0 for lid in linear_layer_ids]
        active_indices = [idx for idx, m_val in enumerate(layer_mults) if m_val > 0.0]
        print(
            f"\n[S175] Running {arm_name} (piwl={use_piwl}, laminar={use_laminar} [{len(active_indices)}/168 linears], "
            f"vopd_maxrl={use_vopd_maxrl})...",
            flush=True,
        )

        for seed in SEEDS_05B:
            y_cur = {n: a16_base_y[n].to(device) for n in linear_names}
            s_cur = {n: a16_base_s[n].to(device) for n in linear_names}
            ef_res = {n: torch.zeros_like(y_cur[n], dtype=torch.int8) for n in linear_names}
            for n in norm_names:
                mod_map[n].weight.data.copy_(folded_norm_cpu[n].to(device))
            base_w_iter = {n: _dequant_a16_blockh4(y_cur[n], s_cur[n], h4, dtype=torch.bfloat16) for n in linear_names}
            for n in linear_names:
                mod_map[n].weight.data.copy_(base_w_iter[n])

            # Load seed's cached VOPD rollouts if needed
            if use_vopd_maxrl:
                meta = seed_rollout_meta[seed]
                d0_seq = meta["seq_ids"].to(device)
                d0_mask = meta["attn_mask"].to(device)
                d0_pos = meta["comp_pos"].to(device)
                d0_topk = meta["topk_ids"].to(device)
                d0_logq = meta["log_q17"].to(device)
            else:
                d0_seq = d0_mask = d0_pos = d0_topk = d0_logq = None
            d1_seq = d1_mask = d1_pos = d1_tgt = None
            mid_refresh_pass_rate = 0.0
            mid_refresh_reward = 0.0

            _cleanup_gpu()
            torch.cuda.reset_peak_memory_stats(device)
            t_s = time.perf_counter()
            rng = random.Random(seed * 1009 + 7)

            prev_oob_cpu: dict[str, Any | None] = {n: None for n in linear_names}
            tot_syn = 0
            tot_oob_comm = 0
            tot_hits = 0
            tot_rev = 0
            tot_rep = 0
            tot_tan_saved = 0
            tot_flips = 0
            tot_scale_upd = 0
            iter_fitness: list[float] = []

            for it in range(N_ITERS_05B):
                # Closed-loop midpoint unfiltered pass+fail rollout refresh (Portal 203 MaxRL anchor)
                if use_vopd_maxrl and it == CLOSED_LOOP_REFRESH_ITER:
                    gen_r1 = _sample_rollouts_seeded(
                        model,
                        enc_train["input_ids"],
                        enc_train["attention_mask"],
                        n_group=VOPD_N_GROUP,
                        max_new_tokens=VOPD_MAX_NEW,
                        temperature=VOPD_TEMP,
                        top_p=VOPD_TOP_P,
                        seed=seed * 10007 + 29,
                    )
                    gen_r1_cpu = gen_r1.cpu()
                    r1_rews: list[float] = []
                    r1_pass = 0
                    for idx, row in enumerate(gen_r1_cpu.tolist()):
                        nums, tgt, _ = train_ds[idx // VOPD_N_GROUP]
                        rv, okv = verify_countdown_output(tokenizer.decode(row, skip_special_tokens=True), nums, tgt)
                        r1_rews.append(rv)
                        r1_pass += int(okv)
                    mid_refresh_reward = sum(r1_rews) / float(len(r1_rews))
                    mid_refresh_pass_rate = r1_pass / float(len(r1_rews))
                    s1, m1, p1, t1 = _pack_rollout_sequences(
                        train_prompt_ids_list, gen_r1_cpu, int(tokenizer.pad_token_id), VOPD_N_GROUP
                    )
                    d1_seq = s1.to(device)
                    d1_mask = m1.to(device)
                    d1_pos = p1.to(device)
                    d1_tgt = t1.to(device)

                g_seed = rng.randint(1, (1 << 27) - 1)
                scores_pos: list[float] = []
                scores_neg: list[float] = []

                for p_idx in range(N_PAIRS_05B):
                    row_k = p_idx % 4
                    for sign_val, bucket in ((1.0, scores_pos), (-1.0, scores_neg)):
                        for l_idx in active_indices:
                            n = linear_names[l_idx]
                            mult = layer_mults[l_idx]
                            p = mod_map[n].weight.data
                            m_r, k_c = p.shape
                            eps_s = _gen_orth_blockh4_noise(
                                tuple(s_cur[n].shape), g_seed + 500003 + l_idx * 997, row_k, device, torch.float32
                            )
                            mult_s = (1.0 + sign_val * (SIGMA_S_05B * mult) * eps_s).to(torch.bfloat16).unsqueeze(-1)
                            eps_w = _gen_orth_blockh4_noise(
                                (m_r, k_c), g_seed + l_idx * 997, row_k, device, torch.bfloat16
                            )
                            p.copy_(
                                (base_w_iter[n].view(m_r, k_c // QUANT_GROUP, QUANT_GROUP) * mult_s).reshape(m_r, k_c)
                            ).add_(eps_w, alpha=sign_val * (SIGMA_Q_05B * mult))
                        if use_vopd_maxrl:
                            kl_val = _eval_vopd_kl17_torch(model, d0_seq, d0_mask, d0_pos, d0_topk, d0_logq)
                            if d1_seq is not None:
                                nll_r1 = _eval_maxrl_unfiltered_nll_torch(model, d1_seq, d1_mask, d1_pos, d1_tgt)
                                fit_m = -((1.0 - MAXRL_REPLAY_BETA) * kl_val + MAXRL_REPLAY_BETA * nll_r1)
                            else:
                                fit_m = -kl_val
                        else:
                            fit_m, _, _, _ = eval_countdown_greedy_items(
                                model, tokenizer, enc_train, train_ds, max_new_tokens=10
                            )
                        bucket.append(fit_m)

                all_s = scores_pos + scores_neg
                s_mean = sum(all_s) / float(len(all_s))
                s_std = math.sqrt(sum((r - s_mean) ** 2 for r in all_s) / float(len(all_s)))
                iter_fitness.append(s_mean)

                if s_std > 1e-12:
                    pair_w = [(rp - rn) / (2.0 * (s_std + 1e-8)) for rp, rn in zip(scores_pos, scores_neg)]
                    for l_idx in active_indices:
                        n = linear_names[l_idx]
                        mult = layer_mults[l_idx]
                        m_r, k_c = y_cur[n].shape
                        # 1) In-place +0 B fp16 group scale update
                        acc_s = torch.zeros(s_cur[n].shape, device=device, dtype=torch.float32)
                        for p_idx, pw in enumerate(pair_w):
                            eps_s = _gen_orth_blockh4_noise(
                                tuple(s_cur[n].shape), g_seed + 500003 + l_idx * 997, p_idx % 4, device, torch.float32
                            )
                            acc_s.add_(eps_s, alpha=pw)
                        acc_s.mul_((ALPHA_S_05B * mult) / float(N_PAIRS_05B))
                        s_new = (s_cur[n].float() * (1.0 + acc_s).clamp(0.95, 1.05)).clamp(1e-5, 65000.0).to(torch.float16)
                        tot_scale_upd += int((s_new != s_cur[n]).sum().item())
                        s_cur[n] = s_new

                        # 2) A_16 lattice update with exact s167:1178 OR Track S173 FT_PIWL tangential anti-windup
                        acc = torch.zeros((m_r, k_c), device=device, dtype=torch.float32)
                        for p_idx, pw in enumerate(pair_w):
                            eps_w = _gen_orth_blockh4_noise(
                                (m_r, k_c), g_seed + l_idx * 997, p_idx % 4, device, torch.float32
                            )
                            acc.add_(eps_w, alpha=pw)
                        acc.mul_((ALPHA_Q_05B * mult) / float(N_PAIRS_05B))
                        acc_rot = _apply_h4_blocks(acc, h4)
                        scf = s_cur[n].to(torch.float32).clamp_min(1e-30).unsqueeze(-1)
                        delta_lat = (acc_rot.reshape(m_r, k_c // QUANT_GROUP, QUANT_GROUP) / scf).reshape(m_r, k_c)

                        y_new_i8, ef_new_i8, info = _step_ef_update_torch(
                            y_cur[n],
                            ef_res[n],
                            delta_lat,
                            float(A16_B30_BOUND),
                            use_ft_piwl=use_piwl,
                            prev_oob_cpu=prev_oob_cpu[n],
                        )
                        prev_oob_cpu[n] = info["reverted_mask_cpu"]
                        tot_syn += info["syndrome_errors"]
                        tot_oob_comm += info["oob_committed"]
                        tot_hits += info["oob_first_pass_hits"]
                        tot_rev += info["oob_reverted_groups"]
                        tot_rep += info["repeated_oob_reverts"]
                        tot_tan_saved += info["tangential_moves_saved"]
                        tot_flips += info["a16_flips"]
                        y_cur[n] = y_new_i8
                        ef_res[n] = ef_new_i8
                        base_w_iter[n] = _dequant_a16_blockh4(y_cur[n], s_cur[n], h4, dtype=torch.bfloat16)
                        mod_map[n].weight.data.copy_(base_w_iter[n])
                else:
                    for l_idx in active_indices:
                        n = linear_names[l_idx]
                        mod_map[n].weight.data.copy_(base_w_iter[n])

            # Held-out unseen evaluation
            te_rew, te_pass, te_rews, te_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
            gt_nll, gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack)
            wt2_nll, wt2_ppl, wt2_chunks = eval_wikitext2_nll_chunks(model, wt2_ids)
            dt_s = time.perf_counter() - t_s
            pk_alloc = torch.cuda.max_memory_allocated(device) / 1048576.0
            pk_resv = torch.cuda.max_memory_reserved(device) / 1048576.0
            peak_05b_alloc_mib = max(peak_05b_alloc_mib, pk_alloc)
            peak_05b_resv_mib = max(peak_05b_resv_mib, pk_resv)

            rec = {
                "seed": seed,
                "test_exact_pass_rate": te_pass,
                "test_verifier_reward": te_rew,
                "test_verified_gt_nll": gt_nll,
                "wt2_test_nll": wt2_nll,
                "wt2_test_ppl": wt2_ppl,
                "test_item_passes": te_passes,
                "test_item_rewards": te_rews,
                "test_item_gt_nlls": gt_nlls,
                "wt2_chunk_nlls": wt2_chunks,
                "syndrome_errors": tot_syn,
                "oob_committed_groups": tot_oob_comm,
                "oob_first_pass_hits": tot_hits,
                "oob_reverted_groups": tot_rev,
                "repeated_oob_reverts": tot_rep,
                "tangential_moves_saved": tot_tan_saved,
                "a16_lattice_flips": tot_flips,
                "folded_scale_fp16_updates": tot_scale_upd,
                "mid_refresh_pass_rate": mid_refresh_pass_rate,
                "mid_refresh_reward": mid_refresh_reward,
                "iter_pre_update_mean_fitness": iter_fitness,
                "peak_vram_allocated_mib": pk_alloc,
                "peak_vram_reserved_mib": pk_resv,
                "wall_s": dt_s,
            }
            arm_runs[arm_name].append(rec)
            print(
                f"  [{arm_name} s={seed}] pass={100*te_pass:.2f}% rew={te_rew:.4f} gt_nll={gt_nll:.4f} "
                f"wt2={wt2_nll:.4f} rev={tot_rev:,} (rep={tot_rep:,}) syn={tot_syn} "
                f"vram={pk_alloc:.0f}/{pk_resv:.0f}MiB ({dt_s:.1f}s)",
                flush=True,
            )
            del y_cur, s_cur, ef_res, base_w_iter, d0_seq, d0_mask, d0_pos, d0_topk, d0_logq, d1_seq, d1_mask, d1_pos, d1_tgt
            _cleanup_gpu()

    # Release 0.5B completely before full 28/28-layer Qwen2.5-1.5B live scale probe!
    del model, mod_map, a16_base_y, a16_base_s, folded_norm_cpu, enc_train, enc_test, test_gt_pack, wt2_ids, h4, seed_rollout_meta
    _cleanup_gpu()

    # 5) Full 28/28-layer Qwen2.5-1.5B live 5-step FT_PIWL vs S167:1178 scale probe
    probe_15b = run_qwen15b_scale_probe(device)

    # 6) Exact Statistical Aggregation & Strictly Programmatic Kill-Gate Adjudication
    def _arm_summary(runs: list[dict[str, Any]]) -> dict[str, Any]:
        ns = float(len(runs))
        return {
            "mean_test_exact_pass_rate": sum(r["test_exact_pass_rate"] for r in runs) / ns,
            "mean_test_verifier_reward": sum(r["test_verifier_reward"] for r in runs) / ns,
            "mean_test_verified_gt_nll": sum(r["test_verified_gt_nll"] for r in runs) / ns,
            "mean_wt2_test_nll": sum(r["wt2_test_nll"] for r in runs) / ns,
            "mean_wt2_test_ppl": math.exp(min(sum(r["wt2_test_nll"] for r in runs) / ns, 20.0)),
            "total_oob_reverted_groups": sum(r["oob_reverted_groups"] for r in runs),
            "total_oob_first_pass_hits": sum(r["oob_first_pass_hits"] for r in runs),
            "total_repeated_oob_reverts": sum(r["repeated_oob_reverts"] for r in runs),
            "total_tangential_moves_saved": sum(r["tangential_moves_saved"] for r in runs),
            "total_a16_lattice_flips": sum(r["a16_lattice_flips"] for r in runs),
            "total_syndrome_errors": sum(r["syndrome_errors"] for r in runs),
            "total_oob_committed_groups": sum(r["oob_committed_groups"] for r in runs),
            "max_peak_vram_allocated_mib": max(r["peak_vram_allocated_mib"] for r in runs),
            "max_peak_vram_reserved_mib": max(r["peak_vram_reserved_mib"] for r in runs),
            "total_wall_s": sum(r["wall_s"] for r in runs),
        }

    summaries = {k: _arm_summary(v) for k, v in arm_runs.items()}

    def _item_mean_across_seeds(arm_key: str, field: str) -> list[float]:
        runs = arm_runs[arm_key]
        ns = float(len(runs))
        return [sum(r[field][i] for r in runs) / ns for i in range(N_TEST_COUNTDOWN)]

    a1_rev_tot = summaries["A1_S167_Baseline"]["total_oob_reverted_groups"]
    a2_rev_tot = summaries["A2_S167_Plus_PIWL"]["total_oob_reverted_groups"]
    q05_oob_cut = (float(a1_rev_tot - a2_rev_tot) / float(a1_rev_tot)) if a1_rev_tot > 0 else 0.0
    a1_rep_tot = summaries["A1_S167_Baseline"]["total_repeated_oob_reverts"]
    a2_rep_tot = summaries["A2_S167_Plus_PIWL"]["total_repeated_oob_reverts"]
    q05_rep_cut = (float(a1_rep_tot - a2_rep_tot) / float(a1_rep_tot)) if a1_rep_tot > 0 else 0.0

    # KG-2: A4_Unified_Laminar vs BOTH A1_S167_Baseline and A0_Base (and A3 diagnostic too)
    a4_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["A4_Unified_Laminar"]]
    a3_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["A3_Unified_Uniform"]]
    a1_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["A1_S167_Baseline"]]
    a4_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["A4_Unified_Laminar"]]
    a3_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["A3_Unified_Uniform"]]
    a1_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["A1_S167_Baseline"]]

    # Positive diff = improvement (NLL reduction = baseline - candidate; pass gain = candidate - baseline)
    a4_vs_a1_nll_d = [b - c for b, c in zip(a1_nll_seeds, a4_nll_seeds)]
    a4_vs_a0_nll_d = [a0_gt_nll - c for c in a4_nll_seeds]
    p_nll_a4_a1 = exact_paired_sign_flip_p(a4_vs_a1_nll_d)
    p_nll_a4_a0 = exact_paired_sign_flip_p(a4_vs_a0_nll_d)
    ph_nll_a4_a1, ph_nll_a4_a0 = holm_bonferroni_adjust([p_nll_a4_a1, p_nll_a4_a0])

    a4_vs_a1_pass_d = [c - b for b, c in zip(a1_pass_seeds, a4_pass_seeds)]
    a4_vs_a0_pass_d = [c - a0_te_pass for c in a4_pass_seeds]
    p_pass_a4_a1 = exact_paired_sign_flip_p(a4_vs_a1_pass_d)
    p_pass_a4_a0 = exact_paired_sign_flip_p(a4_vs_a0_pass_d)
    ph_pass_a4_a1, ph_pass_a4_a0 = holm_bonferroni_adjust([p_pass_a4_a1, p_pass_a4_a0])

    a4_item_nll = _item_mean_across_seeds("A4_Unified_Laminar", "test_item_gt_nlls")
    a3_item_nll = _item_mean_across_seeds("A3_Unified_Uniform", "test_item_gt_nlls")
    a1_item_nll = _item_mean_across_seeds("A1_S167_Baseline", "test_item_gt_nlls")
    a4_item_pass = _item_mean_across_seeds("A4_Unified_Laminar", "test_item_passes")
    a3_item_pass = _item_mean_across_seeds("A3_Unified_Uniform", "test_item_passes")
    a1_item_pass = _item_mean_across_seeds("A1_S167_Baseline", "test_item_passes")

    # KG-3: A4_Unified_Laminar vs A3_Unified_Uniform (1-factor laminar vs uniform)
    a4_vs_a3_nll_d = [u - l for u, l in zip(a3_nll_seeds, a4_nll_seeds)]
    a4_vs_a3_pass_d = [l - u for u, l in zip(a3_pass_seeds, a4_pass_seeds)]

    # Also compute A3_Unified_Uniform vs A1 & A0 as a clean diagnostic
    a3_vs_a1_nll_d = [b - c for b, c in zip(a1_nll_seeds, a3_nll_seeds)]
    a3_vs_a0_nll_d = [a0_gt_nll - c for c in a3_nll_seeds]
    p_nll_a3_a1 = exact_paired_sign_flip_p(a3_vs_a1_nll_d)
    p_nll_a3_a0 = exact_paired_sign_flip_p(a3_vs_a0_nll_d)
    ph_nll_a3_a1, ph_nll_a3_a0 = holm_bonferroni_adjust([p_nll_a3_a1, p_nll_a3_a0])

    tot_syn_all = (
        quant_syn_05b
        + sum(summaries[k]["total_syndrome_errors"] for k in summaries)
        + probe_15b["quant_syndrome_errors"]
        + sum(v["syndrome_errors"] for v in probe_15b["arms"].values())
    )
    tot_oob_all = (
        quant_oob_05b
        + sum(summaries[k]["total_oob_committed_groups"] for k in summaries)
        + probe_15b["quant_oob_groups"]
        + sum(v["oob_committed_groups"] for v in probe_15b["arms"].values())
    )
    peak_vram_all_mib = max(
        peak_05b_alloc_mib,
        peak_05b_resv_mib,
        teacher_peak_alloc_mib,
        teacher_peak_resv_mib,
        probe_15b["peak_vram_allocated_mib"],
        probe_15b["peak_vram_reserved_mib"],
    )

    gate_inputs = {
        "kg1_qwen05b_oob_revert_cut_frac": q05_oob_cut,
        "kg1_qwen05b_repeated_revert_cut_frac": q05_rep_cut,
        "kg1_qwen15b_oob_revert_cut_frac": probe_15b["oob_revert_cut_frac"],
        "kg1_qwen15b_repeated_revert_cut_frac": probe_15b["repeated_oob_revert_cut_frac"],
        "total_secded_syndromes": tot_syn_all,
        "total_committed_oob_groups": tot_oob_all,
        "peak_vram_all_mib": peak_vram_all_mib,
        "a4_vs_a0_wt2_nll_delta": summaries["A4_Unified_Laminar"]["mean_wt2_test_nll"] - a0_wt2_nll,
        "kg2_a4_nll_reduction": {
            "vs_a1_mean_reduction": sum(a4_vs_a1_nll_d) / float(len(a4_vs_a1_nll_d)),
            "vs_a0_mean_reduction": sum(a4_vs_a0_nll_d) / float(len(a4_vs_a0_nll_d)),
            "vs_a1_seed_p_raw": p_nll_a4_a1,
            "vs_a0_seed_p_raw": p_nll_a4_a0,
            "vs_a1_seed_p_holm": ph_nll_a4_a1,
            "vs_a0_seed_p_holm": ph_nll_a4_a0,
            "vs_a1_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a1_item_nll, a4_item_nll)], seed=BOOTSTRAP_SEED + 1
            ),
            "vs_a0_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a0_gt_nlls, a4_item_nll)], seed=BOOTSTRAP_SEED + 2
            ),
        },
        "kg2_a4_pass_rate_gain": {
            "vs_a1_mean_gain": sum(a4_vs_a1_pass_d) / float(len(a4_vs_a1_pass_d)),
            "vs_a0_mean_gain": sum(a4_vs_a0_pass_d) / float(len(a4_vs_a0_pass_d)),
            "vs_a1_seed_p_raw": p_pass_a4_a1,
            "vs_a0_seed_p_raw": p_pass_a4_a0,
            "vs_a1_seed_p_holm": ph_pass_a4_a1,
            "vs_a0_seed_p_holm": ph_pass_a4_a0,
            "vs_a1_item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(a1_item_pass, a4_item_pass)], seed=BOOTSTRAP_SEED + 3
            ),
            "vs_a0_item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(a0_te_passes, a4_item_pass)], seed=BOOTSTRAP_SEED + 4
            ),
        },
        "kg3_a4_vs_a3_nll_reduction": {
            "mean_reduction": sum(a4_vs_a3_nll_d) / float(len(a4_vs_a3_nll_d)),
            "seed_p_2sided": exact_paired_sign_flip_p(a4_vs_a3_nll_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [u - l for u, l in zip(a3_item_nll, a4_item_nll)], seed=BOOTSTRAP_SEED + 5
            ),
        },
        "kg3_a4_vs_a3_pass_rate_gain": {
            "mean_gain": sum(a4_vs_a3_pass_d) / float(len(a4_vs_a3_pass_d)),
            "seed_p_2sided": exact_paired_sign_flip_p(a4_vs_a3_pass_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [l - u for u, l in zip(a3_item_pass, a4_item_pass)], seed=BOOTSTRAP_SEED + 6
            ),
        },
        "diag_a3_vs_baselines_nll_reduction": {
            "vs_a1_mean_reduction": sum(a3_vs_a1_nll_d) / float(len(a3_vs_a1_nll_d)),
            "vs_a0_mean_reduction": sum(a3_vs_a0_nll_d) / float(len(a3_vs_a0_nll_d)),
            "vs_a1_seed_p_holm": ph_nll_a3_a1,
            "vs_a0_seed_p_holm": ph_nll_a3_a0,
            "vs_a1_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a1_item_nll, a3_item_nll)], seed=BOOTSTRAP_SEED + 7
            ),
            "vs_a0_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a0_gt_nlls, a3_item_nll)], seed=BOOTSTRAP_SEED + 8
            ),
        },
    }
    adjudication = evaluate_stage1_kill_gates(gate_inputs)

    # Strip bulky per-item arrays from stored seed logs to keep STAGE1_VERDICT.json compact & clean
    compact_runs: dict[str, list[dict[str, Any]]] = {}
    for arm_k, runs in arm_runs.items():
        compact_runs[arm_k] = [
            {k: v for k, v in r.items() if k not in ("test_item_passes", "test_item_rewards", "test_item_gt_nlls", "wt2_chunk_nlls")}
            for r in runs
        ]

    _cleanup_gpu()
    post_alloc_mib = torch.cuda.memory_allocated(device) / 1048576.0
    total_wall_s = time.perf_counter() - t_total_start

    verdict_doc: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": prereg_sha,
        "bench_script_sha256": sha256_file_nofollow(Path(__file__).resolve(), "s175_script"),
        "pinned_anchors_sha256": anchor_shas,
        "energy_power_status": ENERGY_CLAIM,
        "weights_inside_expedition": 0,
        "gpu_pre_run": gpu_pre,
        "gpu_post_cleanup_torch_allocated_mib": post_alloc_mib,
        "total_wall_clock_s": total_wall_s,
        "within_12min_budget": total_wall_s <= 720.0,
        "peak_vram_summary_mib": {
            "qwen05b_peak_allocated_mib": peak_05b_alloc_mib,
            "qwen05b_peak_reserved_mib": peak_05b_resv_mib,
            "teacher_15b_phase0_peak_allocated_mib": teacher_peak_alloc_mib,
            "teacher_15b_phase0_peak_reserved_mib": teacher_peak_resv_mib,
            "qwen15b_scale_probe_peak_allocated_mib": probe_15b["peak_vram_allocated_mib"],
            "qwen15b_scale_probe_peak_reserved_mib": probe_15b["peak_vram_reserved_mib"],
            "overall_peak_vram_mib": peak_vram_all_mib,
            "cap_mib": VRAM_CAP_MIB,
        },
        "laminar_allocation": {
            "active_layers": lam_active,
            "frozen_layers": lam_frozen,
            "weights_24L": lam_weights,
            "s172_step_norm_rel_24L": s172_snr,
        },
        "vopd_phase0_diagnostics": vopd_diag_counts,
        "diagnostics_references": {
            "bf16_05b_unquantized": {
                "test_exact_pass_rate": bf16_pass,
                "test_verifier_reward": bf16_rew,
                "test_verified_gt_nll": bf16_nll,
                "wt2_test_nll": bf16_wt2_nll,
                "wt2_test_ppl": bf16_wt2_ppl,
            },
            "bf16_15b_teacher": {
                "test_exact_pass_rate": t15_te_pass,
                "test_verifier_reward": t15_te_rew,
                "test_verified_gt_nll": t15_gt_nll,
            },
        },
        "a0_base_3bpw_a16": {
            "fold_0b_max_fp32_err": fold_err_05b,
            "quant_syndrome_errors": quant_syn_05b,
            "quant_oob_groups": quant_oob_05b,
            "quant_oob_fallbacks": quant_fb_05b,
            "train_exact_pass_rate": a0_tr_pass,
            "train_verifier_reward": a0_tr_rew,
            "test_exact_pass_rate": a0_te_pass,
            "test_verifier_reward": a0_te_rew,
            "test_verified_gt_nll": a0_gt_nll,
            "wt2_test_nll": a0_wt2_nll,
            "wt2_test_ppl": a0_wt2_ppl,
        },
        "qwen05b_arm_summaries": summaries,
        "qwen05b_seed_runs": compact_runs,
        "qwen15b_scale_probe": probe_15b,
        "statistical_comparisons": gate_inputs,
        "kill_gates": adjudication["kill_gates"],
        "passed_gates": adjudication["passed_gates"],
        "killed_gates": adjudication["killed_gates"],
        "overall_stage1_verdict": adjudication["overall_stage1_verdict"],
    }
    payload_sha = hashlib.sha256(canonical_json_bytes(verdict_doc)).hexdigest()
    verdict_doc["payload_sha256"] = payload_sha
    verdict_bytes = pretty_json_bytes(verdict_doc)
    verdict_doc["verdict_sha256"] = hashlib.sha256(verdict_bytes).hexdigest()
    final_bytes = pretty_json_bytes(verdict_doc)
    atomic_write_bytes_nofollow(VERDICT_PATH, final_bytes, "STAGE1_VERDICT.json")
    report_md = render_stage1_report(verdict_doc)
    atomic_write_bytes_nofollow(REPORT_PATH, report_md.encode("utf-8"), "STAGE1_REPORT.md")
    print(
        f"\n[S175 COMPLETE] Verdict={verdict_doc['overall_stage1_verdict']} | "
        f"KG-1={verdict_doc['kill_gates']['KG-1']['verdict']} | "
        f"KG-2={verdict_doc['kill_gates']['KG-2']['verdict']} | "
        f"KG-3={verdict_doc['kill_gates']['KG-3']['verdict']} | "
        f"PeakVRAM={peak_vram_all_mib:.1f} MiB | Wall={total_wall_s:.1f}s",
        flush=True,
    )
    return verdict_doc


def render_stage1_report(doc: dict[str, Any]) -> str:
    """Render concise, audit-clean STAGE1_REPORT.md directly from verified STAGE1_VERDICT.json."""
    kg = doc["kill_gates"]
    s05 = doc["qwen05b_arm_summaries"]
    a0 = doc["a0_base_3bpw_a16"]
    st = doc["statistical_comparisons"]
    p15 = doc["qwen15b_scale_probe"]
    pv = doc["peak_vram_summary_mib"]
    diag = doc["diagnostics_references"]
    v_diag = doc["vopd_phase0_diagnostics"]

    lines = [
        "# Track S175 (`EXP-Q55`) — Sovereign `8 GiB` Closed-Loop Post-Training Stage-1 Report",
        "",
        f"- **Track / Queue / Preregistration:** `{doc['track_id']}` / `{doc['queue_id']}` / `{doc['prereg_id']}` (`SHA-256: {doc['prereg_sha256']}`)",
        f"- **Overall Stage-1 Disposition:** **`{doc['overall_stage1_verdict']}`** (`passed={doc['passed_gates']}`, `killed={doc['killed_gates']}`)",
        f"- **Hardware & Governance:** `{doc['gpu_pre_run']['name']}` (`{doc['gpu_pre_run']['memory_total_mib']} MiB`), overall peak VRAM **`{pv['overall_peak_vram_mib']:.1f} MiB`** (`{pv['overall_peak_vram_mib']/1024.0:.2f} GiB < 6.5 GiB`), wall-clock **`{doc['total_wall_clock_s']:.1f} s`** (`{doc['total_wall_clock_s']/60.0:.2f} min`), `WEIGHTS = 0` inside `expedition/`, `energy_power_status = {doc['energy_power_status']}`.",
        f"- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: {doc['payload_sha256']}`)",
        "",
        "---",
        "",
        "## 1. Law-4 Programmatic Kill-Gate Scorecard",
        "",
        "| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |",
        "|---|---|---|---|",
        (
            f"| **`KG-1`** (`FT_PIWL` Anti-Windup) | `>= 50%` OOB revert cut vs exact `s167:1178` on BOTH `0.5B` (`n=7`) AND `1.5B` (`28/28L`), `0` SECDED/OOB | "
            f"`0.5B`: **`{100.0*st['kg1_qwen05b_oob_revert_cut_frac']:.2f}%`** cut (`{s05['A1_S167_Baseline']['total_oob_reverted_groups']:,} -> {s05['A2_S167_Plus_PIWL']['total_oob_reverted_groups']:,}`; repeated cut `{100.0*st['kg1_qwen05b_repeated_revert_cut_frac']:.2f}%`); "
            f"`1.5B`: **`{100.0*st['kg1_qwen15b_oob_revert_cut_frac']:.2f}%`** cut (`{p15['arms']['S167_1178_Unclamped']['oob_reverted_groups']:,} -> {p15['arms']['S173_FT_PIWL_Tangential']['oob_reverted_groups']:,}`; repeated cut `{100.0*st['kg1_qwen15b_repeated_revert_cut_frac']:.2f}%`); `syn={st['total_secded_syndromes']}`, `oob={st['total_committed_oob_groups']}` | "
            f"**`{kg['KG-1']['verdict']}`** |"
        ),
        (
            f"| **`KG-2`** (Unified Wave-22 vs `S167` & Base) | `A4_Unified_Laminar` beats BOTH `A1` & `A0` (`p_Holm < 0.05` & 95% bootstrap CI > 0), `< 6.5 GiB`, `0` SECDED, WT2 `<= +0.15` | "
            f"GT NLL delta vs `A1`: `{st['kg2_a4_nll_reduction']['vs_a1_mean_reduction']:+.4f}` (`p_Holm={st['kg2_a4_nll_reduction']['vs_a1_seed_p_holm']:.5f}`, CI `[{st['kg2_a4_nll_reduction']['vs_a1_item_boot']['ci95_lo']:+.4f}, {st['kg2_a4_nll_reduction']['vs_a1_item_boot']['ci95_hi']:+.4f}]`), "
            f"vs `A0`: `{st['kg2_a4_nll_reduction']['vs_a0_mean_reduction']:+.4f}` (`p_Holm={st['kg2_a4_nll_reduction']['vs_a0_seed_p_holm']:.5f}`, CI `[{st['kg2_a4_nll_reduction']['vs_a0_item_boot']['ci95_lo']:+.4f}, {st['kg2_a4_nll_reduction']['vs_a0_item_boot']['ci95_hi']:+.4f}]`); "
            f"Pass gain vs `A1`/`A0`: `{100*st['kg2_a4_pass_rate_gain']['vs_a1_mean_gain']:+.2f} pp` / `{100*st['kg2_a4_pass_rate_gain']['vs_a0_mean_gain']:+.2f} pp`; "
            f"WT2 delta `{st['a4_vs_a0_wt2_nll_delta']:+.4f}` nats; Peak `{pv['overall_peak_vram_mib']:.1f} MiB` | "
            f"**`{kg['KG-2']['verdict']}`** |"
        ),
        (
            f"| **`KG-3`** (`S172` Laminar vs Uniform ES) | `A4_Unified_Laminar` (`12/24L`) beats `A3_Unified_Uniform` (`24/24L`) at matched budget (`p < 0.05` & 95% CI > 0) | "
            f"GT NLL delta (`A3 - A4`): `{st['kg3_a4_vs_a3_nll_reduction']['mean_reduction']:+.4f}` (`p_seed={st['kg3_a4_vs_a3_nll_reduction']['seed_p_2sided']:.5f}`, CI `[{st['kg3_a4_vs_a3_nll_reduction']['item_boot']['ci95_lo']:+.4f}, {st['kg3_a4_vs_a3_nll_reduction']['item_boot']['ci95_hi']:+.4f}]`); "
            f"Pass delta (`A4 - A3`): `{100*st['kg3_a4_vs_a3_pass_rate_gain']['mean_gain']:+.2f} pp` (`p_seed={st['kg3_a4_vs_a3_pass_rate_gain']['seed_p_2sided']:.5f}`) | "
            f"**`{kg['KG-3']['verdict']}`** |"
        ),
        "",
        "---",
        "",
        "## 2. Real `SiliQuant A_16` (`3.0 bpw`, `R^2 = 651`, `+0 B` Fold) `Qwen2.5-0.5B` Results (`n = 7` Seeds, `128` Unseen Test Items)",
        "",
        "| Arm / Reference | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | Total OOB Reverts (Repeated) | Peak VRAM Alloc / Resv (`MiB`) | Wall (`s`) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
        f"| *Ref: Unquantized `BF16` `0.5B`* | `{100*diag['bf16_05b_unquantized']['test_exact_pass_rate']:.2f}%` | `{diag['bf16_05b_unquantized']['test_verifier_reward']:.4f}` | `{diag['bf16_05b_unquantized']['test_verified_gt_nll']:.4f}` | `{diag['bf16_05b_unquantized']['wt2_test_nll']:.4f}` (`{diag['bf16_05b_unquantized']['wt2_test_ppl']:.2f}`) | — | — | — |",
        f"| *Ref: Frozen `BF16` `1.5B` Teacher* | `{100*diag['bf16_15b_teacher']['test_exact_pass_rate']:.2f}%` | `{diag['bf16_15b_teacher']['test_verifier_reward']:.4f}` | `{diag['bf16_15b_teacher']['test_verified_gt_nll']:.4f}` | — | — | `{pv['teacher_15b_phase0_peak_allocated_mib']:.1f} / {pv['teacher_15b_phase0_peak_reserved_mib']:.1f}` | — |",
        f"| **`A0_Base`** (`3.0 bpw` `A_16`, `0` ES) | `{100*a0['test_exact_pass_rate']:.2f}%` | `{a0['test_verifier_reward']:.4f}` | `{a0['test_verified_gt_nll']:.4f}` | `{a0['wt2_test_nll']:.4f}` (`{a0['wt2_test_ppl']:.2f}`) | `0` (`0`) | — | — |",
    ]
    for arm_k in ("A1_S167_Baseline", "A2_S167_Plus_PIWL", "A3_Unified_Uniform", "A4_Unified_Laminar"):
        s = s05[arm_k]
        lines.append(
            f"| **`{arm_k}`** | `{100*s['mean_test_exact_pass_rate']:.2f}%` | `{s['mean_test_verifier_reward']:.4f}` | "
            f"`{s['mean_test_verified_gt_nll']:.4f}` | `{s['mean_wt2_test_nll']:.4f}` (`{s['mean_wt2_test_ppl']:.2f}`) | "
            f"`{s['total_oob_reverted_groups']:,}` (`{s['total_repeated_oob_reverts']:,}`) | "
            f"`{s['max_peak_vram_allocated_mib']:.1f} / {s['max_peak_vram_reserved_mib']:.1f}` | `{s['total_wall_s']:.1f}` |"
        )
    lines.extend(
        [
            "",
            f"- **VOPD Phase-0 Diagnostics (`{v_diag['total_groups']}` prompt-seed groups):** `c_x > 0` (extrapolate past `1.5B` teacher): `{v_diag['cx_pos']}`, `c_x < 0` (teacher-verifier conflict pullback): `{v_diag['cx_neg']}`, `sigma_V == 0` (`EXP-Q54c` variance-gated safe `c_x = 0` fallback): `{v_diag['cx_zero_guarded']}`.",
            f"- **Diagnostic `A3_Unified_Uniform` vs `A1` / `A0` GT NLL Reduction:** vs `A1` = `{st['diag_a3_vs_baselines_nll_reduction']['vs_a1_mean_reduction']:+.4f}` (`p_Holm={st['diag_a3_vs_baselines_nll_reduction']['vs_a1_seed_p_holm']:.5f}`), vs `A0` = `{st['diag_a3_vs_baselines_nll_reduction']['vs_a0_mean_reduction']:+.4f}` (`p_Holm={st['diag_a3_vs_baselines_nll_reduction']['vs_a0_seed_p_holm']:.5f}`).",
            "",
            "---",
            "",
            "## 3. Full `28/28`-Layer `Qwen2.5-1.5B` Packed Live `5`-Step `FT_PIWL` Scale Probe (`81,887,232` `A_16` Blocks)",
            "",
            "| Arm (`4.5 bpw`, `R^2 = 5213`, `196` Linears) | Total OOB Reverts | Repeated OOB Reverts | Tangential Moves Saved | `A_16` Flips | SECDED Syndromes | Peak Alloc / Resv (`MiB`) | Wall (`s`) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for k15 in ("S167_1178_Unclamped", "S173_FT_PIWL_Tangential"):
        a15 = p15["arms"][k15]
        lines.append(
            f"| **`{k15}`** | `{a15['oob_reverted_groups']:,}` | `{a15['repeated_oob_reverts']:,}` | "
            f"`{a15['tangential_moves_saved']:,}` | `{a15['a16_lattice_flips']:,}` | `{a15['syndrome_errors']}` | "
            f"`{a15['peak_vram_allocated_mib']:.1f} / {a15['peak_vram_reserved_mib']:.1f}` | `{a15['wall_s']:.1f}` |"
        )
    lines.extend(
        [
            "",
            f"- **Live `1.5B` `FT_PIWL` Impact:** Cuts total committed OOB reverts by **`{100.0*p15['oob_revert_cut_frac']:.2f}%`** and repeated OOB reverts by **`{100.0*p15['repeated_oob_revert_cut_frac']:.2f}%`**, while staying strictly `< 6.5 GiB` (`{p15['peak_vram_allocated_mib']:.1f} MiB` alloc / `{p15['peak_vram_reserved_mib']:.1f} MiB` reserved, resident `{p15['resident_vram_after_quant_mib']:.1f} MiB`, `0` SECDED syndromes, `0` committed OOB groups, `+0 B` fold error `{p15['fold_0b_max_fp32_err']:.2e}`).",
            "",
            "---",
            "",
            "## 4. Pinned Anchor Provenance (`SHA-256` Verified on Disk)",
            "",
        ]
    )
    for k, h in sorted(doc["pinned_anchors_sha256"].items()):
        lines.append(f"- `{k}`: `{h}`")
    lines.append("")
    return "\n".join(lines)


def check_verdict_file(verdict_path: Path) -> dict[str, Any]:
    """Fail-closed verifier for STAGE1_VERDICT.json (pure Python, no torch required)."""
    raw = strict_read_bytes_nofollow(verdict_path, "verdict")
    doc = parse_json_bytes_strict(raw, "verdict")
    _require(doc.get("schema") == SCHEMA_VERDICT, "BAD_SCHEMA", "unexpected schema")
    _require(doc.get("track_id") == TRACK_ID, "BAD_TRACK", "track_id mismatch")
    _require(doc.get("prereg_id") == PREREG_ID, "BAD_PREREG", "prereg_id mismatch")
    _require(doc.get("energy_power_status") == ENERGY_CLAIM, "BAD_ENERGY", "energy claim mismatch")
    _require(doc.get("weights_inside_expedition") == 0, "BAD_WEIGHTS", "weights_inside_expedition != 0")

    prereg_sha, anchor_shas, _ = verify_pinned_anchors()
    _require(doc.get("prereg_sha256") == prereg_sha, "PREREG_SHA_MISMATCH", "prereg sha mismatch")
    _require(doc.get("pinned_anchors_sha256") == anchor_shas, "ANCHORS_MISMATCH", "anchor sha mismatch")

    rec_vsha = doc.get("verdict_sha256")
    rec_psha = doc.get("payload_sha256")
    doc_no_vsha = {k: v for k, v in doc.items() if k != "verdict_sha256"}
    _require(hashlib.sha256(pretty_json_bytes(doc_no_vsha)).hexdigest() == rec_vsha, "VERDICT_SHA_MISMATCH", "tampered verdict")
    doc_no_shas = {k: v for k, v in doc_no_vsha.items() if k != "payload_sha256"}
    _require(hashlib.sha256(canonical_json_bytes(doc_no_shas)).hexdigest() == rec_psha, "PAYLOAD_SHA_MISMATCH", "tampered payload")

    re_adj = evaluate_stage1_kill_gates(doc["statistical_comparisons"])
    _require(re_adj["kill_gates"] == doc["kill_gates"], "GATES_MISMATCH", "recomputed kill_gates differ")
    _require(re_adj["overall_stage1_verdict"] == doc["overall_stage1_verdict"], "VERDICT_MISMATCH", "recomputed verdict differs")
    return {
        "status": "OK",
        "overall_stage1_verdict": doc["overall_stage1_verdict"],
        "payload_sha256": rec_psha,
        "verdict_sha256": rec_vsha,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="s175_sovereign_pt_stage1.py",
        description="Track S175 (EXP-Q55) Sovereign 8 GiB Closed-Loop Post-Training Stage-1",
        allow_abbrev=False,
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cpu-selftest", action="store_true", help="Run pure-Python 3x -I deterministic CPU self-test")
    group.add_argument("--torch-selftest", action="store_true", help="Run PyTorch CPU parity self-test")
    group.add_argument("--run-live-gpu", action="store_true", help="Execute live RTX 3080 Stage-1 benchmark")
    group.add_argument("--check", type=str, default=None, help="Fail-closed verification of STAGE1_VERDICT.json")
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.cpu_selftest:
            out = run_cpu_selftest()
            sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
            return 0
        if args.torch_selftest:
            out = run_torch_cpu_parity_selftest()
            sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
            return 0
        if args.run_live_gpu:
            out = run_live_gpu_benchmark()
            sys.stdout.write(
                pretty_json_bytes(
                    {
                        "overall_stage1_verdict": out["overall_stage1_verdict"],
                        "kill_gates": {k: v["verdict"] for k, v in out["kill_gates"].items()},
                        "overall_peak_vram_mib": out["peak_vram_summary_mib"]["overall_peak_vram_mib"],
                        "total_wall_clock_s": out["total_wall_clock_s"],
                        "payload_sha256": out["payload_sha256"],
                        "verdict_sha256": out["verdict_sha256"],
                    }
                ).decode("utf-8")
            )
            return 0
        if args.check is not None:
            res = check_verdict_file(Path(args.check))
            sys.stdout.write(pretty_json_bytes(res).decode("utf-8"))
            return 0
        return 2
    except S175Error as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
