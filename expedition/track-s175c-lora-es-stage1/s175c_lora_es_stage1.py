#!/usr/bin/env python3
"""Track S175c (`EXP-Q55c`, `PREREG-W22-LORA-ES`) — Zero-Backprop Subspace-Locked
Continuous FP32 LoRA-ES on Frozen SiliQuant A_16 + Track S172 Laminar 12/24L Targeting
+ Track S173 FT_PIWL Single-Shot Merge on Live RTX 3080 (`sm_86`).

Directly resolves BOTH halves of the exact CS-06 obstruction
`eta_Voronoi(r_pack=1.0) > eta_diff(P=8)` discovered in Track S175b (`EXP-Q55b`):
  1. Frozen `Qwen2.5-0.5B-Siliquant-A16` (`3.0 bpw`, `R^2 <= 651`, `[16,11,4]` SECDED,
     `+0 B` reciprocal RMSNorm/linear fold) stays immutable in VRAM during ES steps
     (`0` per-step Voronoi quantization deadzone, `0` backprop activations).
  2. Tiny continuous FP32 symmetric zero-residual orthonormal-base `LoRA` adapters
     (`r = 4` on `q_proj, k_proj, v_proj, o_proj`):
       `Delta_W = (1 / sqrt(2r)) * (dB (A0 + dA) + B0 dA)`
     with exact `0.0` initial delta (`dA = 0, dB = 0`), balanced first-order weight-space
     sensitivity on BOTH `(A, B)` from iteration 0 (`RMS = sigma_eval * m_l`), and
     `583x–1,165x` lower ES dimension (`d_L1 = 540,672`, `d_L2 = 270,336` vs `3.15e8`).
  3. Matched-budget (`<= 128` evals/seed, `7` pinned S175 seeds `[1751..1757]`) antithetic
     `LoRA-ES` optimizing the exact self-KL-guarded `MaxRL` verifier/NLL objective on the
     disjoint 16-item Countdown train split (`0` test/WT2 touch during train or Phase-0 cal).
  4. Post-ES single-shot merge of the learned `L2` continuous `LoRA` delta back into pure
     `SiliQuant A_16` via Track S173 `FT_PIWL` tangential anti-windup (`+0 B` adapter,
     `0` SECDED syndromes, `0` committed OOB groups).

Governance & Stage-1 Discipline:
  - Locked preregistration `PREREG_W22_LORA_ES.json` verified by SHA-256 before GPU run.
  - Real cached local weights ONLY (`WEIGHTS=0` inside `expedition/`).
  - Energy disclosure: `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero watt/joule claims).
  - Zero bare asserts; strictly seeded RNG; `< 6.5 GiB` VRAM; `<= 10 min` cap; idle `< 50 MiB`.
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

PREREG_PATH = TRACK_DIR / "PREREG_W22_LORA_ES.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

QWEN05B_DIR = (
    HF_HUB_CACHE
    / "models--Qwen--Qwen2.5-0.5B"
    / "snapshots"
    / "060db6499f32faf8b98477b0a26969ef7d8b9987"
)
WIKITEXT2_TEST_PQ = (
    HF_HUB_CACHE
    / "datasets--Salesforce--wikitext"
    / "snapshots"
    / "b08601e04326c79dfdd32d625aee71d232d685c3"
    / "wikitext-2-raw-v1"
    / "test-00000-of-00001.parquet"
)

SCHEMA_VERDICT = "aletheia.s175c.stage1_lora_es_verdict.v1"
SCHEMA_SELFTEST = "aletheia.s175c.cpu_selftest.v1"
TRACK_ID = "TRACK-S175C"
PREREG_ID = "PREREG-W22-LORA-ES"
QUEUE_ID = "EXP-Q55c"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

# Locked hyperparameters (verbatim match with PREREG_W22_LORA_ES.json & Track S175/S175b splits)
SEEDS_05B = (1751, 1752, 1753, 1754, 1755, 1756, 1757)
TRAIN_SPLIT_SEED = 175001
TEST_SPLIT_SEED = 175002
WT2_CHUNK_SEED = 175003
CAL_SPLIT_SEED = 175004
CAL_ES_SEED = 175099
BOOTSTRAP_SEED = 175999

N_TRAIN_COUNTDOWN = 16
N_TEST_COUNTDOWN = 128
N_CAL_COUNTDOWN = 32
N_WT2_CHUNKS = 16
WT2_SEQ_LEN = 256

# LoRA-ES subspace & budget constants (strictly <= 128 evals/seed)
LORA_TARGET_SUFFIXES = (
    ".self_attn.q_proj",
    ".self_attn.k_proj",
    ".self_attn.v_proj",
    ".self_attn.o_proj",
)
LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(2.0 * float(LORA_RANK))
N_ITERS_05B = 5
N_PAIRS_05B = 8
MAX_EVALS_PER_SEED = 128
SIGMA_EVAL = 0.004

ETA_GRID = (0.00075, 0.0015, 0.003)
PROMPT_KL_TRUST_CAP = 0.15

MAXRL_BETA_VER = 0.25
MAXRL_BETA_KL = 0.50
PROMPT_KL_TOKENS = 48
PROMPT_KL_TOPK = 16
MAXRL_N_GROUP = 2
MAXRL_TEMP = 0.7
MAXRL_TOP_P = 0.95
MAXRL_MAX_NEW = 12
MAXRL_RATIO_LO = 0.5
MAXRL_RATIO_HI = 2.0

# SiliQuant / Track S167 / Track S173 lattice constants
QUANT_GROUP = 128
QUANT_ROW_CHUNK = 512
A16_B30_BOUND = 651
ALKASHI_Q = 64
EF_CLAMP_MAX = 127
PIWL_SUBFLIP_CAP = 31
VRAM_CAP_MIB = 6656.0
WALL_CAP_S = 600.0
WT2_MAX_REGRESSION_NATS = 0.15
KG_L2_TOL_NATS = 0.005
KG_L3_MIN_RETENTION = 0.50
MAX_FILE_BYTES = 32 * 1024 * 1024

PINNED_ANCHOR_PATHS: dict[str, Path] = {
    "s175_prereg": EXPEDITION_DIR / "track-s175-sovereign-pt-stage1" / "PREREG_W22_SOVEREIGN_PT.json",
    "s175_stage1_verdict": EXPEDITION_DIR / "track-s175-sovereign-pt-stage1" / "STAGE1_VERDICT.json",
    "s175_stage1_report": EXPEDITION_DIR / "track-s175-sovereign-pt-stage1" / "STAGE1_REPORT.md",
    "s175_bench_script": EXPEDITION_DIR / "track-s175-sovereign-pt-stage1" / "s175_sovereign_pt_stage1.py",
    "s175b_prereg": EXPEDITION_DIR / "track-s175b-eggroll-es-stage1" / "PREREG_W22_EGGROLL_ES.json",
    "s175b_stage1_verdict": EXPEDITION_DIR / "track-s175b-eggroll-es-stage1" / "STAGE1_VERDICT.json",
    "s175b_stage1_report": EXPEDITION_DIR / "track-s175b-eggroll-es-stage1" / "STAGE1_REPORT.md",
    "s175b_bench_script": EXPEDITION_DIR / "track-s175b-eggroll-es-stage1" / "s175b_eggroll_es_stage1.py",
    "s172_exp_q63a_results": EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "exp_q63a_results.json",
    "s172_stage1_verdict": EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "STAGE1_VERDICT.json",
    "s173_plc_flow_stage1": EXPEDITION_DIR / "track-s173-plc-flow-stage1" / "s173_plc_flow_stage1.py",
    "s173_stage1_verdict": EXPEDITION_DIR / "track-s173-plc-flow-stage1" / "STAGE1_VERDICT.json",
    "dossier_es_scale": EXPEDITION_DIR / "scratch" / "wave22" / "portal_arxiv_2509_24372" / "DOSSIER_ES_SCALE.md",
}

COUNTDOWN_HEADER = (
    "Reach the target using each number at most once with +, -, *.\n"
    "Numbers: [3, 5, 2], Target: 13 -> 3 * 5 - 2\n"
    "Numbers: [4, 6, 3], Target: 30 -> (4 + 6) * 3\n"
    "Numbers: [9, 2, 7], Target: 11 -> 9 * 2 - 7\n"
)


class S175cError(ValueError):
    """Fail-closed typed error for Track S175c Stage-1 verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S175cError(code, message)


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
        raise S175cError("SYMLINK_OR_DIR_ERROR", f"{label}: {exc}") from exc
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
    except S175cError:
        raise
    except OSError as exc:
        raise S175cError("READ_ERROR", f"{label}: {exc}") from exc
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
            raise S175cError("STAT_ERROR", f"{label}: {exc}") from exc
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
        raise S175cError("INVALID_UTF8", f"{label}: {exc}") from exc

    def _reject_const(tok: str) -> Any:
        raise S175cError("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S175cError:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S175cError("JSON_SYNTAX", f"{label}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def sha256_file_nofollow(path_obj: Path, label: str) -> str:
    return hashlib.sha256(strict_read_bytes_nofollow(path_obj, label)).hexdigest()


def verify_pinned_anchors() -> tuple[str, dict[str, str], dict[str, Any]]:
    """Verify locked PREREG_W22_LORA_ES.json and all 13 pinned anchor SHA-256s."""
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


def load_pinned_prior_references() -> dict[str, Any]:
    """Load exact pinned A0_Base, S175 A4, and S175b E3 per-seed references."""
    raw_175 = strict_read_bytes_nofollow(PINNED_ANCHOR_PATHS["s175_stage1_verdict"], "s175_stage1_verdict")
    doc_175 = parse_json_bytes_strict(raw_175, "s175_stage1_verdict")
    raw_175b = strict_read_bytes_nofollow(PINNED_ANCHOR_PATHS["s175b_stage1_verdict"], "s175b_stage1_verdict")
    doc_175b = parse_json_bytes_strict(raw_175b, "s175b_stage1_verdict")

    a0 = doc_175["a0_base_3bpw_a16"]
    a4_sum = doc_175["qwen05b_arm_summaries"]["A4_Unified_Laminar"]
    e3_sum = doc_175b["qwen05b_arm_summaries"]["E3_Eggroll_Laminar_FTPIWL"]
    e3_runs = doc_175b["qwen05b_seed_runs"]["E3_Eggroll_Laminar_FTPIWL"]
    _require(len(e3_runs) == len(SEEDS_05B), "BAD_S175B_SEEDS", "expected 7 S175b seeds")
    seeds_got = tuple(int(r["seed"]) for r in e3_runs)
    _require(seeds_got == SEEDS_05B, "S175B_SEED_MISMATCH", f"{seeds_got} != {SEEDS_05B}")

    return {
        "a0_base": {
            "test_verified_gt_nll": float(a0["test_verified_gt_nll"]),
            "test_exact_pass_rate": float(a0["test_exact_pass_rate"]),
            "test_verifier_reward": float(a0["test_verifier_reward"]),
            "wt2_test_nll": float(a0["wt2_test_nll"]),
            "wt2_test_ppl": float(a0["wt2_test_ppl"]),
        },
        "s175_a4_full_es": {
            "mean_test_verified_gt_nll": float(a4_sum["mean_test_verified_gt_nll"]),
            "mean_test_exact_pass_rate": float(a4_sum["mean_test_exact_pass_rate"]),
            "mean_wt2_test_nll": float(a4_sum["mean_wt2_test_nll"]),
            "mean_wt2_test_ppl": float(a4_sum["mean_wt2_test_ppl"]),
            "total_wall_s": float(a4_sum["total_wall_s"]),
        },
        "s175b_e3_eggroll_laminar": {
            "mean_test_verified_gt_nll": float(e3_sum["mean_test_verified_gt_nll"]),
            "mean_test_exact_pass_rate": float(e3_sum["mean_test_exact_pass_rate"]),
            "mean_test_verifier_reward": float(e3_sum["mean_test_verifier_reward"]),
            "mean_wt2_test_nll": float(e3_sum["mean_wt2_test_nll"]),
            "mean_wt2_test_ppl": float(e3_sum["mean_wt2_test_ppl"]),
            "total_oob_reverted_groups": int(e3_sum["total_oob_reverted_groups"]),
            "total_a16_lattice_flips": int(e3_sum["total_a16_lattice_flips"]),
            "total_wall_s": float(e3_sum["total_wall_s"]),
            "seed_gt_nlls": [float(r["test_verified_gt_nll"]) for r in e3_runs],
            "seed_wt2_nlls": [float(r["wt2_test_nll"]) for r in e3_runs],
        },
    }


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


def build_a16_boundary_group128_b30() -> list[int]:
    y = [2] * QUANT_GROUP
    for i in range(4):
        y[i] = 3
    for idx in range(16, 34, 2):
        y[idx] = 4
    _require(sum(v * v for v in y) <= A16_B30_BOUND and verify_a16_group128_int(y) == 0, "BAD_INIT", "invalid boundary")
    return y


# =============================================================================
# Pure-Python Symmetric Zero-Residual LoRA-ES Algebraic & Variance Operators
# =============================================================================


def _gram_schmidt_rows_py(rows: list[list[float]], scale_norm: float) -> list[list[float]]:
    """Orthonormalize rows in pure Python and scale each row to Euclidean norm `scale_norm`."""
    basis: list[list[float]] = []
    for raw in rows:
        v = list(raw)
        for b in basis:
            dot = sum(vi * bi for vi, bi in zip(v, b))
            v = [vi - dot * bi for vi, bi in zip(v, b)]
        nrm = math.sqrt(sum(vi * vi for vi in v))
        _require(nrm > 1e-12, "SINGULAR_BASIS", "linearly dependent LoRA basis vector")
        basis.append([vi / nrm for vi in v])
    return [[vi * scale_norm for vi in b] for b in basis]


def verify_lora_es_subspace_identities_py(
    m: int = 8, k: int = 12, r: int = LORA_RANK, sigma: float = SIGMA_EVAL, n_samples: int = 400
) -> dict[str, Any]:
    """Verify exact zero-residual LoRA-ES algebraic, antithetic, and variance identities."""
    _require(m >= r >= 1 and k >= r >= 1 and sigma > 0.0 and n_samples >= 50, "BAD_LORA_ARGS", "invalid LoRA dims")
    rng = random.Random(175911)
    s_lora = 1.0 / math.sqrt(2.0 * float(r))

    # Build A0 [r, k] with A0 A0^T = k I_r and B0 [m, r] with B0^T B0 = m I_r
    a0 = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)], math.sqrt(float(k)))
    b0_t = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(r)], math.sqrt(float(m)))
    b0 = [[b0_t[c][i] for c in range(r)] for i in range(m)]

    # 1) Verify exact algebraic identity: dB (A0 + dA) + B0 dA == (B0 + dB)(A0 + dA) - B0 A0
    da = [[rng.gauss(0.0, 0.05) for _ in range(k)] for _ in range(r)]
    db = [[rng.gauss(0.0, 0.05) for _ in range(r)] for _ in range(m)]
    x = [rng.gauss(0.0, 1.0) for _ in range(k)]

    def _matvec_delta(da_m: list[list[float]], db_m: list[list[float]], vec_x: list[float]) -> list[float]:
        # Fused rank-2r form: B_cat @ (A_cat @ x) where A_cat = [A0+dA; dA], B_cat = [dB, B0]
        ax_tot = [sum((a0[a][j] + da_m[a][j]) * vec_x[j] for j in range(k)) for a in range(r)]
        ax_da = [sum(da_m[a][j] * vec_x[j] for j in range(k)) for a in range(r)]
        return [
            s_lora * (sum(db_m[i][a] * ax_tot[a] for a in range(r)) + sum(b0[i][a] * ax_da[a] for a in range(r)))
            for i in range(m)
        ]

    # Exact zero at dA=0, dB=0
    zero_y = _matvec_delta([[0.0] * k for _ in range(r)], [[0.0] * r for _ in range(m)], x)
    zero_err = max(abs(v) for v in zero_y)

    # Dense comparison: s * ((B0 + dB)(A0 + dA) - B0 A0) x
    y_fast = _matvec_delta(da, db, x)
    y_dense: list[float] = []
    for i in range(m):
        acc = 0.0
        for j in range(k):
            w_full = sum((b0[i][a] + db[i][a]) * (a0[a][j] + da[a][j]) for a in range(r))
            w_base = sum(b0[i][a] * a0[a][j] for a in range(r))
            acc += s_lora * (w_full - w_base) * x[j]
        y_dense.append(acc)
    alg_err = max(abs(a - b) for a, b in zip(y_fast, y_dense))

    # 2) Verify antithetic cancellation of quadratic cross term + exact entrywise RMS = sigma
    lin_ms_sum = 0.0
    quad_ms_sum = 0.0
    anti_quad_err = 0.0
    for _ in range(n_samples):
        ea = [[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)]
        eb = [[rng.gauss(0.0, 1.0) for _ in range(r)] for _ in range(m)]
        # First-order linear term: s * sigma * (eb A0 + B0 ea)
        lin_sq = 0.0
        quad_sq = 0.0
        for i in range(m):
            for j in range(k):
                lin_ij = s_lora * sigma * (
                    sum(eb[i][a] * a0[a][j] for a in range(r)) + sum(b0[i][a] * ea[a][j] for a in range(r))
                )
                quad_ij = s_lora * (sigma * sigma) * sum(eb[i][a] * ea[a][j] for a in range(r))
                dw_pos = lin_ij + quad_ij
                dw_neg = -lin_ij + quad_ij
                err_anti = abs(0.5 * (dw_pos - dw_neg) - lin_ij)
                if err_anti > anti_quad_err:
                    anti_quad_err = err_anti
                lin_sq += lin_ij * lin_ij
                quad_sq += quad_ij * quad_ij
        lin_ms_sum += lin_sq / float(m * k)
        quad_ms_sum += quad_sq / float(m * k)

    emp_rms = math.sqrt(lin_ms_sum / float(n_samples))
    quad_rms = math.sqrt(quad_ms_sum / float(n_samples))
    quad_ratio = quad_rms / max(emp_rms, 1e-18)

    _require(zero_err == 0.0, "LORA_ZERO_INIT_FAIL", f"zero_err={zero_err}")
    _require(alg_err < 1e-12, "LORA_ALG_PARITY_FAIL", f"alg_err={alg_err}")
    _require(anti_quad_err < 1e-14, "LORA_ANTI_QUAD_FAIL", f"anti_quad_err={anti_quad_err}")
    _require(abs(emp_rms / sigma - 1.0) < 0.08, "LORA_RMS_FAIL", f"emp_rms={emp_rms} vs sigma={sigma}")
    _require(quad_ratio < 0.01, "LORA_QUAD_RATIO_FAIL", f"quad_ratio={quad_ratio}")

    return {
        "m": m,
        "k": k,
        "rank_r": r,
        "sigma": sigma,
        "zero_init_max_err": zero_err,
        "fused_vs_dense_max_err": alg_err,
        "antithetic_quad_cancel_err": anti_quad_err,
        "empirical_rms_over_sigma": round(emp_rms / sigma, 4),
        "quadratic_to_linear_rms_ratio": round(quad_ratio, 6),
    }


def compute_maxrl_verifier_signal_py(
    rewards: Sequence[float],
    mean_logp_cur: Sequence[float],
    mean_logp_ref: Sequence[float],
    n_group: int,
    ratio_lo: float = MAXRL_RATIO_LO,
    ratio_hi: float = MAXRL_RATIO_HI,
) -> float:
    """Group-centered clipped verifier-weighted MaxRL importance signal (zero wrong-rollout imitation)."""
    n = len(rewards)
    _require(n >= n_group and n % n_group == 0, "BAD_MAXRL_N", f"n={n} not divisible by n_group={n_group}")
    _require(len(mean_logp_cur) == n and len(mean_logp_ref) == n, "BAD_MAXRL_LEN", "length mismatch")
    _require(0.0 < ratio_lo < 1.0 < ratio_hi, "BAD_CLIP_BOUNDS", "invalid ratio clip bounds")
    tot = 0.0
    for g0 in range(0, n, n_group):
        grp_r = rewards[g0 : g0 + n_group]
        mean_r = sum(grp_r) / float(n_group)
        for j in range(g0, g0 + n_group):
            adv = float(rewards[j]) - mean_r
            diff = max(-20.0, min(20.0, float(mean_logp_cur[j]) - float(mean_logp_ref[j])))
            ratio = max(ratio_lo, min(ratio_hi, math.exp(diff)))
            tot += adv * ratio
    return tot / float(n)


def _log_softmax_py(vals: Sequence[float]) -> list[float]:
    m = max(vals)
    exps = [math.exp(x - m) for x in vals]
    z = math.log(sum(exps)) + m
    return [x - z for x in vals]


def kl_div_17_py(log_p_17: Sequence[float], log_q_17: Sequence[float]) -> float:
    _require(len(log_p_17) == 17 and len(log_q_17) == 17, "BAD_17_LEN", "17-bucket vector required")
    lp = _log_softmax_py(log_p_17)
    lq = _log_softmax_py(log_q_17)
    return max(0.0, sum(math.exp(a) * (a - b) for a, b in zip(lp, lq)))


# =============================================================================
# Track S172 Laminar step_norm_rel Layer Allocation (Loaded from Pinned JSON)
# =============================================================================


def load_laminar_layer_weights_from_s172(
    active_count: int = 12,
) -> tuple[list[float], list[int], list[int], list[float]]:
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
# Verifiable Pure-Python Countdown Benchmark & Exact Statistical Tests
# =============================================================================


def build_countdown_split_with_gt(
    n_items: int, seed: int, exclude_keys: set[tuple[tuple[int, ...], int]]
) -> list[tuple[list[int], int, str]]:
    """Deterministic verifiable Countdown split (exact Track S175/S175b bit-identical generator)."""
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
    """Strict non-differentiable AST verifier for Countdown expressions (exact S167/S175/S175b semantics)."""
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
    return {
        "n_items": n,
        "n_boot": n_boot,
        "seed": seed,
        "mean_diff": mean_d,
        "ci95_lo": ci_lo,
        "ci95_hi": ci_hi,
        "p_perm_2sided": p_perm,
        "ci95_strictly_positive": ci_lo > 0.0,
        "ci95_strictly_negative": ci_hi < 0.0,
    }


def evaluate_stage1_kill_gates(metrics: dict[str, Any]) -> dict[str, Any]:
    """Strictly programmatic Law-4 adjudication of KG-L1, KG-L2, and KG-L3."""
    tot_syn = int(metrics["total_secded_syndromes"])
    tot_oob = int(metrics["total_committed_oob_groups"])
    peak_vram_all = float(metrics["peak_vram_all_mib"])
    wt2_delta_l2 = float(metrics["l2_vs_a0_wt2_nll_delta"])
    wt2_delta_merged = float(metrics["l2_merged_vs_a0_wt2_nll_delta"])

    vram_ok = peak_vram_all < VRAM_CAP_MIB
    secded_ok = (tot_syn == 0) and (tot_oob == 0)
    l2_wt2_ok = wt2_delta_l2 <= WT2_MAX_REGRESSION_NATS
    merged_wt2_ok = wt2_delta_merged <= WT2_MAX_REGRESSION_NATS

    k1 = metrics["kg_l1_l2_vs_a0_nll_reduction"]
    l2_nll_gain = float(k1["mean_reduction"])
    l2_beats_a0 = (
        l2_nll_gain > 0.0
        and int(k1["seeds_beating_a0"]) >= 5
        and bool(k1["item_boot"]["ci95_strictly_positive"])
    )
    kg_l1_pass = vram_ok and secded_ok and l2_wt2_ok and l2_beats_a0

    k2 = metrics["kg_l2_l2_vs_l1_uniform"]
    l2_nll_ok = float(k2["nll_reduction_l1_minus_l2"]) >= -KG_L2_TOL_NATS
    l2_wt2_match_ok = float(k2["wt2_reduction_l1_minus_l2"]) >= -KG_L2_TOL_NATS
    l2_train_wall_ok = float(k2["l2_total_wall_train_s"]) < float(k2["l1_total_wall_train_s"])
    l2_wall_ok = float(k2["l2_total_wall_unmerged_s"]) < float(k2["l1_total_wall_s"])
    kg_l2_pass = vram_ok and secded_ok and l2_nll_ok and l2_wt2_match_ok and l2_train_wall_ok and l2_wall_ok

    k3 = metrics["kg_l3_merged_ftpiwl_retention"]
    merged_nll_gain = float(k3["merged_vs_a0_mean_nll_reduction"])
    retention_frac = float(k3["retention_fraction"])
    retention_ok = (l2_nll_gain > 0.0) and (merged_nll_gain > 0.0) and (retention_frac >= KG_L3_MIN_RETENTION)
    kg_l3_pass = vram_ok and secded_ok and merged_wt2_ok and retention_ok

    gates = {
        "KG-L1": {
            "verdict": "PASS" if kg_l1_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_and_oob": secded_ok,
            "wt2_noncollapse_ok": l2_wt2_ok,
            "l2_nll_beats_a0_5of7_and_ci": l2_beats_a0,
        },
        "KG-L2": {
            "verdict": "PASS" if kg_l2_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_and_oob": secded_ok,
            "l2_matches_or_beats_l1_nll": l2_nll_ok,
            "l2_strictly_beats_l1_nll": float(k2["nll_reduction_l1_minus_l2"]) > 0.0,
            "l2_matches_or_beats_l1_wt2": l2_wt2_match_ok,
            "l2_train_wall_lt_l1": l2_train_wall_ok,
            "l2_unmerged_wall_lt_l1": l2_wall_ok,
        },
        "KG-L3": {
            "verdict": "PASS" if kg_l3_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_and_oob": secded_ok,
            "merged_wt2_noncollapse_ok": merged_wt2_ok,
            "l2_positive_gain_over_a0": l2_nll_gain > 0.0,
            "retention_ge_50pct": retention_ok,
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
    refs = load_pinned_prior_references()

    # 1) Pure-Q FT_PIWL boundary & A_16 Voronoi packing-radius witness
    y0 = build_a16_boundary_group128_b30()
    y_sub, ef_sub, hit_sub, rev_sub = step_ef_ft_piwl_tangential_q(
        y0, [0] * QUANT_GROUP, [16] + [0] * (QUANT_GROUP - 1), A16_B30_BOUND
    )
    _require(y_sub == y0 and ef_sub[0] == 16 and not hit_sub and not rev_sub, "VORONOI_SUB_FAIL", "sub-threshold flip")

    y_p, ef_p = list(y0), [0] * QUANT_GROUP
    for _ in range(6):
        delta_obl = [28 if j < 16 else (-28 if 16 <= j < 32 else 0) for j in range(QUANT_GROUP)]
        y_p, ef_p, _, _ = step_ef_ft_piwl_tangential_q(y_p, ef_p, delta_obl, A16_B30_BOUND)
    _require(y_p != y0 and verify_a16_group128_int(y_p) == 0, "PIWL_OBL_FAIL", "PIWL tangential move failed")

    # 2) Symmetric zero-residual LoRA-ES algebraic & variance identities
    lora_id = verify_lora_es_subspace_identities_py(m=8, k=12, r=LORA_RANK, sigma=SIGMA_EVAL, n_samples=400)

    # 3) Exact parameter counts matching preregistration
    d_per_layer = LORA_RANK * ((896 + 896) + (128 + 896) + (128 + 896) + (896 + 896))
    d_uniform = 24 * d_per_layer
    d_laminar = 12 * d_per_layer
    _require(
        d_uniform == prereg["lora_es_protocol_05b"]["d_lora_uniform_24L"]
        and d_laminar == prereg["lora_es_protocol_05b"]["d_lora_laminar_12L"],
        "D_LORA_MISMATCH",
        f"uniform={d_uniform} laminar={d_laminar}",
    )

    # 4) MaxRL verifier-weighted clipped ratio + KL-17 self-anchor checks
    sig_zero = compute_maxrl_verifier_signal_py([1.0, 0.2], [-1.0, -1.0], [-1.0, -1.0], n_group=2)
    sig_pos = compute_maxrl_verifier_signal_py([1.0, 0.2], [-0.5, -1.0], [-1.0, -1.0], n_group=2)
    sig_neg = compute_maxrl_verifier_signal_py([1.0, 0.2], [-1.5, -1.0], [-1.0, -1.0], n_group=2)
    sig_clip = compute_maxrl_verifier_signal_py([1.0, 0.0], [10.0, -1.0], [-1.0, -1.0], n_group=2)
    _require(abs(sig_zero) < 1e-12 and sig_pos > 0.0 and sig_neg < 0.0, "MAXRL_SIGN_FAIL", "MaxRL sign check")
    _require(abs(sig_clip - (0.5 * 2.0 - 0.5 * 1.0) / 2.0) < 1e-12, "MAXRL_CLIP_FAIL", "MaxRL clip check")

    lp_a = _log_softmax_py([2.0, 0.0] + [-2.0] * 15)
    lp_b = _log_softmax_py([0.0, 2.0] + [-2.0] * 15)
    _require(kl_div_17_py(lp_a, lp_a) < 1e-12 and kl_div_17_py(lp_a, lp_b) > 0.5, "KL17_CHECK_FAIL", "KL17 failed")

    # 5) Track S172 laminar weights parity
    lam_w, act_layers, _frz, _snr = load_laminar_layer_weights_from_s172(active_count=12)
    exp_act = prereg["lora_es_protocol_05b"]["laminar_allocation_config"]["active_layers_top12_by_step_norm_rel"]
    _require(act_layers == exp_act, "LAMINAR_MISMATCH", f"{act_layers} != {exp_act}")
    _require(abs(sum(lam_w[i] for i in act_layers) / 12.0 - 1.0) < 1e-12, "LAMINAR_NORM", "mean active != 1")

    # 6) 4-way strictly disjoint Countdown splits (demos, train, test, cal)
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = build_countdown_split_with_gt(N_TRAIN_COUNTDOWN, TRAIN_SPLIT_SEED, demo_keys)
    train_keys = {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = build_countdown_split_with_gt(N_TEST_COUNTDOWN, TEST_SPLIT_SEED, demo_keys | train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    cal_ds = build_countdown_split_with_gt(N_CAL_COUNTDOWN, CAL_SPLIT_SEED, demo_keys | train_keys | test_keys)
    cal_keys = {(tuple(sorted(n)), t) for n, t, _ in cal_ds}
    _require(len(train_keys & test_keys) == 0, "OVERLAP_TR_TE", "train/test overlap")
    _require(len(cal_keys & (demo_keys | train_keys | test_keys)) == 0, "OVERLAP_CAL", "cal overlap")

    # 7) Programmatic kill-gate falsification AND pass branches
    synth_fail = evaluate_stage1_kill_gates(
        {
            "total_secded_syndromes": 0,
            "total_committed_oob_groups": 0,
            "peak_vram_all_mib": 3200.0,
            "l2_vs_a0_wt2_nll_delta": 0.20,
            "l2_merged_vs_a0_wt2_nll_delta": 0.20,
            "kg_l1_l2_vs_a0_nll_reduction": {
                "mean_reduction": -0.01,
                "seeds_beating_a0": 2,
                "item_boot": {"ci95_strictly_positive": False},
            },
            "kg_l2_l2_vs_l1_uniform": {
                "nll_reduction_l1_minus_l2": -0.02,
                "wt2_reduction_l1_minus_l2": -0.02,
                "l2_total_wall_train_s": 120.0,
                "l1_total_wall_train_s": 100.0,
                "l2_total_wall_unmerged_s": 150.0,
                "l1_total_wall_s": 130.0,
            },
            "kg_l3_merged_ftpiwl_retention": {
                "merged_vs_a0_mean_nll_reduction": -0.02,
                "retention_fraction": 0.0,
            },
        }
    )
    _require(synth_fail["overall_stage1_verdict"] == "KILL_FALSIFIED", "GATE_FALSIFY_FAIL", "expected KILL_FALSIFIED")

    synth_pass = evaluate_stage1_kill_gates(
        {
            "total_secded_syndromes": 0,
            "total_committed_oob_groups": 0,
            "peak_vram_all_mib": 3200.0,
            "l2_vs_a0_wt2_nll_delta": 0.04,
            "l2_merged_vs_a0_wt2_nll_delta": 0.05,
            "kg_l1_l2_vs_a0_nll_reduction": {
                "mean_reduction": 0.03,
                "seeds_beating_a0": 6,
                "item_boot": {"ci95_strictly_positive": True},
            },
            "kg_l2_l2_vs_l1_uniform": {
                "nll_reduction_l1_minus_l2": 0.002,
                "wt2_reduction_l1_minus_l2": 0.01,
                "l2_total_wall_train_s": 70.0,
                "l1_total_wall_train_s": 100.0,
                "l2_total_wall_unmerged_s": 100.0,
                "l1_total_wall_s": 130.0,
            },
            "kg_l3_merged_ftpiwl_retention": {
                "merged_vs_a0_mean_nll_reduction": 0.02,
                "retention_fraction": 0.667,
            },
        }
    )
    _require(synth_pass["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2", "GATE_PASS_FAIL", "expected PROMOTE_TO_STAGE2")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": prereg_sha,
        "pinned_anchors_sha256": anchor_shas,
        "pinned_s175_a0_gt_nll": round(refs["a0_base"]["test_verified_gt_nll"], 6),
        "pinned_s175b_e3_gt_nll": round(refs["s175b_e3_eggroll_laminar"]["mean_test_verified_gt_nll"], 6),
        "d_lora_uniform_24L": d_uniform,
        "d_lora_laminar_12L": d_laminar,
        "voronoi_subthreshold_preserved": True,
        "piwl_tangential_moved_zero_secded": True,
        "lora_es_subspace_identities": lora_id,
        "maxrl_verifier_signal_checks": {
            "zero_at_ref": round(sig_zero, 12),
            "pos_on_good_upweight": round(sig_pos, 6),
            "neg_on_good_downweight": round(sig_neg, 6),
            "clip_bounded": round(sig_clip, 6),
        },
        "laminar_active_layers": act_layers,
        "dataset_checks": {
            "n_train": len(train_ds),
            "n_test": len(test_ds),
            "n_cal": len(cal_ds),
            "four_way_zero_overlap": True,
        },
        "falsification_and_pass_branches_verified": True,
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


# =============================================================================
# PyTorch GPU SiliQuant A_16 + Continuous LoRA-ES + FT_PIWL Single-Shot Merge
# =============================================================================


def _query_gpu_vram() -> dict[str, Any]:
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
    vf = vec_i32.to(torch.float64)
    af = anchor_i32.to(torch.float64)
    dot_va = (vf * af).sum(dim=1)
    norm2_a = (af * af).sum(dim=1)
    outward = (dot_va > 0.0) & (norm2_a > 0.0)
    proj = torch.where(outward, dot_va / norm2_a.clamp_min(1.0), torch.zeros_like(dot_va))
    tan = vf - proj.unsqueeze(1) * af
    return torch.round(tan).to(torch.int32)


def _step_ef_update_ft_piwl_torch(
    y_cur_i8: Any,
    ef_res_i8: Any,
    delta_lat_f32: Any,
    r2_bound: float,
    *,
    prev_oob_cpu: Any | None = None,
) -> tuple[Any, Any, dict[str, Any]]:
    """Exact Track S173 FT_PIWL tangential anti-windup A_16^8 commit + quantization diagnostics."""
    _require_torch()
    m_r, k_c = y_cur_i8.shape
    delta_ticks = torch.round(delta_lat_f32 * float(ALKASHI_Q)).to(torch.int32)
    nonzero_ticks = int((delta_ticks != 0).sum().item())
    total_entries = m_r * k_c

    u_fixed = ef_res_i8.to(torch.int32) + delta_ticks
    del delta_ticks
    target_f = y_cur_i8.to(torch.float32) + (u_fixed.to(torch.float32) / float(ALKASHI_Q))
    y_cand, se_cand = _a16_closest_torch(target_f.reshape(-1, 16))
    del target_f
    y_cand_g = y_cand.reshape(-1, QUANT_GROUP)
    del y_cand
    g_norm2 = (y_cand_g ** 2).sum(dim=1)
    oob_m = g_norm2 > (float(r2_bound) + 1e-6)
    first_pass_hits = int(oob_m.sum().item())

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

            y_sel = torch.where(tan_ok.unsqueeze(1), y_tan_i32, y_o)
            real_t = y_tan_i32 - y_o
            raw_res_t = u_tan - real_t * ALKASHI_Q
            ef_tan_ok = _strip_outward_radial_torch(raw_res_t, y_tan_i32).clamp(-PIWL_SUBFLIP_CAP, PIWL_SUBFLIP_CAP)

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
    oob_live = int(
        ((y_new_i8.to(torch.float32).reshape(-1, QUANT_GROUP) ** 2).sum(dim=1) > float(r2_bound) + 1e-6).sum().item()
    )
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
            "ef_nonzero_ticks": nonzero_ticks,
            "total_entries": total_entries,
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
        c_eff = torch.where(
            safe, g_new_bf16.float() / torch.where(safe, g_f, torch.ones_like(g_f)), torch.ones_like(g_f)
        )
        c_eff = c_eff.clamp(0.25, 4.0)
        g_new_bf16 = (g_f * c_eff).to(torch.bfloat16)
        c_eff = torch.where(
            safe, g_new_bf16.float() / torch.where(safe, g_f, torch.ones_like(g_f)), torch.ones_like(g_f)
        )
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


def _layer_id_from_linear_name(name: str) -> int:
    parts = name.split(".")
    _require(len(parts) >= 3 and parts[0] == "model" and parts[1] == "layers", "BAD_LAYER_NAME", name)
    return int(parts[2])


def _is_lora_target_name(name: str) -> bool:
    return any(name.endswith(sfx) for sfx in LORA_TARGET_SUFFIXES)


def _init_lora_orthonormal_bases(
    lora_names: Sequence[str],
    active_lora_indices: Sequence[int],
    shapes_map: dict[str, tuple[int, int]],
    *,
    seed: int,
    rank: int,
    device: Any,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Deterministic orthonormal bases A0 [r, k] (A0 A0^T = k I_r) and B0 [m, r] (B0^T B0 = m I_r)."""
    _require_torch()
    a0_map: dict[str, Any] = {}
    b0_map: dict[str, Any] = {}
    with torch.no_grad():
        for l_idx in active_lora_indices:
            n = lora_names[l_idx]
            m_r, k_c = shapes_map[n]
            gen = torch.Generator(device="cpu")
            gen.manual_seed((seed * 65537 + l_idx * 4099 + 19) & 0x7FFFFFFF)
            ga = torch.randn((k_c, rank), generator=gen, dtype=torch.float32)
            qa, _ = torch.linalg.qr(ga, mode="reduced")  # [k, r]
            gb = torch.randn((m_r, rank), generator=gen, dtype=torch.float32)
            qb, _ = torch.linalg.qr(gb, mode="reduced")  # [m, r]
            a0_map[n] = (qa.T * math.sqrt(float(k_c))).contiguous().to(device=device, dtype=torch.float32)
            b0_map[n] = (qb * math.sqrt(float(m_r))).contiguous().to(device=device, dtype=torch.float32)
    return a0_map, b0_map


def _generate_lora_es_noise(
    lora_names: Sequence[str],
    active_lora_indices: Sequence[int],
    shapes_map: dict[str, tuple[int, int]],
    *,
    iter_seed: int,
    n_pairs: int,
    rank: int,
    device: Any,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Generate antithetic i.i.d. N(0, 1) LoRA perturbation tensors eps_A [P, r, k], eps_B [P, m, r]."""
    _require_torch()
    ea_map: dict[str, Any] = {}
    eb_map: dict[str, Any] = {}
    with torch.no_grad():
        for l_idx in active_lora_indices:
            n = lora_names[l_idx]
            m_r, k_c = shapes_map[n]
            gen = torch.Generator(device=device)
            gen.manual_seed((iter_seed + l_idx * 9973 + 29) & 0x7FFFFFFF)
            ea_map[n] = torch.randn((n_pairs, rank, k_c), generator=gen, device=device, dtype=torch.float32)
            eb_map[n] = torch.randn((n_pairs, m_r, rank), generator=gen, device=device, dtype=torch.float32)
    return ea_map, eb_map


def _build_fused_ab_bf16(
    active_names: Sequence[str],
    a0_map: dict[str, Any],
    b0_map: dict[str, Any],
    da_map: dict[str, Any],
    db_map: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Prepack fused rank-2r BF16 adapter pairs: A_cat_T [k, 2r], B_cat_T [2r, m]."""
    a_cat_t: dict[str, Any] = {}
    b_cat_t: dict[str, Any] = {}
    with torch.no_grad():
        for n in active_names:
            a_tot = a0_map[n] + da_map[n]
            a_cat_t[n] = torch.cat([a_tot, da_map[n]], dim=0).T.contiguous().to(torch.bfloat16)
            b_cat_t[n] = torch.cat([db_map[n], b0_map[n]], dim=1).T.contiguous().to(torch.bfloat16)
    return a_cat_t, b_cat_t


def _build_perturbed_ab_bf16(
    active_names: Sequence[str],
    active_mults: Sequence[float],
    a0_map: dict[str, Any],
    b0_map: dict[str, Any],
    da_map: dict[str, Any],
    db_map: dict[str, Any],
    ea_map: dict[str, Any],
    eb_map: dict[str, Any],
    *,
    p_idx: int,
    sign_val: float,
    sigma_eval: float,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Assemble fused rank-2r BF16 adapters for candidate (dA +/- sigma_l eps_A, dB +/- sigma_l eps_B)."""
    a_cat_t: dict[str, Any] = {}
    b_cat_t: dict[str, Any] = {}
    with torch.no_grad():
        for n, mult in zip(active_names, active_mults):
            sc = sign_val * sigma_eval * mult
            da_p = da_map[n] + sc * ea_map[n][p_idx]
            db_p = db_map[n] + sc * eb_map[n][p_idx]
            a_tot = a0_map[n] + da_p
            a_cat_t[n] = torch.cat([a_tot, da_p], dim=0).T.contiguous().to(torch.bfloat16)
            b_cat_t[n] = torch.cat([db_p, b0_map[n]], dim=1).T.contiguous().to(torch.bfloat16)
    return a_cat_t, b_cat_t


# =============================================================================
# Evaluation, Exact Gathered-LM-Head Fused MaxRL+KL17 Fitness, & Rollouts
# =============================================================================


def _greedy_decode_batched(
    model: Any, input_ids: Any, attention_mask: Any, max_new_tokens: int, batch_size: int = 16
) -> Any:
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
        loss_mask[i, sol_starts[i] - 1 : sol_ends[i] - 1] = 1.0
    return {
        "input_ids": input_ids.to(device),
        "attention_mask": attn_mask.to(device),
        "loss_mask": loss_mask.to(device),
        "sol_starts": sol_starts,
        "sol_ends": sol_ends,
    }


def eval_countdown_gt_nll_items(model: Any, gt_pack: dict[str, Any], batch_size: int = 8) -> tuple[float, list[float]]:
    """Exact S175/S175b evaluation path for guaranteed |d|==0.0 A0_Base parity."""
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
            for bi in range(b1 - b0):
                pos = torch.nonzero(lm[bi] > 0.5, as_tuple=False).squeeze(1)
                logits_sol = out.logits[bi, pos, :].float()
                targets_sol = ids[b0 + bi, pos + 1]
                item_nll = float(F.cross_entropy(logits_sol, targets_sol, reduction="mean").item())
                per_item.append(item_nll)
            del out
    return sum(per_item) / float(len(per_item)), per_item


def _build_fused_train_eval_pack(
    model: Any,
    tokenizer: Any,
    train_ds: Sequence[tuple[list[int], int, str]],
    train_prompt_ids_list: Sequence[list[int]],
    enc_train: dict[str, Any],
    train_gt_pack: dict[str, Any],
    seed: int,
    device: Any,
) -> dict[str, Any]:
    """Build single fused [N_train + N_train*MAXRL_N_GROUP, T_max] pack using exact gathered lm_head."""
    _require_torch()
    pad_id = int(tokenizer.pad_token_id)
    gen_r = _sample_rollouts_seeded(
        model,
        enc_train["input_ids"],
        enc_train["attention_mask"],
        n_group=MAXRL_N_GROUP,
        max_new_tokens=MAXRL_MAX_NEW,
        temperature=MAXRL_TEMP,
        top_p=MAXRL_TOP_P,
        seed=seed * 10007 + 11,
    )
    gen_rows = gen_r.cpu().tolist()
    n_gt = len(train_ds)
    n_roll = len(gen_rows)
    l_comp = len(gen_rows[0])

    rews: list[float] = []
    roll_seqs: list[list[int]] = []
    roll_starts: list[int] = []
    for idx, row in enumerate(gen_rows):
        nums, tgt, _ = train_ds[idx // MAXRL_N_GROUP]
        rv, _ok = verify_countdown_output(tokenizer.decode(row, skip_special_tokens=True), nums, tgt)
        rews.append(float(rv))
        p_ids = train_prompt_ids_list[idx // MAXRL_N_GROUP]
        roll_seqs.append(list(p_ids) + list(row))
        roll_starts.append(len(p_ids))

    gt_ids = train_gt_pack["input_ids"].cpu()
    gt_mask = train_gt_pack["attention_mask"].cpu()
    t_gt = int(gt_ids.shape[1])
    t_roll = max(len(s) for s in roll_seqs)
    t_max = max(t_gt, t_roll)
    n_tot = n_gt + n_roll

    fused_ids = torch.full((n_tot, t_max), pad_id, dtype=torch.long)
    fused_mask = torch.zeros((n_tot, t_max), dtype=torch.long)
    fused_ids[:n_gt, :t_gt] = gt_ids
    fused_mask[:n_gt, :t_gt] = gt_mask
    for i, s in enumerate(roll_seqs):
        L = len(s)
        fused_ids[n_gt + i, :L] = torch.tensor(s, dtype=torch.long)
        fused_mask[n_gt + i, :L] = 1

    sol_b: list[int] = []
    sol_p: list[int] = []
    sol_t: list[int] = []
    sol_w: list[float] = []
    for i in range(n_gt):
        st = train_gt_pack["sol_starts"][i]
        en = train_gt_pack["sol_ends"][i]
        cnt = float(en - st)
        for p in range(st - 1, en - 1):
            sol_b.append(i)
            sol_p.append(p)
            sol_t.append(int(gt_ids[i, p + 1].item()))
            sol_w.append(1.0 / (cnt * float(n_gt)))

    roll_b = torch.arange(n_gt, n_tot, dtype=torch.long).unsqueeze(1).expand(n_roll, l_comp)
    roll_p = torch.zeros((n_roll, l_comp), dtype=torch.long)
    roll_t = torch.zeros((n_roll, l_comp), dtype=torch.long)
    for i in range(n_roll):
        st = roll_starts[i]
        for j in range(l_comp):
            roll_p[i, j] = st - 1 + j
            roll_t[i, j] = roll_seqs[i][st + j]

    n_pkl = min(PROMPT_KL_TOKENS, train_gt_pack["sol_starts"][0] - 1)
    _require(n_pkl >= 16, "SHORT_PROMPT_KL", f"n_pkl={n_pkl}")

    fused_ids_g = fused_ids.to(device)
    fused_mask_g = fused_mask.to(device)
    roll_b_g = roll_b.to(device)
    roll_p_g = roll_p.to(device)
    roll_t_g = roll_t.to(device)

    # Exact gathered lm_head forward pass on A0_Base (identical path to eval_fused_maxrl_fitness_torch)
    with torch.no_grad():
        hs0 = model.model(input_ids=fused_ids_g, attention_mask=fused_mask_g, use_cache=False).last_hidden_state
        h_r0 = hs0[roll_b_g, roll_p_g, :]
        h_p0 = hs0[0, :n_pkl, :]
        del hs0

        logits_r0 = model.lm_head(h_r0).float()
        del h_r0
        nll_r0 = F.cross_entropy(logits_r0.reshape(-1, logits_r0.shape[-1]), roll_t_g.reshape(-1), reduction="none")
        ref_mean_logp = (-nll_r0.reshape(n_roll, l_comp)).mean(dim=1)
        del logits_r0, nll_r0

        logits_p0 = model.lm_head(h_p0).float()
        del h_p0
        log_p0 = F.log_softmax(logits_p0, dim=-1)
        del logits_p0
        tk_vals, tk_ids = log_p0.topk(PROMPT_KL_TOPK, dim=-1)
        p0_tail = (1.0 - tk_vals.exp().sum(dim=-1, keepdim=True)).clamp_min(1e-7)
        log_p0_17 = torch.cat([tk_vals, torch.log(p0_tail)], dim=-1)
        del log_p0, tk_vals, p0_tail

    rew_t = torch.tensor(rews, device=device, dtype=torch.float32).view(-1, MAXRL_N_GROUP)
    adv_t = (rew_t - rew_t.mean(dim=1, keepdim=True)).reshape(-1)
    return {
        "fused_ids": fused_ids_g,
        "fused_mask": fused_mask_g,
        "sol_b": torch.tensor(sol_b, device=device, dtype=torch.long),
        "sol_p": torch.tensor(sol_p, device=device, dtype=torch.long),
        "sol_t": torch.tensor(sol_t, device=device, dtype=torch.long),
        "sol_w": torch.tensor(sol_w, device=device, dtype=torch.float32),
        "roll_b": roll_b_g,
        "roll_p": roll_p_g,
        "roll_t": roll_t_g,
        "ref_mean_logp": ref_mean_logp,
        "adv": adv_t,
        "n_pkl": n_pkl,
        "pkl_topk_ids": tk_ids,
        "pkl_log_p0_17": log_p0_17,
    }


def eval_fused_maxrl_fitness_torch(model: Any, fpack: dict[str, Any]) -> tuple[float, float, float]:
    """Single-pass smooth fitness using exact gathered lm_head (~8x less logit compute & VRAM)."""
    _require_torch()
    with torch.no_grad():
        hs = model.model(input_ids=fpack["fused_ids"], attention_mask=fpack["fused_mask"], use_cache=False).last_hidden_state
        h_sol = hs[fpack["sol_b"], fpack["sol_p"], :]
        h_roll = hs[fpack["roll_b"], fpack["roll_p"], :]
        h_pkl = hs[0, : fpack["n_pkl"], :]
        del hs

        # 1) Exact item-averaged GT NLL
        logits_sol = model.lm_head(h_sol).float()
        del h_sol
        tok_nll = F.cross_entropy(logits_sol, fpack["sol_t"], reduction="none")
        gt_nll = float((tok_nll * fpack["sol_w"]).sum().item())
        del logits_sol, tok_nll

        # 2) Clipped group-centered MaxRL verifier signal
        logits_r = model.lm_head(h_roll).float()
        del h_roll
        n_roll, l_comp = fpack["roll_t"].shape
        nll_r = F.cross_entropy(logits_r.reshape(-1, logits_r.shape[-1]), fpack["roll_t"].reshape(-1), reduction="none")
        cur_lp = (-nll_r.reshape(n_roll, l_comp)).mean(dim=1)
        del logits_r, nll_r
        ratio = torch.exp((cur_lp - fpack["ref_mean_logp"]).clamp(-20.0, 20.0)).clamp(MAXRL_RATIO_LO, MAXRL_RATIO_HI)
        ver_sig = float((fpack["adv"] * ratio).mean().item())

        # 3) Exact 17-bucket reverse KL(p_theta || p_A0) on general-English prompt header tokens
        logits_p = model.lm_head(h_pkl).float()
        del h_pkl
        log_p = F.log_softmax(logits_p, dim=-1)
        del logits_p
        lp_k = log_p.gather(-1, fpack["pkl_topk_ids"])
        del log_p
        p_k = lp_k.exp()
        p_tail = (1.0 - p_k.sum(dim=-1, keepdim=True)).clamp_min(1e-7)
        p_17 = torch.cat([p_k, p_tail], dim=-1)
        p_17 = p_17 / p_17.sum(dim=-1, keepdim=True).clamp_min(1e-12)
        lp_17 = torch.log(p_17.clamp_min(1e-12))
        prompt_kl = float((p_17 * (lp_17 - fpack["pkl_log_p0_17"])).sum(dim=-1).clamp_min(0.0).mean().item())

    fit = -gt_nll + MAXRL_BETA_VER * ver_sig - MAXRL_BETA_KL * prompt_kl
    return fit, gt_nll, prompt_kl


def load_wikitext2_heldout_chunks(tokenizer: Any, device: Any) -> Any:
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
# PyTorch CPU Parity Self-Test (FT_PIWL, Fused LoRA Hook, & Gathered lm_head)
# =============================================================================


def run_torch_cpu_parity_selftest() -> dict[str, Any]:
    """Verify bit-exact FT_PIWL parity and exact LoRA-ES fused hook vs dense matmul."""
    _require_torch()
    dev = torch.device("cpu")
    y0 = build_a16_boundary_group128_b30()
    y_q, ef_q = list(y0), [0] * QUANT_GROUP
    y_t = torch.tensor([y0], dtype=torch.int8, device=dev)
    ef_t = torch.zeros((1, QUANT_GROUP), dtype=torch.int8, device=dev)
    prev_oob = None
    for step in range(10):
        d_int = (
            [28 if j < 16 else (-24 if 16 <= j < 32 else 0) for j in range(QUANT_GROUP)]
            if step < 6
            else [-20 if j < 16 else 0 for j in range(QUANT_GROUP)]
        )
        y_q, ef_q, hit_q, rev_q = step_ef_ft_piwl_tangential_q(y_q, ef_q, d_int, A16_B30_BOUND)
        d_f = torch.tensor([[x / float(ALKASHI_Q) for x in d_int]], dtype=torch.float32, device=dev)
        y_t, ef_t, info = _step_ef_update_ft_piwl_torch(y_t, ef_t, d_f, float(A16_B30_BOUND), prev_oob_cpu=prev_oob)
        prev_oob = info["reverted_mask_cpu"]
        _require(y_t[0].tolist() == y_q, "TORCH_Y_PARITY", f"step {step}: y mismatch")
        _require(ef_t[0].tolist() == ef_q, "TORCH_EF_PARITY", f"step {step}: ef mismatch")
        _require(bool(info["oob_first_pass_hits"] == 1) == hit_q, "TORCH_HIT_PARITY", f"step {step}")
        _require(bool(info["oob_reverted_groups"] == 1) == rev_q, "TORCH_REV_PARITY", f"step {step}")

    # Verify fused rank-2r symmetric zero-residual LoRA hook vs exact dense matmul
    gen = torch.Generator(device=dev).manual_seed(175891)
    lin = torch.nn.Linear(64, 48, bias=True).to(dtype=torch.float32)
    x = torch.randn((4, 8, 64), generator=gen, dtype=torch.float32)
    a0_m, b0_m = _init_lora_orthonormal_bases(
        ["lin"], [0], {"lin": (48, 64)}, seed=1751, rank=LORA_RANK, device=dev
    )
    a0 = a0_m["lin"]
    b0 = b0_m["lin"]
    # Check exact orthonormality A0 A0^T = k I_r, B0^T B0 = m I_r
    a0_orth_err = float(((a0 @ a0.T) - 64.0 * torch.eye(LORA_RANK)).abs().max().item())
    b0_orth_err = float(((b0.T @ b0) - 48.0 * torch.eye(LORA_RANK)).abs().max().item())
    _require(a0_orth_err < 1e-4 and b0_orth_err < 1e-4, "ORTH_ERR", f"a0={a0_orth_err} b0={b0_orth_err}")

    # Check exact zero at dA=0, dB=0
    da_z = torch.zeros_like(a0)
    db_z = torch.zeros_like(b0)
    delta_zero = LORA_SCALE * (db_z @ (a0 + da_z) + b0 @ da_z)
    zero_err = float(delta_zero.abs().max().item())
    _require(zero_err == 0.0, "ZERO_DELTA_ERR", f"zero_err={zero_err}")

    # Check nonzero (dA, dB) fused hook parity vs dense
    da = torch.randn((LORA_RANK, 64), generator=gen, dtype=torch.float32) * 0.05
    db = torch.randn((48, LORA_RANK), generator=gen, dtype=torch.float32) * 0.05
    dw_dense = LORA_SCALE * ((b0 + db) @ (a0 + da) - b0 @ a0)
    dense_out = F.linear(x, lin.weight + dw_dense, lin.bias)

    a_cat_t = torch.cat([a0 + da, da], dim=0).T.contiguous()
    b_cat_t = torch.cat([db, b0], dim=1).T.contiguous()
    state: dict[str, Any] = {"active": True, "a_cat_t": a_cat_t, "b_cat_t": b_cat_t}

    def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
        if state["active"]:
            return out + ((inp[0] @ state["a_cat_t"]) @ state["b_cat_t"]) * LORA_SCALE
        return out

    h = lin.register_forward_hook(_hook)
    try:
        hook_out = lin(x)
    finally:
        h.remove()
    hook_err = float((dense_out - hook_out).abs().max().item())
    _require(hook_err < 1e-4, "HOOK_PARITY_FAIL", f"hook_err={hook_err}")

    # Check gathered lm_head equivalence vs full lm_head
    lm_head = torch.nn.Linear(64, 128, bias=False).to(dtype=torch.float32)
    h_seq = torch.randn((3, 10, 64), generator=gen, dtype=torch.float32)
    full_logits = lm_head(h_seq)
    idx_b = torch.tensor([0, 1, 2, 2], dtype=torch.long)
    idx_p = torch.tensor([2, 5, 1, 8], dtype=torch.long)
    g_logits = lm_head(h_seq[idx_b, idx_p, :])
    gather_err = float((full_logits[idx_b, idx_p, :] - g_logits).abs().max().item())
    _require(gather_err < 1e-5, "GATHER_HEAD_FAIL", f"gather_err={gather_err}")

    return {
        "status": "PASS",
        "ft_piwl_bit_exact_steps": 10,
        "a0_orth_max_err": a0_orth_err,
        "b0_orth_max_err": b0_orth_err,
        "zero_init_max_err": zero_err,
        "lora_fused_hook_vs_dense_max_err": hook_err,
        "gathered_lm_head_max_err": gather_err,
        "merge_selftest_flips": _selftest_merge_keys_cpu(dev),
        "lora_rank": LORA_RANK,
    }


def _selftest_merge_keys_cpu(dev: Any) -> int:
    """Verify _merge_lora_into_a16_ft_piwl end-to-end on a tiny CPU linear and assert all keys exist."""
    h4 = _h4_mat(dev, torch.float32)
    gen = torch.Generator(device=dev).manual_seed(175993)
    lin = torch.nn.Linear(128, 16, bias=False).to(dtype=torch.bfloat16)
    w_init = torch.randn((16, 128), generator=gen, dtype=torch.float32) * 0.03
    y_b, s_b, se0, oob0, _ = _quantize_matrix_a16_blockh4(w_init, h4, bound=float(A16_B30_BOUND))
    _require(se0 == 0 and oob0 == 0, "MERGE_ST_QUANT", "quant failed")
    a0_m, b0_m = _init_lora_orthonormal_bases(["m"], [0], {"m": (16, 128)}, seed=1751, rank=LORA_RANK, device=dev)
    da_m = {"m": torch.randn((LORA_RANK, 128), generator=gen, dtype=torch.float32) * 0.02}
    db_m = {"m": torch.randn((16, LORA_RANK), generator=gen, dtype=torch.float32) * 0.02}
    info = _merge_lora_into_a16_ft_piwl(
        mod_map={"m": lin},
        bundle={"active_names": ["m"], "a0_map": a0_m, "b0_map": b0_m, "da_map": da_m, "db_map": db_m},
        a16_base_y={"m": y_b},
        a16_base_s={"m": s_b},
        h4=h4,
        device=dev,
    )
    req_keys = (
        "merge_wall_s",
        "syndrome_errors",
        "oob_committed_groups",
        "oob_first_pass_hits",
        "oob_reverted_groups",
        "tangential_moves_saved",
        "a16_lattice_flips",
        "a16_flip_frac",
        "deadzone_zero_frac",
        "delta_w_rms",
        "delta_lat_rms",
        "realized_delta_rms",
        "realized_cosine_sim",
    )
    for k in req_keys:
        _require(k in info, "MERGE_KEY_MISSING", f"missing key {k}")
    _require(info["syndrome_errors"] == 0 and info["oob_committed_groups"] == 0, "MERGE_ST_INV", "SECDED/OOB fail")
    return int(info["a16_lattice_flips"])


# =============================================================================
# Core Subspace-Locked Continuous LoRA-ES Seed Runner + FT_PIWL Single-Shot Merge
# =============================================================================


def _run_lora_es_single_seed(
    *,
    model: Any,
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    active_lora_indices: Sequence[int],
    lora_mults: Sequence[float],
    shapes_map: dict[str, tuple[int, int]],
    sigma_eval: float,
    eta_step: float,
    seed: int,
    fpack: dict[str, Any],
    device: Any,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Execute 1 seed of zero-backprop continuous FP32 LoRA-ES on frozen SiliQuant A_16.

    Returns (stats_dict, learned_adapter_bundle_dict) with hooks removed at exit.
    The caller can re-attach hooks for unmerged L1/L2 eval or merge into A_16 via FT_PIWL.
    """
    active_names = [lora_names[idx] for idx in active_lora_indices]
    active_mults = [float(lora_mults[idx]) for idx in active_lora_indices]

    a0_map, b0_map = _init_lora_orthonormal_bases(
        lora_names, active_lora_indices, shapes_map, seed=seed, rank=LORA_RANK, device=device
    )
    da_map = {n: torch.zeros_like(a0_map[n]) for n in active_names}
    db_map = {n: torch.zeros_like(b0_map[n]) for n in active_names}

    # Pre-transposed BF16 bases & current deltas eliminate per-candidate cat/contiguous allocations
    a0_t_bf16 = {n: a0_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
    b0_t_bf16 = {n: b0_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
    da_t_bf16 = {n: torch.zeros_like(a0_t_bf16[n]) for n in active_names}
    db_t_bf16 = {n: torch.zeros_like(b0_t_bf16[n]) for n in active_names}

    hook_state: dict[str, Any] = {
        "mode": 0,
        "p_idx": 0,
        "sign": 1.0,
        "da_t": da_t_bf16,
        "db_t": db_t_bf16,
        "ea_t": {},
        "eb_t": {},
        "a_cat_t": {},
        "b_cat_t": {},
    }
    handles: list[Any] = []

    def _make_lora_hook(lname: str, scale_mult: float) -> Any:
        a0_t = a0_t_bf16[lname]
        b0_t = b0_t_bf16[lname]

        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            mode = hook_state["mode"]
            if mode == 0:
                return out
            x = inp[0]
            if mode == 1:
                p_i = hook_state["p_idx"]
                sc = hook_state["sign"] * sigma_eval * scale_mult
                da_p = hook_state["da_t"][lname].add(hook_state["ea_t"][lname][p_i], alpha=sc)
                db_p = hook_state["db_t"][lname].add(hook_state["eb_t"][lname][p_i], alpha=sc)
                x_da = x @ da_p
                delta = ((x @ a0_t) + x_da) @ db_p + (x_da @ b0_t)
                return out.add_(delta, alpha=LORA_SCALE)
            delta = (x @ hook_state["a_cat_t"][lname]) @ hook_state["b_cat_t"][lname]
            return out.add_(delta, alpha=LORA_SCALE)

        return _hook

    for n, mult in zip(active_names, active_mults):
        handles.append(mod_map[n].register_forward_hook(_make_lora_hook(n, mult)))

    rng = random.Random(seed * 1009 + 7)
    inv_sq_p = 1.0 / math.sqrt(float(N_PAIRS_05B))
    eval_count = 0
    accepted_full = 0
    accepted_half = 0
    rejected_steps = 0
    iter_fitness: list[float] = []

    _cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(device)
    t_s = time.perf_counter()

    try:
        # 1) Initial A0_Base fitness on fpack (dA=0, dB=0 -> mode=0 = bit-exact A0)
        hook_state["mode"] = 0
        cur_fit, cur_tr_nll, cur_pkl = eval_fused_maxrl_fitness_torch(model, fpack)
        eval_count += 1
        iter_fitness.append(cur_fit)

        for _it in range(N_ITERS_05B):
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = _generate_lora_es_noise(
                lora_names,
                active_lora_indices,
                shapes_map,
                iter_seed=iter_seed,
                n_pairs=N_PAIRS_05B,
                rank=LORA_RANK,
                device=device,
            )
            hook_state["ea_t"] = {n: ea_map[n].transpose(1, 2).contiguous().to(torch.bfloat16) for n in active_names}
            hook_state["eb_t"] = {n: eb_map[n].transpose(1, 2).contiguous().to(torch.bfloat16) for n in active_names}

            scores_pos: list[float] = []
            scores_neg: list[float] = []
            hook_state["mode"] = 1
            for p_idx in range(N_PAIRS_05B):
                hook_state["p_idx"] = p_idx
                for sign_val, bucket in ((1.0, scores_pos), (-1.0, scores_neg)):
                    hook_state["sign"] = sign_val
                    fit_val, _gn, _kl = eval_fused_maxrl_fitness_torch(model, fpack)
                    eval_count += 1
                    bucket.append(fit_val)
            hook_state["ea_t"] = {}
            hook_state["eb_t"] = {}

            diffs = [rp - rn for rp, rn in zip(scores_pos, scores_neg)]
            rms_d = math.sqrt(sum(d * d for d in diffs) / float(len(diffs)))

            if rms_d > 1e-12:
                pair_w = [d / (rms_d + 1e-8) for d in diffs]
                w_vec = torch.tensor(pair_w, device=device, dtype=torch.float32).view(N_PAIRS_05B, 1, 1)
                dir_a: dict[str, Any] = {}
                dir_b: dict[str, Any] = {}
                for n, mult in zip(active_names, active_mults):
                    step_sc = eta_step * mult * inv_sq_p
                    dir_a[n] = (ea_map[n] * (w_vec * step_sc)).sum(dim=0)
                    dir_b[n] = (eb_map[n] * (w_vec * step_sc)).sum(dim=0)

                # Trust-region monotone backtracking on train-only fpack (strictly <= 2 extra evals/iter)
                hook_state["mode"] = 2
                cand_da_full = {n: da_map[n] + dir_a[n] for n in active_names}
                cand_db_full = {n: db_map[n] + dir_b[n] for n in active_names}
                hook_state["a_cat_t"], hook_state["b_cat_t"] = _build_fused_ab_bf16(
                    active_names, a0_map, b0_map, cand_da_full, cand_db_full
                )
                f_full, gn_full, kl_full = eval_fused_maxrl_fitness_torch(model, fpack)
                eval_count += 1

                if f_full > cur_fit and kl_full <= PROMPT_KL_TRUST_CAP:
                    da_map, db_map = cand_da_full, cand_db_full
                    hook_state["da_t"] = {n: da_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
                    hook_state["db_t"] = {n: db_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
                    cur_fit, cur_tr_nll, cur_pkl = f_full, gn_full, kl_full
                    accepted_full += 1
                else:
                    cand_da_half = {n: da_map[n] + 0.5 * dir_a[n] for n in active_names}
                    cand_db_half = {n: db_map[n] + 0.5 * dir_b[n] for n in active_names}
                    hook_state["a_cat_t"], hook_state["b_cat_t"] = _build_fused_ab_bf16(
                        active_names, a0_map, b0_map, cand_da_half, cand_db_half
                    )
                    f_half, gn_half, kl_half = eval_fused_maxrl_fitness_torch(model, fpack)
                    eval_count += 1
                    if f_half > cur_fit and kl_half <= PROMPT_KL_TRUST_CAP:
                        da_map, db_map = cand_da_half, cand_db_half
                        hook_state["da_t"] = {n: da_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
                        hook_state["db_t"] = {n: db_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
                        cur_fit, cur_tr_nll, cur_pkl = f_half, gn_half, kl_half
                        accepted_half += 1
                    else:
                        rejected_steps += 1
                del dir_a, dir_b
            else:
                rejected_steps += 1
            iter_fitness.append(cur_fit)
            del ea_map, eb_map
    finally:
        hook_state["mode"] = 0
        hook_state["da_t"] = {}
        hook_state["db_t"] = {}
        hook_state["ea_t"] = {}
        hook_state["eb_t"] = {}
        hook_state["a_cat_t"] = {}
        hook_state["b_cat_t"] = {}
        for h in handles:
            h.remove()
    del a0_t_bf16, b0_t_bf16, da_t_bf16, db_t_bf16

    _require(eval_count <= MAX_EVALS_PER_SEED, "EVAL_BUDGET_EXCEEDED", f"eval_count={eval_count} > {MAX_EVALS_PER_SEED}")
    wall_train_s = time.perf_counter() - t_s

    # Compute exact adapter parameter count & Delta_W RMS telemetry
    d_params = sum(int(da_map[n].numel() + db_map[n].numel()) for n in active_names)
    dw_sq_sum = 0.0
    dw_entries = 0
    with torch.no_grad():
        for n in active_names:
            dw = LORA_SCALE * (db_map[n] @ (a0_map[n] + da_map[n]) + b0_map[n] @ da_map[n])
            dw_sq_sum += float((dw * dw).sum().item())
            dw_entries += int(dw.numel())
            del dw
    dw_rms = math.sqrt(dw_sq_sum / float(max(dw_entries, 1)))

    stats = {
        "eval_count": eval_count,
        "accepted_full_steps": accepted_full,
        "accepted_half_steps": accepted_half,
        "accepted_total_steps": accepted_full + accepted_half,
        "rejected_steps": rejected_steps,
        "d_lora_params": d_params,
        "adapter_state_mib_fp32": (2.0 * float(d_params) * 4.0) / 1048576.0,
        "delta_w_rms": dw_rms,
        "post_train_fitness": cur_fit,
        "post_train_gt_nll": cur_tr_nll,
        "post_prompt_kl_to_a0": cur_pkl,
        "iter_fitness_curve": iter_fitness,
        "wall_train_s": wall_train_s,
    }
    bundle = {
        "active_names": active_names,
        "a0_map": a0_map,
        "b0_map": b0_map,
        "da_map": da_map,
        "db_map": db_map,
    }
    return stats, bundle


def _attach_learned_lora_hooks(
    mod_map: dict[str, Any], bundle: dict[str, Any]
) -> list[Any]:
    """Attach learned continuous FP32->BF16 LoRA adapter hooks onto frozen SiliQuant A_16 model."""
    active_names = bundle["active_names"]
    a_ct_map, b_ct_map = _build_fused_ab_bf16(
        active_names, bundle["a0_map"], bundle["b0_map"], bundle["da_map"], bundle["db_map"]
    )
    handles: list[Any] = []

    def _make_eval_hook(a_ct: Any, b_ct: Any) -> Any:
        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            delta = (inp[0] @ a_ct) @ b_ct
            return out.add_(delta, alpha=LORA_SCALE)

        return _hook

    for n in active_names:
        handles.append(mod_map[n].register_forward_hook(_make_eval_hook(a_ct_map[n], b_ct_map[n])))
    return handles


def _merge_lora_into_a16_ft_piwl(
    *,
    mod_map: dict[str, Any],
    bundle: dict[str, Any],
    a16_base_y: dict[str, Any],
    a16_base_s: dict[str, Any],
    h4: Any,
    device: Any,
) -> dict[str, Any]:
    """Post-ES single-shot merge of learned LoRA delta into pure SiliQuant A_16 via Track S173 FT_PIWL."""
    _require_torch()
    t0 = time.perf_counter()
    active_names = bundle["active_names"]
    a0_map = bundle["a0_map"]
    b0_map = bundle["b0_map"]
    da_map = bundle["da_map"]
    db_map = bundle["db_map"]

    tot_syn = 0
    tot_oob_comm = 0
    tot_hits = 0
    tot_rev = 0
    tot_tan_saved = 0
    tot_flips = 0
    tot_entries = 0
    tot_nonzero_ticks = 0

    lat_sq_sum = 0.0
    dw_sq_sum = 0.0
    real_sq_sum = 0.0
    dot_dw_real = 0.0

    with torch.no_grad():
        for n in active_names:
            y_base = a16_base_y[n].to(device)
            s_cur = a16_base_s[n].to(device)
            ef_zero = torch.zeros_like(y_base, dtype=torch.int8)
            m_r, k_c = y_base.shape

            dw = LORA_SCALE * (db_map[n] @ (a0_map[n] + da_map[n]) + b0_map[n] @ da_map[n])
            dw_rot = _apply_h4_blocks(dw, h4)
            scf = s_cur.to(torch.float32).clamp_min(1e-30).unsqueeze(-1)
            delta_lat = (dw_rot.reshape(m_r, k_c // QUANT_GROUP, QUANT_GROUP) / scf).reshape(m_r, k_c)
            del dw_rot, scf

            lat_sq_sum += float((delta_lat * delta_lat).sum().item())
            y_new_i8, _ef_new_i8, info = _step_ef_update_ft_piwl_torch(
                y_base, ef_zero, delta_lat, float(A16_B30_BOUND), prev_oob_cpu=None
            )
            del delta_lat, ef_zero, _ef_new_i8

            w_base_f32 = _dequant_a16_blockh4(y_base, s_cur, h4, dtype=torch.float32)
            w_new_f32 = _dequant_a16_blockh4(y_new_i8, s_cur, h4, dtype=torch.float32)
            dw_real = w_new_f32 - w_base_f32
            dw_sq_sum += float((dw * dw).sum().item())
            real_sq_sum += float((dw_real * dw_real).sum().item())
            dot_dw_real += float((dw * dw_real).sum().item())

            mod_map[n].weight.data.copy_(w_new_f32.to(torch.bfloat16))
            del y_base, s_cur, y_new_i8, w_base_f32, w_new_f32, dw_real, dw

            tot_syn += info["syndrome_errors"]
            tot_oob_comm += info["oob_committed"]
            tot_hits += info["oob_first_pass_hits"]
            tot_rev += info["oob_reverted_groups"]
            tot_tan_saved += info["tangential_moves_saved"]
            tot_flips += info["a16_flips"]
            tot_entries += info["total_entries"]
            tot_nonzero_ticks += info["ef_nonzero_ticks"]

    merge_wall_s = time.perf_counter() - t0
    denom = math.sqrt(dw_sq_sum * real_sq_sum)
    cos_sim = (dot_dw_real / denom) if denom > 1e-18 else 0.0
    return {
        "merge_wall_s": merge_wall_s,
        "syndrome_errors": tot_syn,
        "oob_committed_groups": tot_oob_comm,
        "oob_first_pass_hits": tot_hits,
        "oob_reverted_groups": tot_rev,
        "tangential_moves_saved": tot_tan_saved,
        "a16_lattice_flips": tot_flips,
        "a16_flip_frac": float(tot_flips) / float(max(tot_entries, 1)),
        "deadzone_zero_frac": 1.0 - float(tot_nonzero_ticks) / float(max(tot_entries, 1)),
        "delta_w_rms": math.sqrt(dw_sq_sum / float(max(tot_entries, 1))),
        "delta_lat_rms": math.sqrt(lat_sq_sum / float(max(tot_entries, 1))),
        "realized_delta_rms": math.sqrt(real_sq_sum / float(max(tot_entries, 1))),
        "realized_cosine_sim": cos_sim,
    }


def _restore_a0_weights(
    mod_map: dict[str, Any],
    names: Sequence[str],
    a16_base_y: dict[str, Any],
    a16_base_s: dict[str, Any],
    h4: Any,
    device: Any,
) -> None:
    with torch.no_grad():
        for n in names:
            y_b = a16_base_y[n].to(device)
            s_b = a16_base_s[n].to(device)
            mod_map[n].weight.data.copy_(_dequant_a16_blockh4(y_b, s_b, h4, dtype=torch.bfloat16))
            del y_b, s_b


# =============================================================================
# Main Live RTX 3080 Benchmark (`PREREG-W22-LORA-ES`)
# =============================================================================


def run_live_gpu_benchmark() -> dict[str, Any]:
    _require_torch()
    _require(torch.cuda.is_available(), "CUDA_REQUIRED", "CUDA GPU required for --run-live-gpu")
    device = torch.device("cuda:0")
    t_total_start = time.perf_counter()

    prereg_sha, anchor_shas, _prereg = verify_pinned_anchors()
    refs = load_pinned_prior_references()
    gpu_pre = _query_gpu_vram()
    print(f"[S175c] GPU Pre-Run: {gpu_pre}", flush=True)
    lam_weights, lam_active, lam_frozen, s172_snr = load_laminar_layer_weights_from_s172(active_count=12)

    # 1) Build exact Track S175/S175b 4-way disjoint Countdown splits + WT2 chunks
    tokenizer = AutoTokenizer.from_pretrained(str(QWEN05B_DIR), local_files_only=True)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token

    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = build_countdown_split_with_gt(N_TRAIN_COUNTDOWN, TRAIN_SPLIT_SEED, demo_keys)
    train_keys = {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = build_countdown_split_with_gt(N_TEST_COUNTDOWN, TEST_SPLIT_SEED, demo_keys | train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    cal_ds = build_countdown_split_with_gt(N_CAL_COUNTDOWN, CAL_SPLIT_SEED, demo_keys | train_keys | test_keys)
    cal_keys = {(tuple(sorted(n)), t) for n, t, _ in cal_ds}
    _require(
        len(train_keys & test_keys) == 0 and len(cal_keys & (demo_keys | train_keys | test_keys)) == 0,
        "SPLIT_OVERLAP",
        "overlap",
    )

    train_prompts = [COUNTDOWN_HEADER + f"Numbers: {n}, Target: {t} ->" for n, t, _ in train_ds]
    test_prompts = [COUNTDOWN_HEADER + f"Numbers: {n}, Target: {t} ->" for n, t, _ in test_ds]
    train_prompt_ids_list = [tokenizer.encode(p, add_special_tokens=False) for p in train_prompts]
    enc_train = tokenizer(train_prompts, return_tensors="pt", padding=True).to(device)
    enc_test = tokenizer(test_prompts, return_tensors="pt", padding=True).to(device)
    train_gt_pack = build_countdown_gt_nll_tensors(tokenizer, train_ds, device)
    cal_gt_pack = build_countdown_gt_nll_tensors(tokenizer, cal_ds, device)
    test_gt_pack = build_countdown_gt_nll_tensors(tokenizer, test_ds, device)
    wt2_ids = load_wikitext2_heldout_chunks(tokenizer, device)

    # 2) Load Qwen2.5-0.5B, apply +0 B fold, quantize to 3.0 bpw SiliQuant A_16 Block-H4 (FROZEN during ES!)
    print("[S175c] Loading real cached Qwen2.5-0.5B & quantizing to 3.0 bpw A_16 Block-H4 (+0 B fold)...", flush=True)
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
    _require(len(linear_names) == 168 and len(norm_names) == 48, "BAD_05B_ARCH", "unexpected Qwen2.5-0.5B arch")
    shapes_map = {n: (int(mod_map[n].weight.shape[0]), int(mod_map[n].weight.shape[1])) for n in linear_names}

    lora_names = [n for n in linear_names if _is_lora_target_name(n)]
    _require(len(lora_names) == 96, "BAD_LORA_COUNT", f"expected 96 attn linears, got {len(lora_names)}")
    lora_layer_ids = [_layer_id_from_linear_name(n) for n in lora_names]
    lam_lora_mults = [lam_weights[lid] for lid in lora_layer_ids]
    lam_lora_idx = [i for i, w in enumerate(lam_lora_mults) if w > 0.0]
    uni_lora_mults = [1.0 for _ in lora_layer_ids]
    uni_lora_idx = list(range(len(lora_names)))
    _require(len(lam_lora_idx) == 48, "BAD_LAMINAR_LORA_COUNT", f"expected 48 laminar linears, got {len(lam_lora_idx)}")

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
    del folded_lin_cpu, folded_norm_cpu
    _require(quant_syn_05b == 0 and quant_oob_05b == 0, "BASE_A16_FAIL", f"syn={quant_syn_05b} oob={quant_oob_05b}")

    # Verify exact live A0_Base parity with Track S175 & S175b
    a0_te_rew, a0_te_pass, _a0_rews, a0_te_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
    a0_gt_nll, a0_gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack)
    a0_wt2_nll, a0_wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids)
    a0_cal_nll, _ = eval_countdown_gt_nll_items(model, cal_gt_pack, batch_size=16)

    nll_parity_err = abs(a0_gt_nll - refs["a0_base"]["test_verified_gt_nll"])
    wt2_parity_err = abs(a0_wt2_nll - refs["a0_base"]["wt2_test_nll"])
    _require(nll_parity_err < 1e-3 and wt2_parity_err < 1e-3, "S175_A0_PARITY_FAIL", f"nll_err={nll_parity_err} wt2_err={wt2_parity_err}")
    print(
        f"  [A0_Base Verified Parity] test_pass={100*a0_te_pass:.2f}% gt_nll={a0_gt_nll:.4f} (dS175={nll_parity_err:.2e}) "
        f"wt2_nll={a0_wt2_nll:.4f} (dS175={wt2_parity_err:.2e}) cal_nll={a0_cal_nll:.4f}",
        flush=True,
    )

    # 3) Precompute fused single-pass train packs (train_gt + AST-verified rollouts + 17-bucket A0 prompt KL)
    fused_packs: dict[int, dict[str, Any]] = {}
    for sd in (CAL_ES_SEED,) + SEEDS_05B:
        fused_packs[sd] = _build_fused_train_eval_pack(
            model, tokenizer, train_ds, train_prompt_ids_list, enc_train, train_gt_pack, sd, device
        )

    # 4) Phase-0 Train-Only Calibration on disjoint 32-item cal_ds ONLY (ZERO test_ds or WT2 touch!)
    print("[S175c] Phase-0 Train-Only Calibration on disjoint 32-item cal_ds (ZERO test/WT2 touch)...", flush=True)

    def _calibrate_eta(label: str, act_idx: Sequence[int], mults: Sequence[float]) -> tuple[float, list[dict[str, Any]]]:
        records: list[dict[str, Any]] = []
        for eta_cand in ETA_GRID:
            st, bundle = _run_lora_es_single_seed(
                model=model,
                mod_map=mod_map,
                lora_names=lora_names,
                active_lora_indices=act_idx,
                lora_mults=mults,
                shapes_map=shapes_map,
                sigma_eval=SIGMA_EVAL,
                eta_step=float(eta_cand),
                seed=CAL_ES_SEED,
                fpack=fused_packs[CAL_ES_SEED],
                device=device,
            )
            hs = _attach_learned_lora_hooks(mod_map, bundle)
            try:
                cal_nll, _ = eval_countdown_gt_nll_items(model, cal_gt_pack, batch_size=16)
            finally:
                for h in hs:
                    h.remove()
            del bundle
            rec = {
                "eta": float(eta_cand),
                "cal_gt_nll": cal_nll,
                "cal_nll_delta_vs_a0": cal_nll - a0_cal_nll,
                "train_gt_nll": st["post_train_gt_nll"],
                "train_prompt_kl_to_a0": st["post_prompt_kl_to_a0"],
                "within_kl_trust": st["post_prompt_kl_to_a0"] <= PROMPT_KL_TRUST_CAP,
                "accepted_total_steps": st["accepted_total_steps"],
                "delta_w_rms": st["delta_w_rms"],
                "eval_count": st["eval_count"],
                "wall_s": st["wall_train_s"],
            }
            records.append(rec)
            print(
                f"  [Cal {label} eta={eta_cand}] cal_nll={cal_nll:.4f} (dA0={cal_nll-a0_cal_nll:+.4f}) "
                f"tr_nll={st['post_train_gt_nll']:.4f} pKL={st['post_prompt_kl_to_a0']:.4f} "
                f"acc={st['accepted_total_steps']}/{N_ITERS_05B} dw_rms={st['delta_w_rms']:.4f} "
                f"evals={st['eval_count']} ({st['wall_train_s']:.1f}s)",
                flush=True,
            )
        trusted_active = [r for r in records if r["within_kl_trust"] and r["accepted_total_steps"] > 0]
        trusted = [r for r in records if r["within_kl_trust"]]
        pool = trusted_active if trusted_active else (trusted if trusted else records)
        best = min(pool, key=lambda r: (r["cal_gt_nll"], r["eta"]))
        return float(best["eta"]), records

    eta_cal_uniform, cal_log_uniform = _calibrate_eta("Uniform_24L", uni_lora_idx, uni_lora_mults)
    eta_cal_laminar, cal_log_laminar = _calibrate_eta("Laminar_12L", lam_lora_idx, lam_lora_mults)
    print(f"  [Selected Train-Only Calibrated eta] uniform={eta_cal_uniform}, laminar={eta_cal_laminar}", flush=True)

    # 5) Execute L1_LoRA_ES_Uniform (24/24L) and L2_LoRA_ES_Laminar (12/24L) + L2_Merged_FTPIWL (+0 B)
    arm_runs: dict[str, list[dict[str, Any]]] = {
        "L1_LoRA_ES_Uniform": [],
        "L2_LoRA_ES_Laminar": [],
        "L2_Merged_FTPIWL": [],
    }
    peak_alloc_all = torch.cuda.max_memory_allocated(device) / 1048576.0
    peak_resv_all = torch.cuda.max_memory_reserved(device) / 1048576.0

    # Arm L1: Uniform 24/24L continuous LoRA-ES
    print(
        f"\n[S175c] Running L1_LoRA_ES_Uniform (r={LORA_RANK}, 24/24L [96 linears, d=540,672], "
        f"sigma={SIGMA_EVAL}, eta={eta_cal_uniform})...",
        flush=True,
    )
    for seed in SEEDS_05B:
        t_seed0 = time.perf_counter()
        tr_stats, bundle = _run_lora_es_single_seed(
            model=model,
            mod_map=mod_map,
            lora_names=lora_names,
            active_lora_indices=uni_lora_idx,
            lora_mults=uni_lora_mults,
            shapes_map=shapes_map,
            sigma_eval=SIGMA_EVAL,
            eta_step=eta_cal_uniform,
            seed=seed,
            fpack=fused_packs[seed],
            device=device,
        )
        hs = _attach_learned_lora_hooks(mod_map, bundle)
        try:
            te_rew, te_pass, te_rews, te_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
            gt_nll, gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack)
            wt2_nll, wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids)
        finally:
            for h in hs:
                h.remove()
        del bundle
        dt_seed = time.perf_counter() - t_seed0
        pk_alloc = torch.cuda.max_memory_allocated(device) / 1048576.0
        pk_resv = torch.cuda.max_memory_reserved(device) / 1048576.0
        peak_alloc_all = max(peak_alloc_all, pk_alloc)
        peak_resv_all = max(peak_resv_all, pk_resv)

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
            "syndrome_errors": 0,
            "oob_committed_groups": 0,
            "eval_count": tr_stats["eval_count"],
            "accepted_total_steps": tr_stats["accepted_total_steps"],
            "accepted_full_steps": tr_stats["accepted_full_steps"],
            "accepted_half_steps": tr_stats["accepted_half_steps"],
            "rejected_steps": tr_stats["rejected_steps"],
            "d_lora_params": tr_stats["d_lora_params"],
            "adapter_state_mib_fp32": tr_stats["adapter_state_mib_fp32"],
            "delta_w_rms": tr_stats["delta_w_rms"],
            "post_train_gt_nll": tr_stats["post_train_gt_nll"],
            "post_prompt_kl_to_a0": tr_stats["post_prompt_kl_to_a0"],
            "iter_fitness_curve": tr_stats["iter_fitness_curve"],
            "peak_vram_allocated_mib": pk_alloc,
            "peak_vram_reserved_mib": pk_resv,
            "wall_train_s": tr_stats["wall_train_s"],
            "wall_s": dt_seed,
        }
        arm_runs["L1_LoRA_ES_Uniform"].append(rec)
        print(
            f"  [L1_Uniform s={seed}] pass={100*te_pass:.2f}% rew={te_rew:.4f} gt_nll={gt_nll:.4f} "
            f"(dA0={gt_nll-a0_gt_nll:+.4f}) wt2={wt2_nll:.4f} (dA0={wt2_nll-a0_wt2_nll:+.4f}) "
            f"pKL={tr_stats['post_prompt_kl_to_a0']:.4f} acc={tr_stats['accepted_total_steps']}/{N_ITERS_05B} "
            f"dw_rms={tr_stats['delta_w_rms']:.4f} evals={tr_stats['eval_count']} "
            f"vram={pk_alloc:.0f}/{pk_resv:.0f}MiB ({dt_seed:.1f}s)",
            flush=True,
        )

    # Arm L2: Laminar 12/24L continuous LoRA-ES + post-ES single-shot FT_PIWL merge -> L2_Merged_FTPIWL
    print(
        f"\n[S175c] Running L2_LoRA_ES_Laminar + L2_Merged_FTPIWL (r={LORA_RANK}, 12/24L [48 linears, d=270,336], "
        f"sigma={SIGMA_EVAL}, eta={eta_cal_laminar})...",
        flush=True,
    )
    for seed in SEEDS_05B:
        t_seed0 = time.perf_counter()
        tr_stats, bundle = _run_lora_es_single_seed(
            model=model,
            mod_map=mod_map,
            lora_names=lora_names,
            active_lora_indices=lam_lora_idx,
            lora_mults=lam_lora_mults,
            shapes_map=shapes_map,
            sigma_eval=SIGMA_EVAL,
            eta_step=eta_cal_laminar,
            seed=seed,
            fpack=fused_packs[seed],
            device=device,
        )
        hs = _attach_learned_lora_hooks(mod_map, bundle)
        try:
            te_rew, te_pass, te_rews, te_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
            gt_nll, gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack)
            wt2_nll, wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids)
        finally:
            for h in hs:
                h.remove()
        dt_l2_unmerged = time.perf_counter() - t_seed0
        pk_alloc_l2 = torch.cuda.max_memory_allocated(device) / 1048576.0
        pk_resv_l2 = torch.cuda.max_memory_reserved(device) / 1048576.0
        peak_alloc_all = max(peak_alloc_all, pk_alloc_l2)
        peak_resv_all = max(peak_resv_all, pk_resv_l2)

        rec_l2 = {
            "seed": seed,
            "test_exact_pass_rate": te_pass,
            "test_verifier_reward": te_rew,
            "test_verified_gt_nll": gt_nll,
            "wt2_test_nll": wt2_nll,
            "wt2_test_ppl": wt2_ppl,
            "test_item_passes": te_passes,
            "test_item_rewards": te_rews,
            "test_item_gt_nlls": gt_nlls,
            "syndrome_errors": 0,
            "oob_committed_groups": 0,
            "eval_count": tr_stats["eval_count"],
            "accepted_total_steps": tr_stats["accepted_total_steps"],
            "accepted_full_steps": tr_stats["accepted_full_steps"],
            "accepted_half_steps": tr_stats["accepted_half_steps"],
            "rejected_steps": tr_stats["rejected_steps"],
            "d_lora_params": tr_stats["d_lora_params"],
            "adapter_state_mib_fp32": tr_stats["adapter_state_mib_fp32"],
            "delta_w_rms": tr_stats["delta_w_rms"],
            "post_train_gt_nll": tr_stats["post_train_gt_nll"],
            "post_prompt_kl_to_a0": tr_stats["post_prompt_kl_to_a0"],
            "iter_fitness_curve": tr_stats["iter_fitness_curve"],
            "peak_vram_allocated_mib": pk_alloc_l2,
            "peak_vram_reserved_mib": pk_resv_l2,
            "wall_train_s": tr_stats["wall_train_s"],
            "wall_s": dt_l2_unmerged,
        }
        arm_runs["L2_LoRA_ES_Laminar"].append(rec_l2)

        # Post-ES single-shot FT_PIWL merge into pure SiliQuant A_16 (+0 B adapter!)
        t_m0 = time.perf_counter()
        merge_info = _merge_lora_into_a16_ft_piwl(
            mod_map=mod_map,
            bundle=bundle,
            a16_base_y=a16_base_y,
            a16_base_s=a16_base_s,
            h4=h4,
            device=device,
        )
        m_rew, m_pass, m_rews, m_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, max_new_tokens=12)
        m_gt_nll, m_gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack)
        m_wt2_nll, m_wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids)
        dt_merge_eval = time.perf_counter() - t_m0

        # Restore frozen A0_Base weights for next seed!
        _restore_a0_weights(mod_map, bundle["active_names"], a16_base_y, a16_base_s, h4, device)
        del bundle

        pk_alloc_m = torch.cuda.max_memory_allocated(device) / 1048576.0
        pk_resv_m = torch.cuda.max_memory_reserved(device) / 1048576.0
        peak_alloc_all = max(peak_alloc_all, pk_alloc_m)
        peak_resv_all = max(peak_resv_all, pk_resv_m)

        rec_m = {
            "seed": seed,
            "test_exact_pass_rate": m_pass,
            "test_verifier_reward": m_rew,
            "test_verified_gt_nll": m_gt_nll,
            "wt2_test_nll": m_wt2_nll,
            "wt2_test_ppl": m_wt2_ppl,
            "test_item_passes": m_passes,
            "test_item_rewards": m_rews,
            "test_item_gt_nlls": m_gt_nlls,
            "adapter_state_mib_fp32": 0.0,
            "syndrome_errors": merge_info["syndrome_errors"],
            "oob_committed_groups": merge_info["oob_committed_groups"],
            "oob_first_pass_hits": merge_info["oob_first_pass_hits"],
            "oob_reverted_groups": merge_info["oob_reverted_groups"],
            "tangential_moves_saved": merge_info["tangential_moves_saved"],
            "a16_lattice_flips": merge_info["a16_lattice_flips"],
            "a16_flip_frac": merge_info["a16_flip_frac"],
            "deadzone_zero_frac": merge_info["deadzone_zero_frac"],
            "delta_w_rms": merge_info["delta_w_rms"],
            "delta_lat_rms": merge_info["delta_lat_rms"],
            "realized_delta_rms": merge_info["realized_delta_rms"],
            "realized_cosine_sim": merge_info["realized_cosine_sim"],
            "merge_wall_s": merge_info["merge_wall_s"],
            "wall_s": dt_merge_eval,
            "peak_vram_allocated_mib": pk_alloc_m,
            "peak_vram_reserved_mib": pk_resv_m,
        }
        arm_runs["L2_Merged_FTPIWL"].append(rec_m)
        l2_gain = a0_gt_nll - gt_nll
        m_gain = a0_gt_nll - m_gt_nll
        ret_pct = (100.0 * m_gain / l2_gain) if l2_gain > 1e-12 else 0.0
        print(
            f"  [L2_Laminar s={seed}] pass={100*te_pass:.2f}% gt_nll={gt_nll:.4f} (dA0={gt_nll-a0_gt_nll:+.4f}) "
            f"wt2={wt2_nll:.4f} (dA0={wt2_nll-a0_wt2_nll:+.4f}) acc={tr_stats['accepted_total_steps']}/{N_ITERS_05B} "
            f"evals={tr_stats['eval_count']} ({dt_l2_unmerged:.1f}s) | "
            f"[Merged +0B] gt_nll={m_gt_nll:.4f} (dA0={m_gt_nll-a0_gt_nll:+.4f}, ret={ret_pct:.1f}%) "
            f"wt2={m_wt2_nll:.4f} flips={merge_info['a16_lattice_flips']:,} tan={merge_info['tangential_moves_saved']:,} "
            f"rev={merge_info['oob_reverted_groups']:,} lat_rms={merge_info['delta_lat_rms']:.3f} "
            f"cos={merge_info['realized_cosine_sim']:.3f} syn={merge_info['syndrome_errors']} ({dt_merge_eval:.1f}s)",
            flush=True,
        )

    del model, mod_map, a16_base_y, a16_base_s, fused_packs
    del enc_train, enc_test, train_gt_pack, cal_gt_pack, test_gt_pack, wt2_ids, h4
    _cleanup_gpu()
    post_alloc_mib = torch.cuda.memory_allocated(device) / 1048576.0
    total_wall_s = time.perf_counter() - t_total_start

    # 6) Exact Statistical Aggregation & Strictly Programmatic Law-4 Adjudication
    def _arm_summary(arm_k: str, runs: list[dict[str, Any]]) -> dict[str, Any]:
        ns = float(len(runs))
        mean_wt2 = sum(r["wt2_test_nll"] for r in runs) / ns
        out: dict[str, Any] = {
            "mean_test_exact_pass_rate": sum(r["test_exact_pass_rate"] for r in runs) / ns,
            "mean_test_verifier_reward": sum(r["test_verifier_reward"] for r in runs) / ns,
            "mean_test_verified_gt_nll": sum(r["test_verified_gt_nll"] for r in runs) / ns,
            "mean_wt2_test_nll": mean_wt2,
            "mean_wt2_test_ppl": math.exp(min(mean_wt2, 20.0)),
            "adapter_state_mib_fp32": float(runs[0]["adapter_state_mib_fp32"]),
            "total_syndrome_errors": sum(r["syndrome_errors"] for r in runs),
            "total_oob_committed_groups": sum(r["oob_committed_groups"] for r in runs),
            "max_peak_vram_allocated_mib": max(r["peak_vram_allocated_mib"] for r in runs),
            "max_peak_vram_reserved_mib": max(r["peak_vram_reserved_mib"] for r in runs),
            "total_wall_s": sum(r["wall_s"] for r in runs),
        }
        if arm_k != "L2_Merged_FTPIWL":
            out["d_lora_params"] = int(runs[0]["d_lora_params"])
            out["mean_eval_count"] = sum(r["eval_count"] for r in runs) / ns
            out["max_eval_count"] = max(r["eval_count"] for r in runs)
            out["mean_accepted_steps"] = sum(r["accepted_total_steps"] for r in runs) / ns
            out["mean_post_prompt_kl_to_a0"] = sum(r["post_prompt_kl_to_a0"] for r in runs) / ns
            out["mean_delta_w_rms"] = sum(r["delta_w_rms"] for r in runs) / ns
            out["total_wall_train_s"] = sum(r["wall_train_s"] for r in runs)
        else:
            out["total_a16_lattice_flips"] = sum(r["a16_lattice_flips"] for r in runs)
            out["mean_a16_flip_frac"] = sum(r["a16_flip_frac"] for r in runs) / ns
            out["total_oob_first_pass_hits"] = sum(r["oob_first_pass_hits"] for r in runs)
            out["total_tangential_moves_saved"] = sum(r["tangential_moves_saved"] for r in runs)
            out["total_oob_reverted_groups"] = sum(r["oob_reverted_groups"] for r in runs)
            out["mean_delta_lat_rms"] = sum(r["delta_lat_rms"] for r in runs) / ns
            out["mean_realized_cosine_sim"] = sum(r["realized_cosine_sim"] for r in runs) / ns
            out["total_merge_wall_s"] = sum(r["merge_wall_s"] for r in runs)
        return out

    summaries = {k: _arm_summary(k, v) for k, v in arm_runs.items()}

    def _item_mean(arm_k: str, field: str) -> list[float]:
        runs = arm_runs[arm_k]
        ns = float(len(runs))
        return [sum(r[field][i] for r in runs) / ns for i in range(N_TEST_COUNTDOWN)]

    l1_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["L1_LoRA_ES_Uniform"]]
    l1_wt2_seeds = [r["wt2_test_nll"] for r in arm_runs["L1_LoRA_ES_Uniform"]]
    l2_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["L2_LoRA_ES_Laminar"]]
    l2_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["L2_LoRA_ES_Laminar"]]
    l2_wt2_seeds = [r["wt2_test_nll"] for r in arm_runs["L2_LoRA_ES_Laminar"]]
    m_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["L2_Merged_FTPIWL"]]
    m_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["L2_Merged_FTPIWL"]]
    m_wt2_seeds = [r["wt2_test_nll"] for r in arm_runs["L2_Merged_FTPIWL"]]

    l2_vs_a0_nll_d = [a0_gt_nll - c for c in l2_nll_seeds]
    l2_vs_a0_pass_d = [c - a0_te_pass for c in l2_pass_seeds]
    l1_vs_a0_nll_d = [a0_gt_nll - c for c in l1_nll_seeds]
    m_vs_a0_nll_d = [a0_gt_nll - c for c in m_nll_seeds]
    l2_vs_l1_nll_d = [b - c for b, c in zip(l1_nll_seeds, l2_nll_seeds)]
    l2_vs_l1_wt2_d = [b - c for b, c in zip(l1_wt2_seeds, l2_wt2_seeds)]

    s175b_e3_seeds = refs["s175b_e3_eggroll_laminar"]["seed_gt_nlls"]
    l2_vs_e3_nll_d = [b - c for b, c in zip(s175b_e3_seeds, l2_nll_seeds)]

    l1_item_nll = _item_mean("L1_LoRA_ES_Uniform", "test_item_gt_nlls")
    l2_item_nll = _item_mean("L2_LoRA_ES_Laminar", "test_item_gt_nlls")
    l2_item_pass = _item_mean("L2_LoRA_ES_Laminar", "test_item_passes")
    m_item_nll = _item_mean("L2_Merged_FTPIWL", "test_item_gt_nlls")

    l2_mean_gain = sum(l2_vs_a0_nll_d) / float(len(l2_vs_a0_nll_d))
    m_mean_gain = sum(m_vs_a0_nll_d) / float(len(m_vs_a0_nll_d))
    retention_frac = (m_mean_gain / l2_mean_gain) if l2_mean_gain > 1e-12 else 0.0

    tot_syn_all = quant_syn_05b + sum(summaries[k]["total_syndrome_errors"] for k in summaries)
    tot_oob_all = quant_oob_05b + sum(summaries[k]["total_oob_committed_groups"] for k in summaries)
    peak_vram_all_mib = max(peak_alloc_all, peak_resv_all)

    gate_inputs = {
        "total_secded_syndromes": tot_syn_all,
        "total_committed_oob_groups": tot_oob_all,
        "peak_vram_all_mib": peak_vram_all_mib,
        "l2_vs_a0_wt2_nll_delta": summaries["L2_LoRA_ES_Laminar"]["mean_wt2_test_nll"] - a0_wt2_nll,
        "l1_vs_a0_wt2_nll_delta": summaries["L1_LoRA_ES_Uniform"]["mean_wt2_test_nll"] - a0_wt2_nll,
        "l2_merged_vs_a0_wt2_nll_delta": summaries["L2_Merged_FTPIWL"]["mean_wt2_test_nll"] - a0_wt2_nll,
        "kg_l1_l2_vs_a0_nll_reduction": {
            "mean_reduction": l2_mean_gain,
            "seeds_beating_a0": sum(1 for d in l2_vs_a0_nll_d if d > 0.0),
            "n_seeds": len(l2_vs_a0_nll_d),
            "seed_p_2sided": exact_paired_sign_flip_p(l2_vs_a0_nll_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a0_gt_nlls, l2_item_nll)], seed=BOOTSTRAP_SEED + 1
            ),
        },
        "diag_l2_vs_a0_pass_gain": {
            "mean_gain": sum(l2_vs_a0_pass_d) / float(len(l2_vs_a0_pass_d)),
            "seeds_beating_a0": sum(1 for d in l2_vs_a0_pass_d if d > 0.0),
            "seed_p_2sided": exact_paired_sign_flip_p(l2_vs_a0_pass_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(a0_te_passes, l2_item_pass)], seed=BOOTSTRAP_SEED + 2
            ),
        },
        "kg_l2_l2_vs_l1_uniform": {
            "nll_reduction_l1_minus_l2": sum(l2_vs_l1_nll_d) / float(len(l2_vs_l1_nll_d)),
            "nll_seed_p_2sided": exact_paired_sign_flip_p(l2_vs_l1_nll_d),
            "nll_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(l1_item_nll, l2_item_nll)], seed=BOOTSTRAP_SEED + 3
            ),
            "wt2_reduction_l1_minus_l2": sum(l2_vs_l1_wt2_d) / float(len(l2_vs_l1_wt2_d)),
            "wt2_seed_p_2sided": exact_paired_sign_flip_p(l2_vs_l1_wt2_d),
            "l2_total_wall_train_s": summaries["L2_LoRA_ES_Laminar"]["total_wall_train_s"],
            "l1_total_wall_train_s": summaries["L1_LoRA_ES_Uniform"]["total_wall_train_s"],
            "l2_total_wall_unmerged_s": summaries["L2_LoRA_ES_Laminar"]["total_wall_s"],
            "l1_total_wall_s": summaries["L1_LoRA_ES_Uniform"]["total_wall_s"],
        },
        "kg_l3_merged_ftpiwl_retention": {
            "l2_vs_a0_mean_nll_reduction": l2_mean_gain,
            "merged_vs_a0_mean_nll_reduction": m_mean_gain,
            "retention_fraction": retention_frac,
            "merged_seeds_beating_a0": sum(1 for d in m_vs_a0_nll_d if d > 0.0),
            "merged_seed_p_2sided": exact_paired_sign_flip_p(m_vs_a0_nll_d),
            "merged_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a0_gt_nlls, m_item_nll)], seed=BOOTSTRAP_SEED + 4
            ),
            "merged_mean_pass_gain": sum(c - a0_te_pass for c in m_pass_seeds) / float(len(m_pass_seeds)),
            "merged_total_a16_flips": summaries["L2_Merged_FTPIWL"]["total_a16_lattice_flips"],
            "merged_total_oob_reverts": summaries["L2_Merged_FTPIWL"]["total_oob_reverted_groups"],
            "merged_total_tan_saved": summaries["L2_Merged_FTPIWL"]["total_tangential_moves_saved"],
        },
        "diag_l1_uniform_vs_a0_nll": {
            "mean_reduction": sum(l1_vs_a0_nll_d) / float(len(l1_vs_a0_nll_d)),
            "seeds_beating_a0": sum(1 for d in l1_vs_a0_nll_d if d > 0.0),
            "seed_p_2sided": exact_paired_sign_flip_p(l1_vs_a0_nll_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(a0_gt_nlls, l1_item_nll)], seed=BOOTSTRAP_SEED + 5
            ),
        },
        "diag_l2_vs_s175b_e3_nll": {
            "mean_reduction": sum(l2_vs_e3_nll_d) / float(len(l2_vs_e3_nll_d)),
            "seeds_beating_s175b_e3": sum(1 for d in l2_vs_e3_nll_d if d > 0.0),
            "seed_p_2sided": exact_paired_sign_flip_p(l2_vs_e3_nll_d),
        },
    }
    adjudication = evaluate_stage1_kill_gates(gate_inputs)

    compact_runs: dict[str, list[dict[str, Any]]] = {}
    for arm_k, runs in arm_runs.items():
        compact_runs[arm_k] = [
            {k: v for k, v in r.items() if k not in ("test_item_passes", "test_item_rewards", "test_item_gt_nlls")}
            for r in runs
        ]

    verdict_doc: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": prereg_sha,
        "bench_script_sha256": sha256_file_nofollow(Path(__file__).resolve(), "s175c_script"),
        "pinned_anchors_sha256": anchor_shas,
        "energy_power_status": ENERGY_CLAIM,
        "weights_inside_expedition": 0,
        "zero_backprop_activations": True,
        "gpu_pre_run": gpu_pre,
        "gpu_post_cleanup_torch_allocated_mib": post_alloc_mib,
        "total_wall_clock_s": total_wall_s,
        "within_10min_budget": total_wall_s <= WALL_CAP_S,
        "peak_vram_summary_mib": {
            "peak_allocated_mib": peak_alloc_all,
            "peak_reserved_mib": peak_resv_all,
            "overall_peak_vram_mib": peak_vram_all_mib,
            "cap_mib": VRAM_CAP_MIB,
        },
        "laminar_allocation": {
            "active_layers": lam_active,
            "frozen_layers": lam_frozen,
            "weights_24L": lam_weights,
            "s172_step_norm_rel_24L": s172_snr,
        },
        "phase0_train_only_calibration": {
            "cal_seed": CAL_ES_SEED,
            "cal_split_seed": CAL_SPLIT_SEED,
            "n_cal_items": N_CAL_COUNTDOWN,
            "a0_base_cal_gt_nll": a0_cal_nll,
            "prompt_kl_trust_cap": PROMPT_KL_TRUST_CAP,
            "selected_eta_uniform": eta_cal_uniform,
            "selected_eta_laminar": eta_cal_laminar,
            "uniform_grid_results": cal_log_uniform,
            "laminar_grid_results": cal_log_laminar,
        },
        "a0_base_3bpw_a16": {
            "fold_0b_max_fp32_err": fold_err_05b,
            "quant_syndrome_errors": quant_syn_05b,
            "quant_oob_groups": quant_oob_05b,
            "quant_oob_fallbacks": quant_fb_05b,
            "test_exact_pass_rate": a0_te_pass,
            "test_verifier_reward": a0_te_rew,
            "test_verified_gt_nll": a0_gt_nll,
            "wt2_test_nll": a0_wt2_nll,
            "wt2_test_ppl": a0_wt2_ppl,
            "s175_gt_nll_abs_diff": nll_parity_err,
            "s175_wt2_nll_abs_diff": wt2_parity_err,
        },
        "prior_tracks_pinned": {
            "s175_a4_full_es": refs["s175_a4_full_es"],
            "s175b_e3_eggroll_laminar": refs["s175b_e3_eggroll_laminar"],
        },
        "qwen05b_arm_summaries": summaries,
        "qwen05b_seed_runs": compact_runs,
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
        f"\n[S175c COMPLETE] Verdict={verdict_doc['overall_stage1_verdict']} | "
        f"KG-L1={verdict_doc['kill_gates']['KG-L1']['verdict']} | "
        f"KG-L2={verdict_doc['kill_gates']['KG-L2']['verdict']} | "
        f"KG-L3={verdict_doc['kill_gates']['KG-L3']['verdict']} | "
        f"PeakVRAM={peak_vram_all_mib:.1f} MiB | Wall={total_wall_s:.1f}s",
        flush=True,
    )
    return verdict_doc


def render_stage1_report(doc: dict[str, Any]) -> str:
    """Render concise, Law-4 honest STAGE1_REPORT.md directly from verified STAGE1_VERDICT.json."""
    kg = doc["kill_gates"]
    s05 = doc["qwen05b_arm_summaries"]
    a0 = doc["a0_base_3bpw_a16"]
    prior = doc["prior_tracks_pinned"]
    st = doc["statistical_comparisons"]
    pv = doc["peak_vram_summary_mib"]
    cal = doc["phase0_train_only_calibration"]

    k1 = st["kg_l1_l2_vs_a0_nll_reduction"]
    k2 = st["kg_l2_l2_vs_l1_uniform"]
    k3 = st["kg_l3_merged_ftpiwl_retention"]

    lines = [
        "# Track S175c (`EXP-Q55c`) — Zero-Backprop Subspace-Locked `LoRA-ES` on Frozen `SiliQuant A_16` + `S172` Laminar + `S173` `FT_PIWL` Merge Stage-1 Report",
        "",
        f"- **Track / Queue / Preregistration:** `{doc['track_id']}` / `{doc['queue_id']}` / `{doc['prereg_id']}` (`SHA-256: {doc['prereg_sha256']}`)",
        f"- **Overall Stage-1 Disposition:** **`{doc['overall_stage1_verdict']}`** (`passed={doc['passed_gates']}`, `killed={doc['killed_gates']}`)",
        f"- **Hardware & Governance:** `{doc['gpu_pre_run']['name']}` (`{doc['gpu_pre_run']['memory_total_mib']} MiB`), overall peak VRAM **`{pv['overall_peak_vram_mib']:.1f} MiB`** (`{pv['overall_peak_vram_mib']/1024.0:.2f} GiB < 6.5 GiB`), wall-clock **`{doc['total_wall_clock_s']:.1f} s`** (`{doc['total_wall_clock_s']/60.0:.2f} min`, `within_10min_budget={doc['within_10min_budget']}`), `0` backprop activations, `WEIGHTS = 0` inside `expedition/`, `energy_power_status = {doc['energy_power_status']}`.",
        f"- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: {doc['payload_sha256']}`)",
        "",
        "---",
        "",
        "## 1. Law-4 Programmatic Kill-Gate Scorecard",
        "",
        "| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |",
        "|---|---|---|---|",
        (
            f"| **`KG-L1`** (Beat `A0_Base` with `0 B` Backprop!) | `L2_LoRA_ES_Laminar` strictly beats `A0_Base` (`0.7882` GT NLL) across `>= 5/7` seeds & 95% item CI `> 0`, WT2 drift `<= +0.15`, `0` SECDED, `< 6.5 GiB` | "
            f"GT NLL reduction vs `A0`: **`{k1['mean_reduction']:+.4f}` nats** (`{k1['seeds_beating_a0']}/7` seeds, `p_seed={k1['seed_p_2sided']:.5f}`, item 95% CI `[{k1['item_boot']['ci95_lo']:+.4f}, {k1['item_boot']['ci95_hi']:+.4f}]`); "
            f"WT2 delta `{st['l2_vs_a0_wt2_nll_delta']:+.4f}` nats; `syn={st['total_secded_syndromes']}`, `oob={st['total_committed_oob_groups']}`, peak `{pv['overall_peak_vram_mib']:.1f} MiB` | "
            f"**`{kg['KG-L1']['verdict']}`** |"
        ),
        (
            f"| **`KG-L2`** (`Laminar` beats/matches `Uniform` at lower compute) | `L2` beats/matches `L1` on GT NLL & WT2 NLL (`<= 0.005` tol) with strictly lower train & unmerged wall time | "
            f"GT NLL delta (`L1 - L2`): **`{k2['nll_reduction_l1_minus_l2']:+.4f}` nats** (`p_seed={k2['nll_seed_p_2sided']:.5f}`); "
            f"WT2 delta (`L1 - L2`): `{k2['wt2_reduction_l1_minus_l2']:+.4f}` nats; "
            f"Train wall: `{k2['l2_total_wall_train_s']:.1f} s` vs `{k2['l1_total_wall_train_s']:.1f} s`; "
            f"Arm wall: `{k2['l2_total_wall_unmerged_s']:.1f} s` vs `{k2['l1_total_wall_s']:.1f} s` | "
            f"**`{kg['KG-L2']['verdict']}`** |"
        ),
        (
            f"| **`KG-L3`** (`FT_PIWL` Single-Shot Merge Retention) | Merging `L2` back into pure `SiliQuant A_16` (`+0 B`) retains `>= 50%` of `L2` GT NLL gain over `A0_Base`, WT2 drift `<= +0.15`, `0` SECDED, `0` OOB | "
            f"Merged GT NLL reduction vs `A0`: **`{k3['merged_vs_a0_mean_nll_reduction']:+.4f}` nats** vs `L2` `{k3['l2_vs_a0_mean_nll_reduction']:+.4f}` nats (**`{100*k3['retention_fraction']:.1f}%`** retention, `{k3['merged_seeds_beating_a0']}/7` seeds); "
            f"WT2 delta `{st['l2_merged_vs_a0_wt2_nll_delta']:+.4f}` nats; flips `{k3['merged_total_a16_flips']:,}`, tan_saved `{k3['merged_total_tan_saved']:,}`, rev `{k3['merged_total_oob_reverts']:,}` | "
            f"**`{kg['KG-L3']['verdict']}`** |"
        ),
        "",
        "---",
        "",
        "## 2. Apple-to-Apple Held-Out `128`-Item Countdown & WikiText-2 Comparison (`n = 7` Seeds, `<= 128` Evals/Seed)",
        "",
        "| Arm | Active Subspace (`d`) | Adapter Footprint | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | Peak VRAM Alloc/Resv (`MiB`) | Wall (`s`) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| **`A0_Base`** (`3.0 bpw` `A_16`, `0` ES) | `0` | `+0 B` | `{100*a0['test_exact_pass_rate']:.2f}%` | `{a0['test_verifier_reward']:.4f}` | `{a0['test_verified_gt_nll']:.4f}` | `{a0['wt2_test_nll']:.4f}` (`{a0['wt2_test_ppl']:.2f}`) | — | — |",
        f"| **`S175_A4_FullES`** (Pinned `S175`) | `179M` | `+0 B` | `{100*prior['s175_a4_full_es']['mean_test_exact_pass_rate']:.2f}%` | — | `{prior['s175_a4_full_es']['mean_test_verified_gt_nll']:.4f}` | `{prior['s175_a4_full_es']['mean_wt2_test_nll']:.4f}` (`{prior['s175_a4_full_es']['mean_wt2_test_ppl']:.2f}`) | `3145.6 / 3650.0` | `{prior['s175_a4_full_es']['total_wall_s']:.1f}` |",
        f"| **`S175b_E3_EGGROLL`** (Pinned `S175b`) | `179M` (rank-1) | `+0 B` | `{100*prior['s175b_e3_eggroll_laminar']['mean_test_exact_pass_rate']:.2f}%` | `{prior['s175b_e3_eggroll_laminar']['mean_test_verifier_reward']:.4f}` | `{prior['s175b_e3_eggroll_laminar']['mean_test_verified_gt_nll']:.4f}` | `{prior['s175b_e3_eggroll_laminar']['mean_wt2_test_nll']:.4f}` (`{prior['s175b_e3_eggroll_laminar']['mean_wt2_test_ppl']:.2f}`) | `3840.7 / 4600.0` | `{prior['s175b_e3_eggroll_laminar']['total_wall_s']:.1f}` |",
    ]
    for arm_k, d_lbl in (
        ("L1_LoRA_ES_Uniform", "`540,672` (`24L`)"),
        ("L2_LoRA_ES_Laminar", "`270,336` (`12L`)"),
        ("L2_Merged_FTPIWL", "`22.0M` `A_16` (`12L`)"),
    ):
        s = s05[arm_k]
        fp_lbl = "`+0 B`" if s["adapter_state_mib_fp32"] == 0.0 else f"`+{s['adapter_state_mib_fp32']:.2f} MiB`"
        lines.append(
            f"| **`{arm_k}`** | {d_lbl} | {fp_lbl} | `{100*s['mean_test_exact_pass_rate']:.2f}%` | `{s['mean_test_verifier_reward']:.4f}` | "
            f"`{s['mean_test_verified_gt_nll']:.4f}` | `{s['mean_wt2_test_nll']:.4f}` (`{s['mean_wt2_test_ppl']:.2f}`) | "
            f"`{s['max_peak_vram_allocated_mib']:.1f} / {s['max_peak_vram_reserved_mib']:.1f}` | `{s['total_wall_s']:.1f}` |"
        )
    lines.extend(
        [
            "",
            f"- **Exact `A0_Base` Parity with `Track S175`/`S175b`:** `|d_GT_NLL| = {a0['s175_gt_nll_abs_diff']:.2e}`, `|d_WT2_NLL| = {a0['s175_wt2_nll_abs_diff']:.2e}`.",
            f"- **Phase-0 Train-Only Calibration (`32`-item disjoint `cal_ds`, `A0` `cal_nll = {cal['a0_base_cal_gt_nll']:.4f}`, `prompt_kl <= {cal['prompt_kl_trust_cap']}`):** Selected `eta_uniform = {cal['selected_eta_uniform']}`, `eta_laminar = {cal['selected_eta_laminar']}`.",
            "",
            "---",
            "",
            "## 3. Phase-0 Train-Only Calibration Grid (Disjoint `cal_ds`, Zero Test/WT2 Touch)",
            "",
            "| Arm Scope | `eta` | `cal_ds` GT NLL | Delta vs `A0` `cal` | `train_ds` GT NLL | Prompt KL to `A0` | Accepted Steps | `Delta_W` RMS | Evals |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for fam, rows in (("Uniform_24L", cal["uniform_grid_results"]), ("Laminar_12L", cal["laminar_grid_results"])):
        for r in rows:
            lines.append(
                f"| `{fam}` | `{r['eta']}` | `{r['cal_gt_nll']:.4f}` | `{r['cal_nll_delta_vs_a0']:+.4f}` | "
                f"`{r['train_gt_nll']:.4f}` | `{r['train_prompt_kl_to_a0']:.4f}` | `{r['accepted_total_steps']}/{N_ITERS_05B}` | "
                f"`{r['delta_w_rms']:.4f}` | `{r['eval_count']}` |"
            )
    lines.extend(["", "---", "", "## 4. Pinned Anchor Provenance (`SHA-256` Verified on Disk)", ""])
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
        prog="s175c_lora_es_stage1.py",
        description="Track S175c (EXP-Q55c) Zero-Backprop Subspace-Locked LoRA-ES Stage-1",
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
    except S175cError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
