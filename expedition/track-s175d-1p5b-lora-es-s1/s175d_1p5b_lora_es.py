#!/usr/bin/env python3
"""Track S175d (`EXP-Q55d`, `PREREG-W22-1P5B-LORA-ES`) — Scaling Zero-Backprop
Subspace-Locked Continuous FP32 LoRA-ES to Full 28/28L Qwen2.5-1.5B-Siliquant-A16-BlockH4
Strictly < 6.5 GiB VRAM + Portal 216 [0.45N, 0.60N] Mid-Stack vs Uniform Ablation
on Live RTX 3080 (`sm_86`).

Directly scales the first-ever zero-backprop strict 7/7-seed victory on SiliQuant A_16
(Track S175c `EXP-Q55c`: 2.76 GiB VRAM, +0.0527 nats, +35.5% verifier reward on 0.5B)
to full 28/28L `Qwen2.5-1.5B-Siliquant-A16-BlockH4` (81,887,232 A_16 blocks, 0 syndromes)
where standard BPTT OOMs on 8 GiB consumer GPUs, and tests the S175c x Portal 216
mid-stack + upper routing band hypothesis (`layers 10..23`, 14/28L) vs full 28/28L uniform:
  - `B0_Base_1p5B`: Frozen 28/28L `Qwen2.5-1.5B-Siliquant-A16-BlockH4` baseline.
  - `B1_LoRA_ES_Uniform_28L`: r=4 FP32 symmetric zero-residual LoRA-ES across all 28/28L
    (112 linears, d=1,089,536, 8.31 MiB < 10 MiB sidecar, <= 57 evals/seed, 5 seeds).
  - `B2_LoRA_ES_MidStack_P216`: Same r=4 FP32 LoRA-ES restricted to Portal 216
    `[0.45N, 0.60N]` mid-stack + upper routing band `layers 10..23` (14/28L, 56 linears,
    d=544,768, 4.16 MiB sidecar, uniform m_l = 1.0, AB/BA thermal-interleaved with B1).

Governance & Stage-1 Discipline:
  - Locked preregistration `PREREG_W22_1P5B_LORA_ES.json` verified by SHA-256 before GPU run.
  - Real cached local weights ONLY (`WEIGHTS=0` inside `expedition/`).
  - Energy disclosure: `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero watt/joule claims).
  - Zero bare asserts; strictly seeded RNG; `< 6.5 GiB` VRAM; `<= 12 min` cap; idle `< 50 MiB`.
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
HF_RELEASES_DIR = Path(os.environ.get("ALETHEIA_HF_RELEASES", str(HOME_DIR / "hf-releases")))

PREREG_PATH = TRACK_DIR / "PREREG_W22_1P5B_LORA_ES.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

SILIQUANT_15B_DIR = HF_RELEASES_DIR / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
WIKITEXT2_TEST_PQ = (
    HF_HUB_CACHE
    / "datasets--Salesforce--wikitext"
    / "snapshots"
    / "b08601e04326c79dfdd32d625aee71d232d685c3"
    / "wikitext-2-raw-v1"
    / "test-00000-of-00001.parquet"
)

SCHEMA_VERDICT = "aletheia.s175d.stage1_1p5b_lora_es_verdict.v1"
SCHEMA_SELFTEST = "aletheia.s175d.cpu_selftest.v1"
TRACK_ID = "TRACK-S175D"
PREREG_ID = "PREREG-W22-1P5B-LORA-ES"
QUEUE_ID = "EXP-Q55d"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

# Locked hyperparameters (verbatim match with PREREG_W22_1P5B_LORA_ES.json)
SEEDS_15B = (1751, 1752, 1753, 1754, 1755)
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

# Architecture & Portal 216 mid-stack + upper routing band constants (Qwen2.5-1.5B: 28L)
N_LAYERS_15B = 28
HIDDEN_SIZE_15B = 1536
KV_SIZE_15B = 256
INTERMEDIATE_SIZE_15B = 8960
N_QUANT_LINEARS_15B = 196
N_A16_BLOCKS_15B = 81887232
MIDSTACK_P216_LAYERS = (10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23)
FROZEN_EDGE_LAYERS = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24, 25, 26, 27)
MODEL_SAFETENSORS_SHA256 = "3dce94e402ce4a23c36a47d0a1187b5f7242ddb5c87a09d27925c048822d97a4"

# LoRA-ES subspace & budget constants (strictly <= 128 evals/seed, < 10 MiB sidecar)
LORA_TARGET_SUFFIXES = (
    ".self_attn.q_proj",
    ".self_attn.k_proj",
    ".self_attn.v_proj",
    ".self_attn.o_proj",
)
LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(2.0 * float(LORA_RANK))
N_ITERS_15B = 4
N_CAL_ITERS_15B = 3
N_PAIRS_15B = 6
MAX_EVALS_PER_SEED = 128
SIGMA_EVAL = 0.003

ETA_GRID = (0.0005, 0.001, 0.002)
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

# Hard governance & kill-gate caps
VRAM_CAP_MIB = 6656.0
WALL_CAP_S = 720.0
SIDECAR_CAP_MIB = 10.0
WT2_MAX_REGRESSION_NATS = 0.15
KG2_MIN_RETENTION = 0.75
MAX_FILE_BYTES = 32 * 1024 * 1024

PINNED_ANCHOR_PATHS: dict[str, Path] = {
    "portal216_dossier": EXPEDITION_DIR / "portal_batch_216_222" / "DOSSIER_P216_P219_P220.md",
    "portal216_interpose": EXPEDITION_DIR / "portal_batch_216_222" / "INTERPOSE_P216.json",
    "s171_stage1_verdict": EXPEDITION_DIR / "track-s171-inference-velocity-stage1" / "STAGE1_VERDICT.json",
    "s172_exp_q63a_results": EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "exp_q63a_results.json",
    "s172_stage1_verdict": EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "STAGE1_VERDICT.json",
    "s175_stage1_verdict": EXPEDITION_DIR / "track-s175-sovereign-pt-stage1" / "STAGE1_VERDICT.json",
    "s175b_stage1_verdict": EXPEDITION_DIR / "track-s175b-eggroll-es-stage1" / "STAGE1_VERDICT.json",
    "s175c_bench_script": EXPEDITION_DIR / "track-s175c-lora-es-stage1" / "s175c_lora_es_stage1.py",
    "s175c_prereg": EXPEDITION_DIR / "track-s175c-lora-es-stage1" / "PREREG_W22_LORA_ES.json",
    "s175c_stage1_report": EXPEDITION_DIR / "track-s175c-lora-es-stage1" / "STAGE1_REPORT.md",
    "s175c_stage1_verdict": EXPEDITION_DIR / "track-s175c-lora-es-stage1" / "STAGE1_VERDICT.json",
    "siliquant_1p5b_receipt": SILIQUANT_15B_DIR / "siliquant_verification_receipt.json",
}

COUNTDOWN_HEADER = (
    "Reach the target using each number at most once with +, -, *.\n"
    "Numbers: [3, 5, 2], Target: 13 -> 3 * 5 - 2\n"
    "Numbers: [4, 6, 3], Target: 30 -> (4 + 6) * 3\n"
    "Numbers: [9, 2, 7], Target: 11 -> 9 * 2 - 7\n"
)


class S175dError(ValueError):
    """Fail-closed typed error for Track S175d Stage-1 verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S175dError(code, message)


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
        raise S175dError("SYMLINK_OR_DIR_ERROR", f"{label}: {exc}") from exc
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
    except S175dError:
        raise
    except OSError as exc:
        raise S175dError("READ_ERROR", f"{label}: {exc}") from exc
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def sha256_large_file_nofollow(path_obj: Path, label: str) -> str:
    """Streamed SHA-256 for large read-only external weight files outside expedition/."""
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
        h = hashlib.sha256()
        while True:
            ch = os.read(fd, 4 * 1024 * 1024)
            if not ch:
                break
            h.update(ch)
        return h.hexdigest()
    except S175dError:
        raise
    except OSError as exc:
        raise S175dError("READ_ERROR", f"{label}: {exc}") from exc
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
            raise S175dError("STAT_ERROR", f"{label}: {exc}") from exc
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
        raise S175dError("INVALID_UTF8", f"{label}: {exc}") from exc

    def _reject_const(tok: str) -> Any:
        raise S175dError("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S175dError:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S175dError("JSON_SYNTAX", f"{label}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def sha256_file_nofollow(path_obj: Path, label: str) -> str:
    return hashlib.sha256(strict_read_bytes_nofollow(path_obj, label)).hexdigest()


def verify_pinned_anchors() -> tuple[str, dict[str, str], dict[str, Any]]:
    """Verify locked PREREG_W22_1P5B_LORA_ES.json and all 12 pinned anchor SHA-256s."""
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


def load_pinned_s175c_reference() -> dict[str, Any]:
    """Load exact pinned Track S175c 0.5B reference metrics for cross-scale comparison."""
    raw_175c = strict_read_bytes_nofollow(PINNED_ANCHOR_PATHS["s175c_stage1_verdict"], "s175c_stage1_verdict")
    doc_175c = parse_json_bytes_strict(raw_175c, "s175c_stage1_verdict")
    a0 = doc_175c["a0_base_3bpw_a16"]
    l1 = doc_175c["qwen05b_arm_summaries"]["L1_LoRA_ES_Uniform"]
    l2 = doc_175c["qwen05b_arm_summaries"]["L2_LoRA_ES_Laminar"]
    return {
        "a0_base_gt_nll": float(a0["test_verified_gt_nll"]),
        "a0_base_pass1": float(a0["test_exact_pass_rate"]),
        "a0_base_verifier_reward": float(a0["test_verifier_reward"]),
        "a0_base_wt2_nll": float(a0["wt2_test_nll"]),
        "l1_uniform_24l_gt_nll": float(l1["mean_test_verified_gt_nll"]),
        "l1_uniform_24l_gain_nats": float(a0["test_verified_gt_nll"]) - float(l1["mean_test_verified_gt_nll"]),
        "l1_uniform_24l_pass1": float(l1["mean_test_exact_pass_rate"]),
        "l1_uniform_24l_verifier_reward": float(l1["mean_test_verifier_reward"]),
        "l1_uniform_24l_wt2_nll": float(l1["mean_wt2_test_nll"]),
        "l1_uniform_24l_wt2_delta": float(l1["mean_wt2_test_nll"]) - float(a0["wt2_test_nll"]),
        "l2_laminar_12l_gt_nll": float(l2["mean_test_verified_gt_nll"]),
        "l2_laminar_12l_gain_nats": float(a0["test_verified_gt_nll"]) - float(l2["mean_test_verified_gt_nll"]),
        "peak_vram_05b_mib": float(doc_175c["peak_vram_summary_mib"]["overall_peak_vram_mib"]),
    }


# =============================================================================
# Pure-Q Exact A_16 [16, 11, 4] Extended Hamming SECDED & LoRA-ES Operators
# =============================================================================


def verify_a16_block_int(block16: Sequence[int]) -> int:
    _require(len(block16) == 16, "BAD_A16_LEN", f"expected 16 coords, got {len(block16)}")
    bits = [int(v) & 1 for v in block16]
    p0 = sum(bits) & 1
    s0 = sum(bits[i] for i in range(1, 16, 2)) & 1
    s1 = sum(bits[i] for i in (2, 3, 6, 7, 10, 11, 14, 15)) & 1
    s2 = sum(bits[i] for i in (4, 5, 6, 7, 12, 13, 14, 15)) & 1
    s3 = sum(bits[i] for i in range(8, 16)) & 1
    return 0 if (p0 | s0 | s1 | s2 | s3) == 0 else 1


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

    a0 = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)], math.sqrt(float(k)))
    b0_t = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(r)], math.sqrt(float(m)))
    b0 = [[b0_t[c][i] for c in range(r)] for i in range(m)]

    da = [[rng.gauss(0.0, 0.05) for _ in range(k)] for _ in range(r)]
    db = [[rng.gauss(0.0, 0.05) for _ in range(r)] for _ in range(m)]
    x = [rng.gauss(0.0, 1.0) for _ in range(k)]

    def _matvec_delta(da_m: list[list[float]], db_m: list[list[float]], vec_x: list[float]) -> list[float]:
        ax_tot = [sum((a0[a][j] + da_m[a][j]) * vec_x[j] for j in range(k)) for a in range(r)]
        ax_da = [sum(da_m[a][j] * vec_x[j] for j in range(k)) for a in range(r)]
        return [
            s_lora * (sum(db_m[i][a] * ax_tot[a] for a in range(r)) + sum(b0[i][a] * ax_da[a] for a in range(r)))
            for i in range(m)
        ]

    zero_y = _matvec_delta([[0.0] * k for _ in range(r)], [[0.0] * r for _ in range(m)], x)
    zero_err = max(abs(v) for v in zero_y)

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

    lin_ms_sum = 0.0
    quad_ms_sum = 0.0
    anti_quad_err = 0.0
    for _ in range(n_samples):
        ea = [[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)]
        eb = [[rng.gauss(0.0, 1.0) for _ in range(r)] for _ in range(m)]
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
# Verifiable Pure-Python Countdown Benchmark & Exact Statistical Tests
# =============================================================================


def build_countdown_split_with_gt(
    n_items: int, seed: int, exclude_keys: set[tuple[tuple[int, ...], int]]
) -> list[tuple[list[int], int, str]]:
    """Deterministic verifiable Countdown split (exact Track S175/S175b/S175c bit-identical generator)."""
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
    """Strict non-differentiable AST verifier for Countdown expressions (exact S167/S175/S175c semantics)."""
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


def exact_paired_sign_flip_p_1sided(diffs: Sequence[float]) -> float:
    """Exact one-sided (upper-tail > 0) paired sign-flip p-value over all 2^n patterns (exact Fraction)."""
    n = len(diffs)
    _require(1 <= n <= 16, "BAD_PERM_N", f"exact sign-flip requires 1<=n<=16, got {n}")
    q_diffs = [Fraction(repr(float(d))) for d in diffs]
    obs = sum(q_diffs, Fraction(0, 1))
    extreme = 0
    total = 1 << n
    for mask in range(total):
        s = Fraction(0, 1)
        for i, d in enumerate(q_diffs):
            s = s + (d if ((mask >> i) & 1) == 0 else -d)
        if s >= obs:
            extreme += 1
    return float(Fraction(extreme, total))


def exact_paired_sign_flip_p_2sided(diffs: Sequence[float]) -> float:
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
    """Strictly programmatic Law-4 adjudication of KG-1p5B-1 and KG-1p5B-2."""
    tot_syn = int(metrics["total_secded_syndromes"])
    peak_vram_all = float(metrics["peak_vram_all_mib"])
    zero_bwd = bool(metrics["zero_backprop_activations"])

    vram_ok = peak_vram_all < VRAM_CAP_MIB
    secded_ok = tot_syn == 0

    b1 = metrics["b1_vs_b0_nll_reduction"]
    b2 = metrics["b2_vs_b0_nll_reduction"]
    b1_wt2_delta = float(metrics["b1_vs_b0_wt2_nll_delta"])
    b2_wt2_delta = float(metrics["b2_vs_b0_wt2_nll_delta"])
    b1_adapter_mib = float(metrics["b1_adapter_state_mib"])
    b2_adapter_mib = float(metrics["b2_adapter_state_mib"])

    b1_gain = float(b1["mean_reduction"])
    b2_gain = float(b2["mean_reduction"])

    b1_strict_victory = (
        vram_ok
        and secded_ok
        and zero_bwd
        and b1_adapter_mib < SIDECAR_CAP_MIB
        and b1_wt2_delta <= WT2_MAX_REGRESSION_NATS
        and b1_gain > 0.0
        and int(b1["seeds_beating_b0"]) == len(SEEDS_15B)
        and bool(b1["item_boot"]["ci95_strictly_positive"])
    )
    b2_strict_victory = (
        vram_ok
        and secded_ok
        and zero_bwd
        and b2_adapter_mib < SIDECAR_CAP_MIB
        and b2_wt2_delta <= WT2_MAX_REGRESSION_NATS
        and b2_gain > 0.0
        and int(b2["seeds_beating_b0"]) == len(SEEDS_15B)
        and bool(b2["item_boot"]["ci95_strictly_positive"])
    )
    kg1_pass = b1_strict_victory or b2_strict_victory

    k2 = metrics["kg_1p5b_2_b2_vs_b1_efficiency"]
    retention_frac = float(k2["b2_over_b1_gain_retention"])
    retention_ge_75 = (b1_gain > 0.0) and (b2_gain > 0.0) and (retention_frac >= KG2_MIN_RETENTION)
    b2_lower_wt2 = (b2_wt2_delta < b1_wt2_delta) and (b2_wt2_delta <= WT2_MAX_REGRESSION_NATS)
    b2_lower_train_wall = float(k2["b2_total_wall_train_s"]) < float(k2["b1_total_wall_train_s"])
    b2_lower_arm_wall = float(k2["b2_total_wall_s"]) < float(k2["b1_total_wall_s"])
    kg2_pass = vram_ok and secded_ok and zero_bwd and retention_ge_75 and b2_lower_wt2 and b2_lower_train_wall and b2_lower_arm_wall

    gates = {
        "KG-1p5B-1": {
            "verdict": "PASS" if kg1_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_syndromes": secded_ok,
            "zero_backprop_activations": zero_bwd,
            "b1_uniform_strict_5of5_victory": b1_strict_victory,
            "b2_midstack_strict_5of5_victory": b2_strict_victory,
        },
        "KG-1p5B-2": {
            "verdict": "PASS" if kg2_pass else "KILL_FALSIFIED",
            "vram_under_65gib": vram_ok,
            "zero_secded_syndromes": secded_ok,
            "b2_retains_ge_75pct_of_b1_gain": retention_ge_75,
            "b2_strictly_lower_wt2_drift": b2_lower_wt2,
            "b2_train_wall_lt_b1": b2_lower_train_wall,
            "b2_arm_wall_lt_b1": b2_lower_arm_wall,
        },
    }
    passed_list = [k for k, v in gates.items() if v["verdict"] == "PASS"]
    killed_list = [k for k, v in gates.items() if v["verdict"] != "PASS"]
    if len(passed_list) == 2:
        overall = "PROMOTE_TO_STAGE2"
    elif len(passed_list) == 1:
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
    s175c_ref = load_pinned_s175c_reference()

    # 1) Exact [16, 11, 4] Extended Hamming SECDED positive & negative controls
    valid_blk = [2] * 16
    corrupt_blk = [3] + [2] * 15
    _require(verify_a16_block_int(valid_blk) == 0, "A16_VALID_FAIL", "valid block rejected")
    _require(verify_a16_block_int(corrupt_blk) == 1, "A16_CORRUPT_FAIL", "corrupt block missed")

    # 2) Symmetric zero-residual LoRA-ES algebraic & variance identities
    lora_id = verify_lora_es_subspace_identities_py(m=8, k=12, r=LORA_RANK, sigma=SIGMA_EVAL, n_samples=400)

    # 3) Exact Qwen2.5-1.5B parameter counts & A_16 block count matching preregistration
    d_per_layer = LORA_RANK * (
        (HIDDEN_SIZE_15B + HIDDEN_SIZE_15B)
        + (KV_SIZE_15B + HIDDEN_SIZE_15B)
        + (KV_SIZE_15B + HIDDEN_SIZE_15B)
        + (HIDDEN_SIZE_15B + HIDDEN_SIZE_15B)
    )
    d_uniform = N_LAYERS_15B * d_per_layer
    d_midstack = len(MIDSTACK_P216_LAYERS) * d_per_layer
    sidecar_uni_mib = (2.0 * float(d_uniform) * 4.0) / 1048576.0
    sidecar_mid_mib = (2.0 * float(d_midstack) * 4.0) / 1048576.0
    weights_per_layer = (
        2 * HIDDEN_SIZE_15B * HIDDEN_SIZE_15B
        + 2 * KV_SIZE_15B * HIDDEN_SIZE_15B
        + 3 * INTERMEDIATE_SIZE_15B * HIDDEN_SIZE_15B
    )
    n_a16_blocks = (N_LAYERS_15B * weights_per_layer) // 16
    _require(n_a16_blocks == N_A16_BLOCKS_15B, "A16_BLOCKS_MISMATCH", f"{n_a16_blocks} != {N_A16_BLOCKS_15B}")
    _require(
        d_uniform == prereg["lora_es_protocol_1p5b"]["d_lora_uniform_28L"]
        and d_midstack == prereg["lora_es_protocol_1p5b"]["d_lora_midstack_p216_14L"],
        "D_LORA_MISMATCH",
        f"uniform={d_uniform} midstack={d_midstack}",
    )
    _require(sidecar_uni_mib < SIDECAR_CAP_MIB and sidecar_mid_mib < SIDECAR_CAP_MIB, "SIDECAR_OVER_10MIB", "sidecar >= 10 MiB")
    _require(
        set(MIDSTACK_P216_LAYERS) | set(FROZEN_EDGE_LAYERS) == set(range(N_LAYERS_15B))
        and len(set(MIDSTACK_P216_LAYERS) & set(FROZEN_EDGE_LAYERS)) == 0,
        "LAYER_PARTITION_FAIL",
        "midstack and frozen layers must partition 0..27",
    )

    # 4) MaxRL verifier-weighted clipped ratio + KL-17 + exact 5-seed sign-flip p = 0.03125
    sig_zero = compute_maxrl_verifier_signal_py([1.0, 0.2], [-1.0, -1.0], [-1.0, -1.0], n_group=2)
    sig_pos = compute_maxrl_verifier_signal_py([1.0, 0.2], [-0.5, -1.0], [-1.0, -1.0], n_group=2)
    sig_neg = compute_maxrl_verifier_signal_py([1.0, 0.2], [-1.5, -1.0], [-1.0, -1.0], n_group=2)
    sig_clip = compute_maxrl_verifier_signal_py([1.0, 0.0], [10.0, -1.0], [-1.0, -1.0], n_group=2)
    _require(abs(sig_zero) < 1e-12 and sig_pos > 0.0 and sig_neg < 0.0, "MAXRL_SIGN_FAIL", "MaxRL sign check")
    _require(abs(sig_clip - (0.5 * 2.0 - 0.5 * 1.0) / 2.0) < 1e-12, "MAXRL_CLIP_FAIL", "MaxRL clip check")

    lp_a = _log_softmax_py([2.0, 0.0] + [-2.0] * 15)
    lp_b = _log_softmax_py([0.0, 2.0] + [-2.0] * 15)
    _require(kl_div_17_py(lp_a, lp_a) < 1e-12 and kl_div_17_py(lp_a, lp_b) > 0.5, "KL17_CHECK_FAIL", "KL17 failed")

    p1_5of5 = exact_paired_sign_flip_p_1sided([0.05, 0.04, 0.03, 0.02, 0.01])
    p2_5of5 = exact_paired_sign_flip_p_2sided([0.05, 0.04, 0.03, 0.02, 0.01])
    _require(abs(p1_5of5 - 0.03125) < 1e-12 and abs(p2_5of5 - 0.0625) < 1e-12, "P_SEED_5OF5_FAIL", f"{p1_5of5} / {p2_5of5}")

    # 5) 4-way strictly disjoint Countdown splits (bit-identical to S175/S175b/S175c)
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = build_countdown_split_with_gt(N_TRAIN_COUNTDOWN, TRAIN_SPLIT_SEED, demo_keys)
    train_keys = {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = build_countdown_split_with_gt(N_TEST_COUNTDOWN, TEST_SPLIT_SEED, demo_keys | train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    cal_ds = build_countdown_split_with_gt(N_CAL_COUNTDOWN, CAL_SPLIT_SEED, demo_keys | train_keys | test_keys)
    cal_keys = {(tuple(sorted(n)), t) for n, t, _ in cal_ds}
    _require(len(train_keys & test_keys) == 0, "OVERLAP_TR_TE", "train/test overlap")
    _require(len(cal_keys & (demo_keys | train_keys | test_keys)) == 0, "OVERLAP_CAL", "cal overlap")
    test_split_sha = hashlib.sha256(
        canonical_json_bytes([[n, t, g] for n, t, g in test_ds])
    ).hexdigest()

    # 6) Programmatic kill-gate falsification, partial, and pass branches
    synth_fail = evaluate_stage1_kill_gates(
        {
            "total_secded_syndromes": 0,
            "peak_vram_all_mib": 4800.0,
            "zero_backprop_activations": True,
            "b1_vs_b0_wt2_nll_delta": 0.20,
            "b2_vs_b0_wt2_nll_delta": 0.18,
            "b1_adapter_state_mib": sidecar_uni_mib,
            "b2_adapter_state_mib": sidecar_mid_mib,
            "b1_vs_b0_nll_reduction": {
                "mean_reduction": -0.01,
                "seeds_beating_b0": 2,
                "item_boot": {"ci95_strictly_positive": False},
            },
            "b2_vs_b0_nll_reduction": {
                "mean_reduction": -0.02,
                "seeds_beating_b0": 1,
                "item_boot": {"ci95_strictly_positive": False},
            },
            "kg_1p5b_2_b2_vs_b1_efficiency": {
                "b2_over_b1_gain_retention": 0.0,
                "b2_total_wall_train_s": 120.0,
                "b1_total_wall_train_s": 100.0,
                "b2_total_wall_s": 150.0,
                "b1_total_wall_s": 130.0,
            },
        }
    )
    _require(synth_fail["overall_stage1_verdict"] == "KILL_FALSIFIED", "GATE_FALSIFY_FAIL", "expected KILL_FALSIFIED")

    synth_partial = evaluate_stage1_kill_gates(
        {
            "total_secded_syndromes": 0,
            "peak_vram_all_mib": 4800.0,
            "zero_backprop_activations": True,
            "b1_vs_b0_wt2_nll_delta": 0.08,
            "b2_vs_b0_wt2_nll_delta": 0.04,
            "b1_adapter_state_mib": sidecar_uni_mib,
            "b2_adapter_state_mib": sidecar_mid_mib,
            "b1_vs_b0_nll_reduction": {
                "mean_reduction": 0.04,
                "seeds_beating_b0": 5,
                "item_boot": {"ci95_strictly_positive": True},
            },
            "b2_vs_b0_nll_reduction": {
                "mean_reduction": 0.02,
                "seeds_beating_b0": 5,
                "item_boot": {"ci95_strictly_positive": True},
            },
            "kg_1p5b_2_b2_vs_b1_efficiency": {
                "b2_over_b1_gain_retention": 0.50,
                "b2_total_wall_train_s": 90.0,
                "b1_total_wall_train_s": 100.0,
                "b2_total_wall_s": 115.0,
                "b1_total_wall_s": 130.0,
            },
        }
    )
    _require(
        synth_partial["overall_stage1_verdict"] == "PARTIAL_PROMOTE_SELECTIVE"
        and synth_partial["kill_gates"]["KG-1p5B-1"]["verdict"] == "PASS"
        and synth_partial["kill_gates"]["KG-1p5B-2"]["verdict"] == "KILL_FALSIFIED",
        "GATE_PARTIAL_FAIL",
        "expected PARTIAL_PROMOTE_SELECTIVE",
    )

    synth_pass = evaluate_stage1_kill_gates(
        {
            "total_secded_syndromes": 0,
            "peak_vram_all_mib": 4800.0,
            "zero_backprop_activations": True,
            "b1_vs_b0_wt2_nll_delta": 0.08,
            "b2_vs_b0_wt2_nll_delta": 0.04,
            "b1_adapter_state_mib": sidecar_uni_mib,
            "b2_adapter_state_mib": sidecar_mid_mib,
            "b1_vs_b0_nll_reduction": {
                "mean_reduction": 0.04,
                "seeds_beating_b0": 5,
                "item_boot": {"ci95_strictly_positive": True},
            },
            "b2_vs_b0_nll_reduction": {
                "mean_reduction": 0.035,
                "seeds_beating_b0": 5,
                "item_boot": {"ci95_strictly_positive": True},
            },
            "kg_1p5b_2_b2_vs_b1_efficiency": {
                "b2_over_b1_gain_retention": 0.875,
                "b2_total_wall_train_s": 90.0,
                "b1_total_wall_train_s": 100.0,
                "b2_total_wall_s": 115.0,
                "b1_total_wall_s": 130.0,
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
        "pinned_s175c_05b_l1_gain_nats": round(s175c_ref["l1_uniform_24l_gain_nats"], 6),
        "n_a16_blocks_1p5b": n_a16_blocks,
        "d_lora_uniform_28L": d_uniform,
        "adapter_mib_uniform_28L": sidecar_uni_mib,
        "d_lora_midstack_p216_14L": d_midstack,
        "adapter_mib_midstack_p216_14L": sidecar_mid_mib,
        "midstack_p216_layers": list(MIDSTACK_P216_LAYERS),
        "lora_es_subspace_identities": lora_id,
        "exact_5seed_p_1sided": p1_5of5,
        "exact_5seed_p_2sided": p2_5of5,
        "dataset_checks": {
            "n_train": len(train_ds),
            "n_test": len(test_ds),
            "n_cal": len(cal_ds),
            "test_split_sha256": test_split_sha,
            "four_way_zero_overlap": True,
        },
        "kill_gate_branches_verified": ["KILL_FALSIFIED", "PARTIAL_PROMOTE_SELECTIVE", "PROMOTE_TO_STAGE2"],
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


# =============================================================================
# PyTorch GPU SiliQuant A_16 1.5B + Continuous FP32 LoRA-ES Engine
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


def _verify_a16_codewords_int_torch(y_int: Any) -> int:
    bits = (y_int.reshape(-1, 16).to(torch.int32)) & 1
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def _layer_id_from_linear_name(name: str) -> int:
    parts = name.split(".")
    _require(len(parts) >= 3 and parts[0] == "model" and parts[1] == "layers", "BAD_LAYER_NAME", name)
    return int(parts[2])


def _is_lora_target_name(name: str) -> bool:
    return any(name.endswith(sfx) for sfx in LORA_TARGET_SUFFIXES)


def _is_block_linear_module(mod: Any) -> bool:
    return isinstance(mod, torch.nn.Linear) or type(mod).__name__ == "SiliquantLinear"


def _module_out_in_shape(mod: Any) -> tuple[int, int]:
    if hasattr(mod, "out_features") and hasattr(mod, "in_features"):
        return int(mod.out_features), int(mod.in_features)
    _require(hasattr(mod, "weight"), "BAD_LINEAR_MOD", f"module {type(mod).__name__} lacks shape metadata")
    return int(mod.weight.shape[0]), int(mod.weight.shape[1])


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
            qa, _ = torch.linalg.qr(ga, mode="reduced")
            gb = torch.randn((m_r, rank), generator=gen, dtype=torch.float32)
            qb, _ = torch.linalg.qr(gb, mode="reduced")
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


def _extract_past_cache(out: Any) -> Any:
    pkv = getattr(out, "past_key_values", None)
    if pkv is not None:
        return pkv
    return getattr(out, "cache", None)


# =============================================================================
# Evaluation, Exact Gathered-LM-Head Fused MaxRL+KL17 Fitness, & Rollouts
# =============================================================================


def _greedy_decode_batched(
    model: Any, input_ids: Any, attention_mask: Any, max_new_tokens: int, batch_size: int = 32
) -> Any:
    _require_torch()
    all_gen: list[Any] = []
    n = int(input_ids.shape[0])
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            ids = input_ids[b0:b1]
            mask = attention_mask[b0:b1]
            out = model(input_ids=ids, attention_mask=mask, use_cache=True, logits_to_keep=1)
            past = _extract_past_cache(out)
            next_tok = out.logits[:, -1, :].argmax(dim=-1, keepdim=True)
            del out
            gen_toks = [next_tok]
            cur_mask = mask
            for _ in range(max_new_tokens - 1):
                cur_mask = torch.cat(
                    [cur_mask, torch.ones((b1 - b0, 1), device=ids.device, dtype=cur_mask.dtype)], dim=1
                )
                out = model(
                    input_ids=next_tok,
                    attention_mask=cur_mask,
                    past_key_values=past,
                    use_cache=True,
                    logits_to_keep=1,
                )
                past = _extract_past_cache(out)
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
    batch_size: int = 32,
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
            out = model(input_ids=ids, attention_mask=cur_mask, use_cache=True, logits_to_keep=1)
            past = _extract_past_cache(out)
            logits = out.logits[:, -1, :].float() / float(temperature)
            del out
            gen_toks: list[Any] = []
            for step in range(max_new_tokens):
                if step > 0:
                    cur_mask = torch.cat(
                        [cur_mask, torch.ones((bsz, 1), device=device, dtype=cur_mask.dtype)], dim=1
                    )
                    out = model(
                        input_ids=next_tok,
                        attention_mask=cur_mask,
                        past_key_values=past,
                        use_cache=True,
                        logits_to_keep=1,
                    )
                    past = _extract_past_cache(out)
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
        model, enc_inputs["input_ids"], enc_inputs["attention_mask"], max_new_tokens=max_new_tokens, batch_size=32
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


def eval_countdown_gt_nll_items(model: Any, gt_pack: dict[str, Any], batch_size: int = 16) -> tuple[float, list[float]]:
    """Exact gathered-lm_head GT NLL evaluation (zero full-vocab logit blowup, mathematically exact)."""
    _require_torch()
    ids = gt_pack["input_ids"]
    mask = gt_pack["attention_mask"]
    lmask = gt_pack["loss_mask"]
    n = int(ids.shape[0])
    per_item: list[float] = []
    with torch.no_grad():
        for b0 in range(0, n, batch_size):
            b1 = min(b0 + batch_size, n)
            hs = model.model(input_ids=ids[b0:b1], attention_mask=mask[b0:b1], use_cache=False).last_hidden_state
            lm = lmask[b0:b1]
            for bi in range(b1 - b0):
                pos = torch.nonzero(lm[bi] > 0.5, as_tuple=False).squeeze(1)
                logits_sol = model.lm_head(hs[bi, pos, :]).float()
                targets_sol = ids[b0 + bi, pos + 1]
                item_nll = float(F.cross_entropy(logits_sol, targets_sol, reduction="mean").item())
                per_item.append(item_nll)
                del logits_sol
            del hs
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
    """Single-pass smooth fitness using exact gathered lm_head (0 B backprop, minimal logit VRAM)."""
    _require_torch()
    with torch.no_grad():
        hs = model.model(input_ids=fpack["fused_ids"], attention_mask=fpack["fused_mask"], use_cache=False).last_hidden_state
        h_sol = hs[fpack["sol_b"], fpack["sol_p"], :]
        h_roll = hs[fpack["roll_b"], fpack["roll_p"], :]
        h_pkl = hs[0, : fpack["n_pkl"], :]
        del hs

        logits_sol = model.lm_head(h_sol).float()
        del h_sol
        tok_nll = F.cross_entropy(logits_sol, fpack["sol_t"], reduction="none")
        gt_nll = float((tok_nll * fpack["sol_w"]).sum().item())
        del logits_sol, tok_nll

        logits_r = model.lm_head(h_roll).float()
        del h_roll
        n_roll, l_comp = fpack["roll_t"].shape
        nll_r = F.cross_entropy(logits_r.reshape(-1, logits_r.shape[-1]), fpack["roll_t"].reshape(-1), reduction="none")
        cur_lp = (-nll_r.reshape(n_roll, l_comp)).mean(dim=1)
        del logits_r, nll_r
        ratio = torch.exp((cur_lp - fpack["ref_mean_logp"]).clamp(-20.0, 20.0)).clamp(MAXRL_RATIO_LO, MAXRL_RATIO_HI)
        ver_sig = float((fpack["adv"] * ratio).mean().item())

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


def eval_wikitext2_nll_chunks(model: Any, wt2_ids: Any, batch_size: int = 1) -> tuple[float, float, list[float]]:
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
# PyTorch CPU Parity Self-Test (SECDED, Mode-1/Mode-2 LoRA Hooks, Gathered Head)
# =============================================================================


def run_torch_cpu_parity_selftest() -> dict[str, Any]:
    """Verify exact PyTorch SECDED parity, mode-1 & mode-2 LoRA hooks vs dense, and gathered lm_head."""
    _require_torch()
    dev = torch.device("cpu")

    # 1) PyTorch vs pure-Python [16, 11, 4] SECDED parity
    y_ok = torch.tensor([[2] * 16, [0] * 16], dtype=torch.int8, device=dev)
    y_bad = torch.tensor([[3] + [2] * 15, [2] * 16], dtype=torch.int8, device=dev)
    _require(_verify_a16_codewords_int_torch(y_ok) == 0, "TORCH_SYN_OK_FAIL", "valid codewords failed")
    _require(_verify_a16_codewords_int_torch(y_bad) == 1, "TORCH_SYN_BAD_FAIL", "corrupt codeword missed")

    # 2) Orthonormal bases & zero-residual exactness
    gen = torch.Generator(device=dev).manual_seed(175891)
    lin = torch.nn.Linear(64, 48, bias=True).to(dtype=torch.float32)
    x = torch.randn((4, 8, 64), generator=gen, dtype=torch.float32)
    a0_m, b0_m = _init_lora_orthonormal_bases(
        ["lin"], [0], {"lin": (48, 64)}, seed=1751, rank=LORA_RANK, device=dev
    )
    a0 = a0_m["lin"]
    b0 = b0_m["lin"]
    a0_orth_err = float(((a0 @ a0.T) - 64.0 * torch.eye(LORA_RANK)).abs().max().item())
    b0_orth_err = float(((b0.T @ b0) - 48.0 * torch.eye(LORA_RANK)).abs().max().item())
    _require(a0_orth_err < 1e-4 and b0_orth_err < 1e-4, "ORTH_ERR", f"a0={a0_orth_err} b0={b0_orth_err}")

    da_z = torch.zeros_like(a0)
    db_z = torch.zeros_like(b0)
    zero_err = float((LORA_SCALE * (db_z @ (a0 + da_z) + b0 @ da_z)).abs().max().item())
    _require(zero_err == 0.0, "ZERO_DELTA_ERR", f"zero_err={zero_err}")

    # 3) Verify BOTH mode-1 (zero-concat) AND mode-2 (fused rank-2r) hooks against exact dense matmul
    da = torch.randn((LORA_RANK, 64), generator=gen, dtype=torch.float32) * 0.05
    db = torch.randn((48, LORA_RANK), generator=gen, dtype=torch.float32) * 0.05
    ea = torch.randn((LORA_RANK, 64), generator=gen, dtype=torch.float32)
    eb = torch.randn((48, LORA_RANK), generator=gen, dtype=torch.float32)
    sc = SIGMA_EVAL
    da_p = da + sc * ea
    db_p = db + sc * eb
    dw_dense = LORA_SCALE * ((b0 + db_p) @ (a0 + da_p) - b0 @ a0)
    dense_out = F.linear(x, lin.weight + dw_dense, lin.bias)

    # Mode-1 zero-concat hook
    a0_t = a0.T.contiguous()
    b0_t = b0.T.contiguous()
    da_t = da.T.contiguous()
    db_t = db.T.contiguous()
    ea_t = ea.T.contiguous()
    eb_t = eb.T.contiguous()

    def _hook_m1(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
        xv = inp[0]
        dap = da_t.add(ea_t, alpha=sc)
        dbp = db_t.add(eb_t, alpha=sc)
        x_da = xv @ dap
        delta = ((xv @ a0_t) + x_da) @ dbp + (x_da @ b0_t)
        return out + delta * LORA_SCALE

    h1 = lin.register_forward_hook(_hook_m1)
    try:
        m1_out = lin(x)
    finally:
        h1.remove()
    m1_err = float((dense_out - m1_out).abs().max().item())
    _require(m1_err < 1e-4, "MODE1_HOOK_FAIL", f"m1_err={m1_err}")

    # Mode-2 fused rank-2r hook
    a_cat_t = torch.cat([a0 + da_p, da_p], dim=0).T.contiguous()
    b_cat_t = torch.cat([db_p, b0], dim=1).T.contiguous()

    def _hook_m2(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
        return out + ((inp[0] @ a_cat_t) @ b_cat_t) * LORA_SCALE

    h2 = lin.register_forward_hook(_hook_m2)
    try:
        m2_out = lin(x)
    finally:
        h2.remove()
    m2_err = float((dense_out - m2_out).abs().max().item())
    _require(m2_err < 1e-4, "MODE2_HOOK_FAIL", f"m2_err={m2_err}")

    # 4) Gathered lm_head exactness
    lm_head = torch.nn.Linear(64, 128, bias=False).to(dtype=torch.float32)
    h_seq = torch.randn((3, 10, 64), generator=gen, dtype=torch.float32)
    full_logits = lm_head(h_seq)
    idx_b = torch.tensor([0, 1, 2, 2], dtype=torch.long)
    idx_p = torch.tensor([2, 5, 1, 8], dtype=torch.long)
    gather_err = float((full_logits[idx_b, idx_p, :] - lm_head(h_seq[idx_b, idx_p, :])).abs().max().item())
    _require(gather_err < 1e-5, "GATHER_HEAD_FAIL", f"gather_err={gather_err}")

    return {
        "status": "PASS",
        "secded_torch_parity": True,
        "a0_orth_max_err": a0_orth_err,
        "b0_orth_max_err": b0_orth_err,
        "zero_init_max_err": zero_err,
        "mode1_hook_vs_dense_max_err": m1_err,
        "mode2_hook_vs_dense_max_err": m2_err,
        "gathered_lm_head_max_err": gather_err,
        "lora_rank": LORA_RANK,
    }


# =============================================================================
# Core Subspace-Locked Continuous LoRA-ES Seed Runner (0 B Backprop)
# =============================================================================


def _run_lora_es_single_seed(
    *,
    model: Any,
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    active_lora_indices: Sequence[int],
    lora_mults: Sequence[float],
    shapes_map: dict[str, tuple[int, int]],
    n_iters: int,
    n_pairs: int,
    sigma_eval: float,
    eta_step: float,
    seed: int,
    fpack: dict[str, Any],
    device: Any,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Execute 1 seed of zero-backprop continuous FP32 LoRA-ES on frozen SiliQuant A_16 1.5B."""
    active_names = [lora_names[idx] for idx in active_lora_indices]
    active_mults = [float(lora_mults[idx]) for idx in active_lora_indices]

    a0_map, b0_map = _init_lora_orthonormal_bases(
        lora_names, active_lora_indices, shapes_map, seed=seed, rank=LORA_RANK, device=device
    )
    da_map = {n: torch.zeros_like(a0_map[n]) for n in active_names}
    db_map = {n: torch.zeros_like(b0_map[n]) for n in active_names}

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
    inv_sq_p = 1.0 / math.sqrt(float(n_pairs))
    eval_count = 0
    accepted_full = 0
    accepted_half = 0
    rejected_steps = 0
    iter_fitness: list[float] = []

    torch.cuda.synchronize(device)
    t_s = time.perf_counter()

    try:
        hook_state["mode"] = 0
        cur_fit, cur_tr_nll, cur_pkl = eval_fused_maxrl_fitness_torch(model, fpack)
        eval_count += 1
        iter_fitness.append(cur_fit)

        for _it in range(n_iters):
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = _generate_lora_es_noise(
                lora_names,
                active_lora_indices,
                shapes_map,
                iter_seed=iter_seed,
                n_pairs=n_pairs,
                rank=LORA_RANK,
                device=device,
            )
            hook_state["ea_t"] = {n: ea_map[n].transpose(1, 2).contiguous().to(torch.bfloat16) for n in active_names}
            hook_state["eb_t"] = {n: eb_map[n].transpose(1, 2).contiguous().to(torch.bfloat16) for n in active_names}

            scores_pos: list[float] = []
            scores_neg: list[float] = []
            hook_state["mode"] = 1
            for p_idx in range(n_pairs):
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
                w_vec = torch.tensor(pair_w, device=device, dtype=torch.float32).view(n_pairs, 1, 1)
                dir_a: dict[str, Any] = {}
                dir_b: dict[str, Any] = {}
                for n, mult in zip(active_names, active_mults):
                    step_sc = eta_step * mult * inv_sq_p
                    dir_a[n] = (ea_map[n] * (w_vec * step_sc)).sum(dim=0)
                    dir_b[n] = (eb_map[n] * (w_vec * step_sc)).sum(dim=0)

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

    torch.cuda.synchronize(device)
    wall_train_s = time.perf_counter() - t_s
    _require(eval_count <= MAX_EVALS_PER_SEED, "EVAL_BUDGET_EXCEEDED", f"eval_count={eval_count} > {MAX_EVALS_PER_SEED}")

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
        "post_prompt_kl_to_b0": cur_pkl,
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


def _attach_learned_lora_hooks(mod_map: dict[str, Any], bundle: dict[str, Any]) -> list[Any]:
    """Attach learned continuous FP32->BF16 LoRA adapter hooks onto frozen SiliQuant A_16 1.5B."""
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


# =============================================================================
# Main Live RTX 3080 Benchmark (`PREREG-W22-1P5B-LORA-ES`)
# =============================================================================


def run_live_gpu_benchmark() -> dict[str, Any]:
    _require_torch()
    _require(torch.cuda.is_available(), "CUDA_REQUIRED", "CUDA GPU required for --run-live-gpu")
    _require(SILIQUANT_15B_DIR.is_dir(), "MODEL_DIR_MISSING", f"missing {SILIQUANT_15B_DIR.name}")
    device = torch.device("cuda:0")
    t_total_start = time.perf_counter()

    prereg_sha, anchor_shas, _prereg = verify_pinned_anchors()
    s175c_ref = load_pinned_s175c_reference()
    gpu_pre = _query_gpu_vram()
    print(f"[S175d] GPU Pre-Run: {gpu_pre}", flush=True)

    # Verify external model.safetensors SHA-256 (0 weights inside expedition/)
    actual_wt_sha = sha256_large_file_nofollow(SILIQUANT_15B_DIR / "model.safetensors", "1p5b_safetensors")
    _require(actual_wt_sha == MODEL_SAFETENSORS_SHA256, "MODEL_SHA_MISMATCH", f"got {actual_wt_sha}")

    # 1) Build exact Track S175/S175b/S175c 4-way disjoint Countdown splits + WT2 chunks
    tokenizer = AutoTokenizer.from_pretrained(str(SILIQUANT_15B_DIR), trust_remote_code=True, local_files_only=True)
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
        "dataset split overlap detected",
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

    # 2) Load frozen 28/28L Qwen2.5-1.5B-Siliquant-A16-BlockH4 & verify 100% of 81.89M A_16 blocks
    print(
        "[S175d] Loading frozen 28/28L Qwen2.5-1.5B-Siliquant-A16-BlockH4 (81.89M A_16 blocks)...",
        flush=True,
    )
    _cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(device)
    model = (
        AutoModelForCausalLM.from_pretrained(
            str(SILIQUANT_15B_DIR),
            trust_remote_code=True,
            local_files_only=True,
            dtype=torch.bfloat16,
        )
        .to(device)
        .eval()
    )
    for p in model.parameters():
        p.requires_grad_(False)

    pre_syn = model.verify_all_syndromes()
    _require(int(pre_syn["quantized_layers"]) == N_QUANT_LINEARS_15B, "BAD_QUANT_LAYERS", str(pre_syn))
    _require(int(pre_syn["total_a16_blocks"]) == N_A16_BLOCKS_15B, "BAD_A16_BLOCKS", str(pre_syn))
    _require(int(pre_syn["total_syndrome_errors"]) == 0, "PRE_SECDED_FAIL", str(pre_syn))

    # Warm BF16 dequant cache cleanly with periodic cache trim so allocator fragmentation stays minimal
    mod_map = dict(model.named_modules())
    linear_names: list[str] = []
    for idx_m, (name, mod) in enumerate(mod_map.items()):
        if name.startswith("model.layers.") and _is_block_linear_module(mod):
            linear_names.append(name)
            if type(mod).__name__ == "SiliquantLinear" and getattr(mod, "cache_dequantized", False):
                with torch.no_grad():
                    w_dq = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                    mod._cached_weight = w_dq
                    mod._cached_key = (device, torch.bfloat16)
                if (idx_m + 1) % 28 == 0:
                    torch.cuda.empty_cache()
    torch.cuda.empty_cache()

    _require(len(linear_names) == N_QUANT_LINEARS_15B, "BAD_15B_ARCH", f"expected 196 linears, got {len(linear_names)}")
    shapes_map = {n: _module_out_in_shape(mod_map[n]) for n in linear_names}

    lora_names = [n for n in linear_names if _is_lora_target_name(n)]
    _require(len(lora_names) == 112, "BAD_LORA_COUNT", f"expected 112 attn linears, got {len(lora_names)}")
    lora_layer_ids = [_layer_id_from_linear_name(n) for n in lora_names]
    mid_set = set(MIDSTACK_P216_LAYERS)

    uni_lora_idx = list(range(len(lora_names)))
    uni_lora_mults = [1.0 for _ in lora_layer_ids]
    mid_lora_idx = [i for i, lid in enumerate(lora_layer_ids) if lid in mid_set]
    mid_lora_mults = [1.0 if lid in mid_set else 0.0 for lid in lora_layer_ids]
    _require(len(mid_lora_idx) == 56, "BAD_MIDSTACK_COUNT", f"expected 56 midstack linears, got {len(mid_lora_idx)}")

    resident_mib = torch.cuda.memory_allocated(device) / 1048576.0
    print(
        f"  [Loaded & Verified] layers={pre_syn['quantized_layers']} blocks={pre_syn['total_a16_blocks']:,} "
        f"syn={pre_syn['total_syndrome_errors']} resident_alloc={resident_mib:.1f} MiB",
        flush=True,
    )

    # 3) Evaluate B0_Base_1p5B baseline (held-out 128 Countdown + 16-chunk WT2 + disjoint 32 cal)
    t_b0 = time.perf_counter()
    b0_te_rew, b0_te_pass, _b0_rews, b0_te_passes = eval_countdown_greedy_items(
        model, tokenizer, enc_test, test_ds, max_new_tokens=12
    )
    b0_gt_nll, b0_gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack, batch_size=16)
    b0_wt2_nll, b0_wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids, batch_size=1)
    b0_cal_nll, _ = eval_countdown_gt_nll_items(model, cal_gt_pack, batch_size=16)
    b0_wall_s = time.perf_counter() - t_b0
    print(
        f"  [B0_Base_1p5B] pass={100*b0_te_pass:.2f}% rew={b0_te_rew:.4f} gt_nll={b0_gt_nll:.4f} "
        f"wt2_nll={b0_wt2_nll:.4f} (ppl={b0_wt2_ppl:.2f}) cal_nll={b0_cal_nll:.4f} ({b0_wall_s:.1f}s)",
        flush=True,
    )

    # 4) Precompute fused single-pass train packs (train_gt + AST-verified rollouts + 17-bucket B0 prompt KL)
    t_fp = time.perf_counter()
    fused_packs: dict[int, dict[str, Any]] = {}
    for sd in (CAL_ES_SEED,) + SEEDS_15B:
        fused_packs[sd] = _build_fused_train_eval_pack(
            model, tokenizer, train_ds, train_prompt_ids_list, enc_train, train_gt_pack, sd, device
        )
    print(f"  [Fused Train Packs Built] count={len(fused_packs)} ({time.perf_counter() - t_fp:.1f}s)", flush=True)

    # 5) Phase-0 Train-Only Calibration on disjoint 32-item cal_ds ONLY (ZERO test_ds or WT2 touch!)
    print(
        f"[S175d] Phase-0 Train-Only Calibration on disjoint 32-item cal_ds "
        f"(N_CAL_ITERS={N_CAL_ITERS_15B} x N_PAIRS={N_PAIRS_15B}, ZERO test/WT2 touch)...",
        flush=True,
    )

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
                n_iters=N_CAL_ITERS_15B,
                n_pairs=N_PAIRS_15B,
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
                "cal_nll_delta_vs_b0": cal_nll - b0_cal_nll,
                "train_gt_nll": st["post_train_gt_nll"],
                "train_prompt_kl_to_b0": st["post_prompt_kl_to_b0"],
                "within_kl_trust": st["post_prompt_kl_to_b0"] <= PROMPT_KL_TRUST_CAP,
                "accepted_total_steps": st["accepted_total_steps"],
                "delta_w_rms": st["delta_w_rms"],
                "eval_count": st["eval_count"],
                "wall_s": st["wall_train_s"],
            }
            records.append(rec)
            print(
                f"  [Cal {label} eta={eta_cand}] cal_nll={cal_nll:.4f} (dB0={cal_nll-b0_cal_nll:+.4f}) "
                f"tr_nll={st['post_train_gt_nll']:.4f} pKL={st['post_prompt_kl_to_b0']:.4f} "
                f"acc={st['accepted_total_steps']}/{N_CAL_ITERS_15B} dw_rms={st['delta_w_rms']:.4f} "
                f"evals={st['eval_count']} ({st['wall_train_s']:.1f}s)",
                flush=True,
            )
        trusted_active = [r for r in records if r["within_kl_trust"] and r["accepted_total_steps"] > 0]
        trusted = [r for r in records if r["within_kl_trust"]]
        pool = trusted_active if trusted_active else (trusted if trusted else records)
        best = min(pool, key=lambda r: (r["cal_gt_nll"], r["eta"]))
        return float(best["eta"]), records

    eta_cal_b1, cal_log_b1 = _calibrate_eta("B1_Uniform_28L", uni_lora_idx, uni_lora_mults)
    eta_cal_b2, cal_log_b2 = _calibrate_eta("B2_MidStack_P216_14L", mid_lora_idx, mid_lora_mults)
    print(f"  [Selected Train-Only Calibrated eta] B1_Uniform={eta_cal_b1}, B2_MidStack_P216={eta_cal_b2}", flush=True)

    # 6) Execute 5 seeds in AB/BA thermal-balanced order across B1_Uniform_28L & B2_MidStack_P216
    arm_runs_by_seed: dict[str, dict[int, dict[str, Any]]] = {
        "B1_LoRA_ES_Uniform_28L": {},
        "B2_LoRA_ES_MidStack_P216": {},
    }
    arm_specs: dict[str, tuple[Sequence[int], Sequence[float], float]] = {
        "B1_LoRA_ES_Uniform_28L": (uni_lora_idx, uni_lora_mults, eta_cal_b1),
        "B2_LoRA_ES_MidStack_P216": (mid_lora_idx, mid_lora_mults, eta_cal_b2),
    }

    print(
        f"\n[S175d] Running AB/BA thermal-interleaved 5-seed benchmark "
        f"(N_ITERS={N_ITERS_15B} x N_PAIRS={N_PAIRS_15B}, sigma={SIGMA_EVAL})...",
        flush=True,
    )
    for s_idx, seed in enumerate(SEEDS_15B):
        order = (
            ("B1_LoRA_ES_Uniform_28L", "B2_LoRA_ES_MidStack_P216")
            if (s_idx % 2 == 0)
            else ("B2_LoRA_ES_MidStack_P216", "B1_LoRA_ES_Uniform_28L")
        )
        for arm_name in order:
            act_idx, mults, eta_use = arm_specs[arm_name]
            torch.cuda.synchronize(device)
            t_seed0 = time.perf_counter()
            tr_stats, bundle = _run_lora_es_single_seed(
                model=model,
                mod_map=mod_map,
                lora_names=lora_names,
                active_lora_indices=act_idx,
                lora_mults=mults,
                shapes_map=shapes_map,
                n_iters=N_ITERS_15B,
                n_pairs=N_PAIRS_15B,
                sigma_eval=SIGMA_EVAL,
                eta_step=eta_use,
                seed=seed,
                fpack=fused_packs[seed],
                device=device,
            )
            hs = _attach_learned_lora_hooks(mod_map, bundle)
            try:
                te_rew, te_pass, te_rews, te_passes = eval_countdown_greedy_items(
                    model, tokenizer, enc_test, test_ds, max_new_tokens=12
                )
                gt_nll, gt_nlls = eval_countdown_gt_nll_items(model, test_gt_pack, batch_size=16)
                wt2_nll, wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids, batch_size=1)
            finally:
                for h in hs:
                    h.remove()
            del bundle
            torch.cuda.synchronize(device)
            dt_seed = time.perf_counter() - t_seed0
            pk_alloc = torch.cuda.max_memory_allocated(device) / 1048576.0
            pk_resv = torch.cuda.max_memory_reserved(device) / 1048576.0

            rec = {
                "seed": seed,
                "execution_order_slot": 0 if arm_name == order[0] else 1,
                "eta_used": eta_use,
                "test_exact_pass_rate": te_pass,
                "test_verifier_reward": te_rew,
                "test_verified_gt_nll": gt_nll,
                "wt2_test_nll": wt2_nll,
                "wt2_test_ppl": wt2_ppl,
                "test_item_passes": te_passes,
                "test_item_rewards": te_rews,
                "test_item_gt_nlls": gt_nlls,
                "syndrome_errors": 0,
                "eval_count": tr_stats["eval_count"],
                "accepted_total_steps": tr_stats["accepted_total_steps"],
                "accepted_full_steps": tr_stats["accepted_full_steps"],
                "accepted_half_steps": tr_stats["accepted_half_steps"],
                "rejected_steps": tr_stats["rejected_steps"],
                "d_lora_params": tr_stats["d_lora_params"],
                "adapter_state_mib_fp32": tr_stats["adapter_state_mib_fp32"],
                "delta_w_rms": tr_stats["delta_w_rms"],
                "post_train_gt_nll": tr_stats["post_train_gt_nll"],
                "post_prompt_kl_to_b0": tr_stats["post_prompt_kl_to_b0"],
                "iter_fitness_curve": tr_stats["iter_fitness_curve"],
                "peak_vram_allocated_mib": pk_alloc,
                "peak_vram_reserved_mib": pk_resv,
                "wall_train_s": tr_stats["wall_train_s"],
                "wall_s": dt_seed,
            }
            arm_runs_by_seed[arm_name][seed] = rec
            tag = "B1_Uniform" if arm_name == "B1_LoRA_ES_Uniform_28L" else "B2_P216Mid"
            print(
                f"  [{tag} s={seed}] pass={100*te_pass:.2f}% rew={te_rew:.4f} gt_nll={gt_nll:.4f} "
                f"(dB0={gt_nll-b0_gt_nll:+.4f}) wt2={wt2_nll:.4f} (dB0={wt2_nll-b0_wt2_nll:+.4f}) "
                f"pKL={tr_stats['post_prompt_kl_to_b0']:.4f} acc={tr_stats['accepted_total_steps']}/{N_ITERS_15B} "
                f"dw_rms={tr_stats['delta_w_rms']:.4f} evals={tr_stats['eval_count']} "
                f"vram={pk_alloc:.0f}/{pk_resv:.0f}MiB train={tr_stats['wall_train_s']:.1f}s ({dt_seed:.1f}s)",
                flush=True,
            )

    # 7) Post-ES full 81.89M A_16 block SECDED syndrome verification (0 mutation proof)
    post_syn = model.verify_all_syndromes()
    _require(int(post_syn["total_a16_blocks"]) == N_A16_BLOCKS_15B, "POST_A16_BLOCKS", str(post_syn))
    _require(int(post_syn["total_syndrome_errors"]) == 0, "POST_SECDED_FAIL", str(post_syn))

    peak_alloc_all = torch.cuda.max_memory_allocated(device) / 1048576.0
    peak_resv_all = torch.cuda.max_memory_reserved(device) / 1048576.0
    peak_vram_all_mib = max(peak_alloc_all, peak_resv_all)

    del model, mod_map, fused_packs, enc_train, enc_test, train_gt_pack, cal_gt_pack, test_gt_pack, wt2_ids
    _cleanup_gpu()
    post_alloc_mib = torch.cuda.memory_allocated(device) / 1048576.0
    total_wall_s = time.perf_counter() - t_total_start

    # Order runs strictly by SEEDS_15B
    arm_runs: dict[str, list[dict[str, Any]]] = {
        k: [arm_runs_by_seed[k][sd] for sd in SEEDS_15B]
        for k in ("B1_LoRA_ES_Uniform_28L", "B2_LoRA_ES_MidStack_P216")
    }

    # 8) Exact Statistical Aggregation & Strictly Programmatic Law-4 Adjudication
    def _arm_summary(runs: list[dict[str, Any]]) -> dict[str, Any]:
        ns = float(len(runs))
        mean_wt2 = sum(r["wt2_test_nll"] for r in runs) / ns
        return {
            "mean_test_exact_pass_rate": sum(r["test_exact_pass_rate"] for r in runs) / ns,
            "mean_test_verifier_reward": sum(r["test_verifier_reward"] for r in runs) / ns,
            "mean_test_verified_gt_nll": sum(r["test_verified_gt_nll"] for r in runs) / ns,
            "mean_wt2_test_nll": mean_wt2,
            "mean_wt2_test_ppl": math.exp(min(mean_wt2, 20.0)),
            "d_lora_params": int(runs[0]["d_lora_params"]),
            "adapter_state_mib_fp32": float(runs[0]["adapter_state_mib_fp32"]),
            "eta_used": float(runs[0]["eta_used"]),
            "mean_eval_count": sum(r["eval_count"] for r in runs) / ns,
            "max_eval_count": max(r["eval_count"] for r in runs),
            "mean_accepted_steps": sum(r["accepted_total_steps"] for r in runs) / ns,
            "mean_post_prompt_kl_to_b0": sum(r["post_prompt_kl_to_b0"] for r in runs) / ns,
            "mean_delta_w_rms": sum(r["delta_w_rms"] for r in runs) / ns,
            "total_syndrome_errors": sum(r["syndrome_errors"] for r in runs),
            "max_peak_vram_allocated_mib": max(r["peak_vram_allocated_mib"] for r in runs),
            "max_peak_vram_reserved_mib": max(r["peak_vram_reserved_mib"] for r in runs),
            "total_wall_train_s": sum(r["wall_train_s"] for r in runs),
            "total_wall_s": sum(r["wall_s"] for r in runs),
        }

    summaries = {k: _arm_summary(v) for k, v in arm_runs.items()}

    def _item_mean(arm_k: str, field: str) -> list[float]:
        runs = arm_runs[arm_k]
        ns = float(len(runs))
        return [sum(r[field][i] for r in runs) / ns for i in range(N_TEST_COUNTDOWN)]

    b1_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["B1_LoRA_ES_Uniform_28L"]]
    b1_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["B1_LoRA_ES_Uniform_28L"]]
    b1_rew_seeds = [r["test_verifier_reward"] for r in arm_runs["B1_LoRA_ES_Uniform_28L"]]
    b1_wt2_seeds = [r["wt2_test_nll"] for r in arm_runs["B1_LoRA_ES_Uniform_28L"]]

    b2_nll_seeds = [r["test_verified_gt_nll"] for r in arm_runs["B2_LoRA_ES_MidStack_P216"]]
    b2_pass_seeds = [r["test_exact_pass_rate"] for r in arm_runs["B2_LoRA_ES_MidStack_P216"]]
    b2_rew_seeds = [r["test_verifier_reward"] for r in arm_runs["B2_LoRA_ES_MidStack_P216"]]
    b2_wt2_seeds = [r["wt2_test_nll"] for r in arm_runs["B2_LoRA_ES_MidStack_P216"]]

    b1_vs_b0_nll_d = [b0_gt_nll - c for c in b1_nll_seeds]
    b2_vs_b0_nll_d = [b0_gt_nll - c for c in b2_nll_seeds]
    b2_vs_b1_nll_d = [b - c for b, c in zip(b1_nll_seeds, b2_nll_seeds)]
    b2_vs_b1_wt2_d = [b - c for b, c in zip(b1_wt2_seeds, b2_wt2_seeds)]

    b1_item_nll = _item_mean("B1_LoRA_ES_Uniform_28L", "test_item_gt_nlls")
    b1_item_pass = _item_mean("B1_LoRA_ES_Uniform_28L", "test_item_passes")
    b2_item_nll = _item_mean("B2_LoRA_ES_MidStack_P216", "test_item_gt_nlls")
    b2_item_pass = _item_mean("B2_LoRA_ES_MidStack_P216", "test_item_passes")

    b1_mean_gain = sum(b1_vs_b0_nll_d) / float(len(b1_vs_b0_nll_d))
    b2_mean_gain = sum(b2_vs_b0_nll_d) / float(len(b2_vs_b0_nll_d))
    b2_retention = (b2_mean_gain / b1_mean_gain) if b1_mean_gain > 1e-12 else 0.0

    tot_syn_all = int(pre_syn["total_syndrome_errors"]) + int(post_syn["total_syndrome_errors"])
    b1_wt2_delta = summaries["B1_LoRA_ES_Uniform_28L"]["mean_wt2_test_nll"] - b0_wt2_nll
    b2_wt2_delta = summaries["B2_LoRA_ES_MidStack_P216"]["mean_wt2_test_nll"] - b0_wt2_nll

    gate_inputs = {
        "total_secded_syndromes": tot_syn_all,
        "peak_vram_all_mib": peak_vram_all_mib,
        "zero_backprop_activations": True,
        "b1_adapter_state_mib": summaries["B1_LoRA_ES_Uniform_28L"]["adapter_state_mib_fp32"],
        "b2_adapter_state_mib": summaries["B2_LoRA_ES_MidStack_P216"]["adapter_state_mib_fp32"],
        "b1_vs_b0_wt2_nll_delta": b1_wt2_delta,
        "b2_vs_b0_wt2_nll_delta": b2_wt2_delta,
        "b1_vs_b0_nll_reduction": {
            "mean_reduction": b1_mean_gain,
            "seeds_beating_b0": sum(1 for d in b1_vs_b0_nll_d if d > 0.0),
            "n_seeds": len(b1_vs_b0_nll_d),
            "seed_p_1sided": exact_paired_sign_flip_p_1sided(b1_vs_b0_nll_d),
            "seed_p_2sided": exact_paired_sign_flip_p_2sided(b1_vs_b0_nll_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(b0_gt_nlls, b1_item_nll)], seed=BOOTSTRAP_SEED + 1
            ),
        },
        "b2_vs_b0_nll_reduction": {
            "mean_reduction": b2_mean_gain,
            "seeds_beating_b0": sum(1 for d in b2_vs_b0_nll_d if d > 0.0),
            "n_seeds": len(b2_vs_b0_nll_d),
            "seed_p_1sided": exact_paired_sign_flip_p_1sided(b2_vs_b0_nll_d),
            "seed_p_2sided": exact_paired_sign_flip_p_2sided(b2_vs_b0_nll_d),
            "item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(b0_gt_nlls, b2_item_nll)], seed=BOOTSTRAP_SEED + 2
            ),
        },
        "kg_1p5b_2_b2_vs_b1_efficiency": {
            "b1_mean_nll_reduction": b1_mean_gain,
            "b2_mean_nll_reduction": b2_mean_gain,
            "b2_over_b1_gain_retention": b2_retention,
            "nll_delta_b1_minus_b2": sum(b2_vs_b1_nll_d) / float(len(b2_vs_b1_nll_d)),
            "nll_seed_p_2sided": exact_paired_sign_flip_p_2sided(b2_vs_b1_nll_d),
            "nll_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(b1_item_nll, b2_item_nll)], seed=BOOTSTRAP_SEED + 3
            ),
            "wt2_reduction_b1_minus_b2": sum(b2_vs_b1_wt2_d) / float(len(b2_vs_b1_wt2_d)),
            "wt2_seed_p_2sided": exact_paired_sign_flip_p_2sided(b2_vs_b1_wt2_d),
            "b1_total_wall_train_s": summaries["B1_LoRA_ES_Uniform_28L"]["total_wall_train_s"],
            "b2_total_wall_train_s": summaries["B2_LoRA_ES_MidStack_P216"]["total_wall_train_s"],
            "b1_total_wall_s": summaries["B1_LoRA_ES_Uniform_28L"]["total_wall_s"],
            "b2_total_wall_s": summaries["B2_LoRA_ES_MidStack_P216"]["total_wall_s"],
        },
        "diag_pass_and_reward_vs_b0": {
            "b1_mean_pass_gain": sum(c - b0_te_pass for c in b1_pass_seeds) / float(len(b1_pass_seeds)),
            "b2_mean_pass_gain": sum(c - b0_te_pass for c in b2_pass_seeds) / float(len(b2_pass_seeds)),
            "b1_mean_reward_gain": sum(c - b0_te_rew for c in b1_rew_seeds) / float(len(b1_rew_seeds)),
            "b2_mean_reward_gain": sum(c - b0_te_rew for c in b2_rew_seeds) / float(len(b2_rew_seeds)),
            "b1_pass_item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(b0_te_passes, b1_item_pass)], seed=BOOTSTRAP_SEED + 4
            ),
            "b2_pass_item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(b0_te_passes, b2_item_pass)], seed=BOOTSTRAP_SEED + 5
            ),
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
        "bench_script_sha256": sha256_file_nofollow(Path(__file__).resolve(), "s175d_script"),
        "pinned_anchors_sha256": anchor_shas,
        "energy_power_status": ENERGY_CLAIM,
        "weights_inside_expedition": 0,
        "zero_backprop_activations": True,
        "gpu_pre_run": gpu_pre,
        "gpu_post_cleanup_torch_allocated_mib": post_alloc_mib,
        "total_wall_clock_s": total_wall_s,
        "within_12min_budget": total_wall_s <= WALL_CAP_S,
        "peak_vram_summary_mib": {
            "resident_model_allocated_mib": resident_mib,
            "peak_allocated_mib": peak_alloc_all,
            "peak_reserved_mib": peak_resv_all,
            "overall_peak_vram_mib": peak_vram_all_mib,
            "cap_mib": VRAM_CAP_MIB,
        },
        "siliquant_1p5b_verification": {
            "model_safetensors_sha256": actual_wt_sha,
            "pre_run_syndrome_check": pre_syn,
            "post_run_syndrome_check": post_syn,
            "total_syndrome_errors": tot_syn_all,
        },
        "portal216_band_config": {
            "active_layers": list(MIDSTACK_P216_LAYERS),
            "frozen_edge_layers": list(FROZEN_EDGE_LAYERS),
            "n_active_layers": len(MIDSTACK_P216_LAYERS),
            "n_total_layers": N_LAYERS_15B,
        },
        "phase0_train_only_calibration": {
            "cal_seed": CAL_ES_SEED,
            "cal_split_seed": CAL_SPLIT_SEED,
            "n_cal_items": N_CAL_COUNTDOWN,
            "n_cal_iters": N_CAL_ITERS_15B,
            "n_pairs": N_PAIRS_15B,
            "b0_base_cal_gt_nll": b0_cal_nll,
            "prompt_kl_trust_cap": PROMPT_KL_TRUST_CAP,
            "selected_eta_b1_uniform": eta_cal_b1,
            "selected_eta_b2_midstack": eta_cal_b2,
            "b1_uniform_grid_results": cal_log_b1,
            "b2_midstack_grid_results": cal_log_b2,
        },
        "b0_base_1p5b_a16": {
            "test_exact_pass_rate": b0_te_pass,
            "test_verifier_reward": b0_te_rew,
            "test_verified_gt_nll": b0_gt_nll,
            "wt2_test_nll": b0_wt2_nll,
            "wt2_test_ppl": b0_wt2_ppl,
            "eval_wall_s": b0_wall_s,
        },
        "prior_s175c_05b_pinned": s175c_ref,
        "qwen15b_arm_summaries": summaries,
        "qwen15b_seed_runs": compact_runs,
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
        f"\n[S175d COMPLETE] Verdict={verdict_doc['overall_stage1_verdict']} | "
        f"KG-1p5B-1={verdict_doc['kill_gates']['KG-1p5B-1']['verdict']} | "
        f"KG-1p5B-2={verdict_doc['kill_gates']['KG-1p5B-2']['verdict']} | "
        f"PeakVRAM={peak_vram_all_mib:.1f} MiB | Wall={total_wall_s:.1f}s",
        flush=True,
    )
    return verdict_doc


def render_stage1_report(doc: dict[str, Any]) -> str:
    """Render concise, Law-4 honest STAGE1_REPORT.md directly from verified STAGE1_VERDICT.json."""
    kg = doc["kill_gates"]
    s15 = doc["qwen15b_arm_summaries"]
    b0 = doc["b0_base_1p5b_a16"]
    s05 = doc["prior_s175c_05b_pinned"]
    st = doc["statistical_comparisons"]
    pv = doc["peak_vram_summary_mib"]
    cal = doc["phase0_train_only_calibration"]
    sq = doc["siliquant_1p5b_verification"]

    b1_st = st["b1_vs_b0_nll_reduction"]
    b2_st = st["b2_vs_b0_nll_reduction"]
    k2 = st["kg_1p5b_2_b2_vs_b1_efficiency"]

    lines = [
        "# Track S175d (`EXP-Q55d`) — Scaling Zero-Backprop `LoRA-ES` to Full `28/28L` `Qwen2.5-1.5B-Siliquant-A16-BlockH4` (`< 6.5 GiB` VRAM) + Portal 216 Mid-Stack Ablation Stage-1 Report",
        "",
        f"- **Track / Queue / Preregistration:** `{doc['track_id']}` / `{doc['queue_id']}` / `{doc['prereg_id']}` (`SHA-256: {doc['prereg_sha256']}`)",
        f"- **Overall Stage-1 Disposition:** **`{doc['overall_stage1_verdict']}`** (`passed={doc['passed_gates']}`, `killed={doc['killed_gates']}`)",
        f"- **Hardware & Governance:** `{doc['gpu_pre_run']['name']}` (`{doc['gpu_pre_run']['memory_total_mib']} MiB`), overall peak VRAM **`{pv['overall_peak_vram_mib']:.1f} MiB`** (`{pv['overall_peak_vram_mib']/1024.0:.2f} GiB < 6.5 GiB`, alloc `{pv['peak_allocated_mib']:.1f} MiB`), wall-clock **`{doc['total_wall_clock_s']:.1f} s`** (`{doc['total_wall_clock_s']/60.0:.2f} min`, `within_12min_budget={doc['within_12min_budget']}`), `0 B` backprop activations, `0` SECDED syndromes across all `{sq['pre_run_syndrome_check']['total_a16_blocks']:,}` `A_16` blocks (pre & post), `WEIGHTS = 0` inside `expedition/`, `energy_power_status = {doc['energy_power_status']}`.",
        f"- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: {doc['payload_sha256']}`)",
        "",
        "---",
        "",
        "## 1. Law-4 Programmatic Kill-Gate Scorecard",
        "",
        "| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |",
        "|---|---|---|---|",
        (
            f"| **`KG-1p5B-1`** (Strict Zero-Backprop Victory on `1.5B` `< 6.5 GiB`) | `B1_LoRA_ES_Uniform_28L` (or `B2`) strictly beats `B0_Base_1p5B` (`{b0['test_verified_gt_nll']:.4f}` GT NLL) across `5/5` seeds (`p_1sided=0.03125`) & item 95% CI `> 0`, WT2 drift `<= +0.15`, sidecar `< 10 MiB`, peak `< 6.5 GiB`, `0` SECDED, `0 B` backprop | "
            f"`B1`: **`{b1_st['mean_reduction']:+.4f}` nats** (`{b1_st['seeds_beating_b0']}/5` seeds, `p_1s={b1_st['seed_p_1sided']:.5f}`, CI `[{b1_st['item_boot']['ci95_lo']:+.4f}, {b1_st['item_boot']['ci95_hi']:+.4f}]`, WT2 `{st['b1_vs_b0_wt2_nll_delta']:+.4f}`); "
            f"`B2`: **`{b2_st['mean_reduction']:+.4f}` nats** (`{b2_st['seeds_beating_b0']}/5` seeds, `p_1s={b2_st['seed_p_1sided']:.5f}`, CI `[{b2_st['item_boot']['ci95_lo']:+.4f}, {b2_st['item_boot']['ci95_hi']:+.4f}]`, WT2 `{st['b2_vs_b0_wt2_nll_delta']:+.4f}`); "
            f"peak `{pv['overall_peak_vram_mib']:.1f} MiB`, `syn={st['total_secded_syndromes']}` | "
            f"**`{kg['KG-1p5B-1']['verdict']}`** |"
        ),
        (
            f"| **`KG-1p5B-2`** (Portal 216 Mid-Stack Band Efficiency) | `B2_LoRA_ES_MidStack_P216` (`14/28L`, `L10..23`) retains `>= 75%` of `B1`'s GT NLL gain at strictly lower WT2 drift (`<= +0.15`) and strictly lower train & arm wall time | "
            f"Retention: **`{100.0*k2['b2_over_b1_gain_retention']:.1f}%`** (`{k2['b2_mean_nll_reduction']:+.4f}` vs `{k2['b1_mean_nll_reduction']:+.4f}` nats); "
            f"WT2 drift: `{st['b2_vs_b0_wt2_nll_delta']:+.4f}` vs `{st['b1_vs_b0_wt2_nll_delta']:+.4f}` (`B1-B2={k2['wt2_reduction_b1_minus_b2']:+.4f}`); "
            f"Train wall: `{k2['b2_total_wall_train_s']:.1f} s` vs `{k2['b1_total_wall_train_s']:.1f} s`; "
            f"Arm wall: `{k2['b2_total_wall_s']:.1f} s` vs `{k2['b1_total_wall_s']:.1f} s` | "
            f"**`{kg['KG-1p5B-2']['verdict']}`** |"
        ),
        "",
        "---",
        "",
        "## 2. Held-Out `128`-Item Countdown & WikiText-2 Comparison (`n = 5` AB/BA Seeds, `<= 57` Evals/Seed)",
        "",
        "| Arm | Active Subspace (`d`) | Adapter Footprint | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | Peak VRAM Alloc/Resv (`MiB`) | Train / Arm Wall (`s`) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| **`B0_Base_1p5B`** (`4.5 bpw` `A_16`, `28/28L`, `0` ES) | `0` | `+0 B` | `{100*b0['test_exact_pass_rate']:.2f}%` | `{b0['test_verifier_reward']:.4f}` | `{b0['test_verified_gt_nll']:.4f}` | `{b0['wt2_test_nll']:.4f}` (`{b0['wt2_test_ppl']:.2f}`) | `{pv['resident_model_allocated_mib']:.1f} / —` | `— / {b0['eval_wall_s']:.1f}` |",
    ]
    for arm_k, d_lbl in (
        ("B1_LoRA_ES_Uniform_28L", "`1,089,536` (`28/28L`)"),
        ("B2_LoRA_ES_MidStack_P216", "`544,768` (`14/28L`, `L10..23`)"),
    ):
        s = s15[arm_k]
        lines.append(
            f"| **`{arm_k}`** | {d_lbl} | `+{s['adapter_state_mib_fp32']:.2f} MiB` | `{100*s['mean_test_exact_pass_rate']:.2f}%` | "
            f"`{s['mean_test_verifier_reward']:.4f}` | `{s['mean_test_verified_gt_nll']:.4f}` | "
            f"`{s['mean_wt2_test_nll']:.4f}` (`{s['mean_wt2_test_ppl']:.2f}`) | "
            f"`{s['max_peak_vram_allocated_mib']:.1f} / {s['max_peak_vram_reserved_mib']:.1f}` | "
            f"`{s['total_wall_train_s']:.1f} / {s['total_wall_s']:.1f}` |"
        )
    lines.extend(
        [
            "",
            f"- **Cross-Scale Context (`Track S175c` `0.5B` Pinned Reference):** `0.5B` `A0_Base` GT NLL `{s05['a0_base_gt_nll']:.4f}` -> `L1_Uniform` `{s05['l1_uniform_24l_gt_nll']:.4f}` (`+{s05['l1_uniform_24l_gain_nats']:.4f}` nats, Pass@1 `{100*s05['a0_base_pass1']:.2f}%` -> `{100*s05['l1_uniform_24l_pass1']:.2f}%`, peak `{s05['peak_vram_05b_mib']:.1f} MiB`).",
            f"- **Phase-0 Train-Only Calibration (`32`-item disjoint `cal_ds`, `B0` `cal_nll = {cal['b0_base_cal_gt_nll']:.4f}`, `prompt_kl <= {cal['prompt_kl_trust_cap']}`):** Selected `eta_B1 = {cal['selected_eta_b1_uniform']}`, `eta_B2 = {cal['selected_eta_b2_midstack']}`.",
            "",
            "---",
            "",
            "## 3. Per-Seed Results (`SEEDS = [1751..1755]`, AB/BA Thermal-Balanced Interleaving)",
            "",
            "| Arm | Seed | Slot | Pass@1 | Verifier Rew | GT NLL (dB0) | WT2 NLL (dB0) | Prompt KL | Accepted | `Delta_W` RMS | Evals | Train / Arm (`s`) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for arm_k in ("B1_LoRA_ES_Uniform_28L", "B2_LoRA_ES_MidStack_P216"):
        for r in doc["qwen15b_seed_runs"][arm_k]:
            lines.append(
                f"| `{arm_k}` | `{r['seed']}` | `{r['execution_order_slot']}` | `{100*r['test_exact_pass_rate']:.2f}%` | "
                f"`{r['test_verifier_reward']:.4f}` | `{r['test_verified_gt_nll']:.4f}` (`{r['test_verified_gt_nll']-b0['test_verified_gt_nll']:+.4f}`) | "
                f"`{r['wt2_test_nll']:.4f}` (`{r['wt2_test_nll']-b0['wt2_test_nll']:+.4f}`) | `{r['post_prompt_kl_to_b0']:.4f}` | "
                f"`{r['accepted_total_steps']}/{N_ITERS_15B}` | `{r['delta_w_rms']:.4f}` | `{r['eval_count']}` | "
                f"`{r['wall_train_s']:.1f} / {r['wall_s']:.1f}` |"
            )
    lines.extend(
        [
            "",
            "---",
            "",
            "## 4. Phase-0 Train-Only Calibration Grid (Disjoint `cal_ds`, Zero Test/WT2 Touch)",
            "",
            "| Arm Scope | `eta` | `cal_ds` GT NLL | Delta vs `B0` `cal` | `train_ds` GT NLL | Prompt KL to `B0` | Accepted Steps | `Delta_W` RMS | Evals |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for fam, rows in (
        ("B1_Uniform_28L", cal["b1_uniform_grid_results"]),
        ("B2_MidStack_P216_14L", cal["b2_midstack_grid_results"]),
    ):
        for r in rows:
            lines.append(
                f"| `{fam}` | `{r['eta']}` | `{r['cal_gt_nll']:.4f}` | `{r['cal_nll_delta_vs_b0']:+.4f}` | "
                f"`{r['train_gt_nll']:.4f}` | `{r['train_prompt_kl_to_b0']:.4f}` | `{r['accepted_total_steps']}/{N_CAL_ITERS_15B}` | "
                f"`{r['delta_w_rms']:.4f}` | `{r['eval_count']}` |"
            )
    lines.extend(["", "---", "", "## 5. Pinned Anchor Provenance (`SHA-256` Verified on Disk)", ""])
    for k, h in sorted(doc["pinned_anchors_sha256"].items()):
        lines.append(f"- `{k}`: `{h}`")
    lines.append(f"- `model_safetensors_1p5b_siliquant`: `{sq['model_safetensors_sha256']}`")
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
    _require(doc.get("zero_backprop_activations") is True, "BAD_BWD_FLAG", "zero_backprop_activations must be True")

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
        prog="s175d_1p5b_lora_es.py",
        description="Track S175d (EXP-Q55d) 1.5B Zero-Backprop LoRA-ES + Portal 216 Mid-Stack Ablation Stage-1",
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
    except S175dError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
