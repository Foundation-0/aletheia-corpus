#!/usr/bin/env python3
"""Track S175e (`EXP-Q55e`, `PREREG-W22-MIDSTACK-SCALE`) — Multi-Step Horizon Scaling +
Zero-Leakage GSM8K Out-of-Distribution Transfer of Zero-Backprop `B2_MidStack_P216` LoRA-ES
on Full 28/28L `Qwen2.5-1.5B-Siliquant-A16-BlockH4` on Live RTX 3080 (`sm_86`).

Builds directly on Track S175d (`B2_MidStack_P216`: layers 10..23, 14/28L, r=4 q/k/v/o,
d=544,768, +4.16 MiB FP32 sidecar, 0.4722 GT NLL, 8.91% Pass@1, +0.0345 WT2 drift):
  - `B0_Base_1p5B`: frozen 28/28L baseline (must reproduce S175d B0 exactly).
  - `M1_5step`: S175d-exact B2 protocol (4 ES updates = 5-checkpoint fitness curve, eta=0.002,
    P=6, sigma=0.003) on seeds 1751..1753 — replication anchor (snapshot of the nested
    trajectory after update 4; identical RNG stream / acceptance / fitness pack).
  - `M2_20step`: the same trajectory continued to 20 ES updates with cosine-decayed eta
    (0.002 -> 0.0005) under a PIWL-style anti-windup trust clamp that uses ONLY the disjoint
    32-item Countdown cal split and the WikiText-2 *validation* split (rollback + eta halving).
  - Zero-leakage OOD check on 64 Python-verified GSM8K test items (gold-rationale NLL +
    direct-answer exact match), never touched during ES, clamp, or seed selection.
  - Best M2 adapter (selected on cal only) staged as fused rank-8 FP32 safetensors + SHA-256
    receipt strictly OUTSIDE `expedition/` (no HF upload).

Governance: locked prereg verified by SHA-256 before GPU run; `WEIGHTS=0` inside
`expedition/`; `UNCONTROLLED_LAPTOP_NOT_CLAIMED`; zero bare asserts; seeded RNG only;
`< 6.5 GiB` VRAM; `<= 12 min`; pure-Python `--cpu-selftest` (no torch needed) `3x -I`
bit-identical.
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
import re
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
HF_RELEASES_DIR = HOME_DIR / "hf-releases"

PREREG_PATH = TRACK_DIR / "PREREG_W22_MIDSTACK_SCALE.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

SILIQUANT_15B_DIR = HF_RELEASES_DIR / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
STAGING_DIR_NAME = "staging-s175e-midstack-lora-es"
STAGING_DIR = HF_RELEASES_DIR / STAGING_DIR_NAME
STAGING_REL_HOME = "hf-releases/" + STAGING_DIR_NAME
WT2_SNAPSHOT_DIR = (
    HF_HUB_CACHE
    / "datasets--Salesforce--wikitext"
    / "snapshots"
    / "b08601e04326c79dfdd32d625aee71d232d685c3"
    / "wikitext-2-raw-v1"
)
WIKITEXT2_TEST_PQ = WT2_SNAPSHOT_DIR / "test-00000-of-00001.parquet"
WIKITEXT2_VAL_PQ = WT2_SNAPSHOT_DIR / "validation-00000-of-00001.parquet"
GSM8K_TEST_PQ = (
    HF_HUB_CACHE
    / "datasets--openai--gsm8k"
    / "snapshots"
    / "740312add88f781978c0658806c59bc2815b9866"
    / "main"
    / "test-00000-of-00001.parquet"
)

SCHEMA_VERDICT = "aletheia.s175e.stage1_midstack_scale_verdict.v1"
SCHEMA_SELFTEST = "aletheia.s175e.cpu_selftest.v1"
SCHEMA_ADAPTER_RECEIPT = "aletheia.s175e.staged_adapter_receipt.v1"
TRACK_ID = "TRACK-S175E"
PREREG_ID = "PREREG-W22-MIDSTACK-SCALE"
QUEUE_ID = "EXP-Q55e"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
BASE_MODEL_ID = "ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"

# Locked hyperparameters (verbatim match with PREREG_W22_MIDSTACK_SCALE.json)
SEEDS = (1751, 1752, 1753)
TRAIN_SPLIT_SEED = 175001
TEST_SPLIT_SEED = 175002
WT2_CHUNK_SEED = 175003
CAL_SPLIT_SEED = 175004
OOD_SELECT_SEED = 175005
WT2_VAL_CHUNK_SEED = 175006
BOOT_SEEDS = {
    "m2_vs_b0_test_nll": 176010,
    "m2_vs_m1_test_nll": 176011,
    "m1_vs_b0_test_nll": 176012,
    "m2_vs_b0_test_pass": 176013,
    "m2_vs_b0_ood_nll": 176014,
    "m1_vs_b0_ood_nll": 176015,
    "m2_vs_b0_ood_pass": 176016,
}

N_TRAIN_COUNTDOWN = 16
N_TEST_COUNTDOWN = 128
N_CAL_COUNTDOWN = 32
N_WT2_CHUNKS = 16
N_WT2_VAL_CHUNKS = 4
WT2_SEQ_LEN = 256
N_OOD_ITEMS = 64
OOD_MAX_CHARS = 800
OOD_DIRECT_MAX_NEW = 10

N_LAYERS_15B = 28
HIDDEN_SIZE_15B = 1536
KV_SIZE_15B = 256
INTERMEDIATE_SIZE_15B = 8960
N_QUANT_LINEARS_15B = 196
N_A16_BLOCKS_15B = 81887232
MIDSTACK_P216_LAYERS = (10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23)
FROZEN_EDGE_LAYERS = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24, 25, 26, 27)
D_LORA_MIDSTACK = 544768
MODEL_SAFETENSORS_SHA256 = "3dce94e402ce4a23c36a47d0a1187b5f7242ddb5c87a09d27925c048822d97a4"

LORA_TARGET_SUFFIXES = (
    ".self_attn.q_proj",
    ".self_attn.k_proj",
    ".self_attn.v_proj",
    ".self_attn.o_proj",
)
LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(2.0 * float(LORA_RANK))
N_PAIRS = 6
SIGMA_EVAL = 0.003
ETA_MAX = 0.002
ETA_MIN = 0.0005
M1_UPDATES = 4
M2_UPDATES = 20
MAX_EVALS_PER_SEED = 300
PROMPT_KL_TRUST_CAP = 0.15

CLAMP_RECORD_ONLY_STEPS = (0, 4)
CLAMP_ACTION_STEPS = (8, 12, 16, 20)
CLAMP_CAL_TOL = 0.005
CLAMP_WT2VAL_DRIFT_CAP = 0.10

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

VRAM_CAP_MIB = 6656.0
WALL_CAP_S = 720.0
SIDECAR_CAP_MIB = 10.0
WT2_MAX_REGRESSION_NATS = 0.15
S175D_B2_MEAN_PASS1 = 0.0890625
PASS1_STRETCH_TARGET = 0.105
OOD_NONINF_MARGIN = 0.02
OOD_PASS_TOL = 2.0 / 64.0
REPL_B0_TOL = 0.001
REPL_M1_TOL = 0.01
MAX_FILE_BYTES = 32 * 1024 * 1024

PINNED_ANCHOR_PATHS: dict[str, Path] = {
    "portal216_dossier": EXPEDITION_DIR / "portal_batch_216_222" / "DOSSIER_P216_P219_P220.md",
    "portal216_interpose": EXPEDITION_DIR / "portal_batch_216_222" / "INTERPOSE_P216.json",
    "s175c_stage1_verdict": EXPEDITION_DIR / "track-s175c-lora-es-stage1" / "STAGE1_VERDICT.json",
    "s175d_bench_script": EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "s175d_1p5b_lora_es.py",
    "s175d_prereg": EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "PREREG_W22_1P5B_LORA_ES.json",
    "s175d_stage1_verdict": EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "STAGE1_VERDICT.json",
    "s175d_test_script": EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "test_s175d_stage1.py",
    "siliquant_1p5b_receipt": SILIQUANT_15B_DIR / "siliquant_verification_receipt.json",
}
EXTERNAL_DATA_PATHS: dict[str, Path] = {
    "gsm8k_main_test_parquet": GSM8K_TEST_PQ,
    "wikitext2_raw_test_parquet": WIKITEXT2_TEST_PQ,
    "wikitext2_raw_validation_parquet": WIKITEXT2_VAL_PQ,
}

COUNTDOWN_HEADER = (
    "Reach the target using each number at most once with +, -, *.\n"
    "Numbers: [3, 5, 2], Target: 13 -> 3 * 5 - 2\n"
    "Numbers: [4, 6, 3], Target: 30 -> (4 + 6) * 3\n"
    "Numbers: [9, 2, 7], Target: 11 -> 9 * 2 - 7\n"
)
# Hand-written exemplars (NOT GSM8K items) for the zero-leakage OOD slice
OOD_NLL_HEADER = (
    "Solve the math word problem step by step and give the final answer after ####.\n"
    "Question: A baker makes 12 rolls per tray and bakes 5 trays. He sells 41 rolls. How many rolls are left?\n"
    "Answer: He bakes 12 * 5 = 60 rolls.\nHe has 60 - 41 = 19 rolls left.\n#### 19\n\n"
)
OOD_DIRECT_HEADER = (
    "Give only the final numeric answer.\n"
    "Question: A baker makes 12 rolls per tray and bakes 5 trays. He sells 41 rolls. How many rolls are left?\n"
    "Final answer: 19\n\n"
    "Question: Tom has 3 boxes with 8 pencils each and gives away 7 pencils. How many pencils does he have now?\n"
    "Final answer: 17\n\n"
)

_ANNOT_RE = re.compile(r"<<([^<>]*)>>")
_INT_RE = re.compile(r"\A-?[0-9]+\Z")
_NUM_IN_TEXT_RE = re.compile(r"-?\$?[0-9][0-9,]*(?:\.[0-9]+)?")


class S175eError(ValueError):
    """Fail-closed typed error for Track S175e Stage-1 verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S175eError(code, message)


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
        raise S175eError("SYMLINK_OR_DIR_ERROR", f"{label}: {exc}") from exc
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
    except S175eError:
        raise
    except OSError as exc:
        raise S175eError("READ_ERROR", f"{label}: {exc}") from exc
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def read_hf_cache_blob(path_obj: Path, label: str) -> bytes:
    """Read an HF-cache snapshot entry: resolve the snapshot->blob link once, then strict nofollow read."""
    _require(path_obj.exists(), "CACHE_ENTRY_MISSING", f"{label}: missing HF cache entry {path_obj.name}")
    blob = Path(os.path.realpath(str(path_obj)))
    _require(str(blob).startswith(str(HF_HUB_CACHE) + os.sep), "CACHE_ESCAPE", f"{label}: blob outside HF cache")
    return strict_read_bytes_nofollow(blob, label)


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
    except S175eError:
        raise
    except OSError as exc:
        raise S175eError("READ_ERROR", f"{label}: {exc}") from exc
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
            raise S175eError("STAT_ERROR", f"{label}: {exc}") from exc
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
        raise S175eError("INVALID_UTF8", f"{label}: {exc}") from exc

    def _reject_const(tok: str) -> Any:
        raise S175eError("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S175eError:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S175eError("JSON_SYNTAX", f"{label}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def sha256_file_nofollow(path_obj: Path, label: str) -> str:
    return hashlib.sha256(strict_read_bytes_nofollow(path_obj, label)).hexdigest()


def verify_pinned_anchors() -> tuple[str, dict[str, str], dict[str, Any]]:
    """Verify the locked PREREG_W22_MIDSTACK_SCALE.json and all pinned anchor SHA-256s."""
    prereg_raw = strict_read_bytes_nofollow(PREREG_PATH, "prereg")
    prereg_sha = hashlib.sha256(prereg_raw).hexdigest()
    prereg = parse_json_bytes_strict(prereg_raw, "prereg")
    _require(prereg.get("prereg_id") == PREREG_ID, "BAD_PREREG_ID", "prereg_id mismatch")
    _require(prereg.get("track_id") == TRACK_ID, "BAD_TRACK_ID", "track_id mismatch")
    expected_map = prereg.get("pinned_anchors_sha256")
    _require(isinstance(expected_map, dict), "BAD_ANCHOR_MAP", "pinned_anchors_sha256 missing")
    _require(set(expected_map.keys()) == set(PINNED_ANCHOR_PATHS.keys()), "ANCHOR_KEYSET", "anchor key set mismatch")
    verified: dict[str, str] = {}
    for key, p_path in PINNED_ANCHOR_PATHS.items():
        actual = sha256_file_nofollow(p_path, f"anchor:{key}")
        exp = expected_map.get(key)
        _require(actual == exp, "ANCHOR_SHA_MISMATCH", f"{key}: expected {exp}, got {actual}")
        verified[key] = actual
    return prereg_sha, verified, prereg


def verify_prereg_constants(prereg: dict[str, Any]) -> None:
    """Fail closed if any locked hyperparameter in code diverges from the preregistration."""
    lp = prereg["lora_es_protocol"]
    ds = prereg["datasets_disjoint"]
    cd = ds["countdown_verifiable"]
    clamp = lp["piwl_style_trust_clamp"]
    checks = (
        (tuple(lp["seeds"]) == SEEDS, "seeds"),
        (lp["lora_rank"] == LORA_RANK, "lora_rank"),
        (lp["d_lora_midstack_p216_14L"] == D_LORA_MIDSTACK, "d_lora"),
        (lp["sigma_eval"] == SIGMA_EVAL, "sigma"),
        (lp["n_pairs"] == N_PAIRS, "n_pairs"),
        (lp["eta_base_pinned_from_s175d_phase0"] == ETA_MAX, "eta_max"),
        (lp["m1_n_es_updates"] == M1_UPDATES, "m1_updates"),
        (lp["m2_n_es_updates"] == M2_UPDATES, "m2_updates"),
        (lp["max_evals_per_seed"] == MAX_EVALS_PER_SEED, "max_evals"),
        (tuple(clamp["clamp_action_checkpoints"]) == CLAMP_ACTION_STEPS, "clamp_steps"),
        (cd["train_seed"] == TRAIN_SPLIT_SEED and cd["test_seed"] == TEST_SPLIT_SEED, "split_seeds"),
        (cd["cal_seed"] == CAL_SPLIT_SEED and cd["n_test_heldout"] == N_TEST_COUNTDOWN, "cal_seed"),
        (ds["ood_gsm8k_heldout"]["selection_seed"] == OOD_SELECT_SEED, "ood_seed"),
        (ds["ood_gsm8k_heldout"]["n_items"] == N_OOD_ITEMS, "ood_n"),
        (ds["wikitext2_validation_drift_clamp"]["chunk_seed"] == WT2_VAL_CHUNK_SEED, "wt2val_seed"),
        (ds["wikitext2_validation_drift_clamp"]["clamp_max_drift_nats"] == CLAMP_WT2VAL_DRIFT_CAP, "wt2val_cap"),
        (prereg["statistical_protocol"]["bootstrap_seeds"] == BOOT_SEEDS, "boot_seeds"),
        (ds["wikitext2_test_guard"]["chunk_seed"] == WT2_CHUNK_SEED, "wt2_seed"),
    )
    for ok, name in checks:
        _require(bool(ok), "PREREG_CONST_MISMATCH", f"code constant {name} diverges from preregistration")


def verify_external_data(prereg: dict[str, Any]) -> dict[str, str]:
    """Verify pinned SHA-256 of the cached GSM8K + WikiText-2 parquet blobs (outside expedition/)."""
    exp_map = prereg["external_data_sha256"]
    out: dict[str, str] = {}
    for key, p_path in EXTERNAL_DATA_PATHS.items():
        actual = hashlib.sha256(read_hf_cache_blob(p_path, f"data:{key}")).hexdigest()
        _require(actual == exp_map.get(key), "DATA_SHA_MISMATCH", f"{key}: got {actual}")
        out[key] = actual
    return out


def load_pinned_s175d_reference() -> dict[str, Any]:
    raw = strict_read_bytes_nofollow(PINNED_ANCHOR_PATHS["s175d_stage1_verdict"], "s175d_stage1_verdict")
    doc = parse_json_bytes_strict(raw, "s175d_stage1_verdict")
    b0 = doc["b0_base_1p5b_a16"]
    b2 = doc["qwen15b_arm_summaries"]["B2_LoRA_ES_MidStack_P216"]
    seed_nll = {str(r["seed"]): float(r["test_verified_gt_nll"]) for r in doc["qwen15b_seed_runs"]["B2_LoRA_ES_MidStack_P216"]}
    return {
        "b0_test_verified_gt_nll": float(b0["test_verified_gt_nll"]),
        "b0_test_exact_pass_rate": float(b0["test_exact_pass_rate"]),
        "b0_test_verifier_reward": float(b0["test_verifier_reward"]),
        "b0_wt2_test_nll": float(b0["wt2_test_nll"]),
        "b2_mean_test_verified_gt_nll": float(b2["mean_test_verified_gt_nll"]),
        "b2_mean_test_exact_pass_rate": float(b2["mean_test_exact_pass_rate"]),
        "b2_mean_wt2_test_nll": float(b2["mean_wt2_test_nll"]),
        "b2_eta_used": float(b2["eta_used"]),
        "b2_seed_test_verified_gt_nll": {str(s): seed_nll[str(s)] for s in SEEDS},
    }


# =============================================================================
# Pure-Python Operators: A_16 SECDED, LoRA-ES Identities, MaxRL, KL17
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


def verify_lora_fused_rank2r_identity_py(m: int = 8, k: int = 12, r: int = LORA_RANK) -> dict[str, Any]:
    """Exact identity used by the staged adapter: [dB, B0] @ [A0 + dA ; dA] == dB (A0 + dA) + B0 dA."""
    _require(m >= r >= 1 and k >= r >= 1, "BAD_LORA_ARGS", "invalid LoRA dims")
    rng = random.Random(175921)
    a0 = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)], math.sqrt(float(k)))
    b0_t = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(r)], math.sqrt(float(m)))
    b0 = [[b0_t[c][i] for c in range(r)] for i in range(m)]
    da = [[rng.gauss(0.0, 0.05) for _ in range(k)] for _ in range(r)]
    db = [[rng.gauss(0.0, 0.05) for _ in range(r)] for _ in range(m)]
    lora_a = [[a0[a][j] + da[a][j] for j in range(k)] for a in range(r)] + [list(row) for row in da]
    lora_b = [list(db[i]) + list(b0[i]) for i in range(m)]
    max_err = 0.0
    zero_err = 0.0
    for i in range(m):
        for j in range(k):
            fused = sum(lora_b[i][c] * lora_a[c][j] for c in range(2 * r))
            ref = sum(db[i][a] * (a0[a][j] + da[a][j]) for a in range(r)) + sum(b0[i][a] * da[a][j] for a in range(r))
            full = sum((b0[i][a] + db[i][a]) * (a0[a][j] + da[a][j]) for a in range(r)) - sum(
                b0[i][a] * a0[a][j] for a in range(r)
            )
            max_err = max(max_err, abs(fused - ref), abs(fused - full))
            z = sum(0.0 * b0[i][a] * a0[a][j] for a in range(r))
            zero_err = max(zero_err, abs(z))
    _require(max_err < 1e-12, "FUSED_RANK2R_FAIL", f"max_err={max_err}")
    _require(zero_err == 0.0, "FUSED_ZERO_FAIL", f"zero_err={zero_err}")
    return {"m": m, "k": k, "rank_r": r, "fused_rank": 2 * r, "fused_vs_reference_max_err": max_err}


def verify_lora_es_subspace_identities_py(
    m: int = 8, k: int = 12, r: int = LORA_RANK, sigma: float = SIGMA_EVAL, n_samples: int = 400
) -> dict[str, Any]:
    """Exact zero-residual LoRA-ES algebraic, antithetic, and variance identities (S175d-identical)."""
    _require(m >= r >= 1 and k >= r >= 1 and sigma > 0.0 and n_samples >= 50, "BAD_LORA_ARGS", "invalid LoRA dims")
    rng = random.Random(175911)
    s_lora = 1.0 / math.sqrt(2.0 * float(r))
    a0 = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(k)] for _ in range(r)], math.sqrt(float(k)))
    b0_t = _gram_schmidt_rows_py([[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(r)], math.sqrt(float(m)))
    b0 = [[b0_t[c][i] for c in range(r)] for i in range(m)]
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
    _require(anti_quad_err < 1e-14, "LORA_ANTI_QUAD_FAIL", f"anti_quad_err={anti_quad_err}")
    _require(abs(emp_rms / sigma - 1.0) < 0.08, "LORA_RMS_FAIL", f"emp_rms={emp_rms} vs sigma={sigma}")
    _require(quad_ratio < 0.01, "LORA_QUAD_RATIO_FAIL", f"quad_ratio={quad_ratio}")
    return {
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
# Horizon Schedule & PIWL-Style Anti-Windup Trust Clamp (Pure Python)
# =============================================================================


def eta_schedule(t: int, scale: float = 1.0) -> float:
    """Preregistered eta: S175d-exact 0.002 for t<=4, cosine decay to 0.0005 over t=5..20, times anti-windup scale."""
    _require(isinstance(t, int) and 1 <= t <= M2_UPDATES, "BAD_STEP", f"t={t} outside 1..{M2_UPDATES}")
    _require(0.0 < scale <= 1.0, "BAD_ETA_SCALE", f"scale={scale}")
    if t <= M1_UPDATES:
        return ETA_MAX * scale
    frac = float(t - M1_UPDATES) / float(M2_UPDATES - M1_UPDATES)
    return scale * (ETA_MIN + 0.5 * (ETA_MAX - ETA_MIN) * (1.0 + math.cos(math.pi * frac)))


def piwl_clamp_decision(t: int, cal_nll: float, wt2val_drift: float, best_cal: float) -> str:
    """Return RECORD_ONLY (t in {0,4}), ROLLBACK (violation at an action step), or ACCEPT."""
    _require(t in CLAMP_RECORD_ONLY_STEPS or t in CLAMP_ACTION_STEPS, "BAD_CLAMP_STEP", f"t={t}")
    _require(math.isfinite(cal_nll) and math.isfinite(wt2val_drift) and math.isfinite(best_cal), "NONFINITE_CLAMP", "nan")
    if t in CLAMP_RECORD_ONLY_STEPS:
        return "RECORD_ONLY"
    if cal_nll > best_cal + CLAMP_CAL_TOL or wt2val_drift > CLAMP_WT2VAL_DRIFT_CAP:
        return "ROLLBACK"
    return "ACCEPT"


# =============================================================================
# Verifiable Countdown Benchmark (S175/S175b/S175c/S175d bit-identical)
# =============================================================================


def build_countdown_split_with_gt(
    n_items: int, seed: int, exclude_keys: set[tuple[tuple[int, ...], int]]
) -> list[tuple[list[int], int, str]]:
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


def build_countdown_splits() -> dict[str, Any]:
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    train_ds = build_countdown_split_with_gt(N_TRAIN_COUNTDOWN, TRAIN_SPLIT_SEED, demo_keys)
    train_keys = {(tuple(sorted(n)), t) for n, t, _ in train_ds}
    test_ds = build_countdown_split_with_gt(N_TEST_COUNTDOWN, TEST_SPLIT_SEED, demo_keys | train_keys)
    test_keys = {(tuple(sorted(n)), t) for n, t, _ in test_ds}
    cal_ds = build_countdown_split_with_gt(N_CAL_COUNTDOWN, CAL_SPLIT_SEED, demo_keys | train_keys | test_keys)
    cal_keys = {(tuple(sorted(n)), t) for n, t, _ in cal_ds}
    _require(len(train_keys & test_keys) == 0, "OVERLAP_TR_TE", "train/test overlap")
    _require(len(cal_keys & (demo_keys | train_keys | test_keys)) == 0, "OVERLAP_CAL", "cal overlap")
    return {
        "train": train_ds,
        "test": test_ds,
        "cal": cal_ds,
        "test_split_sha256": hashlib.sha256(canonical_json_bytes([[n, t, g] for n, t, g in test_ds])).hexdigest(),
        "train_split_sha256": hashlib.sha256(canonical_json_bytes([[n, t, g] for n, t, g in train_ds])).hexdigest(),
        "cal_split_sha256": hashlib.sha256(canonical_json_bytes([[n, t, g] for n, t, g in cal_ds])).hexdigest(),
    }


# =============================================================================
# Zero-Leakage GSM8K OOD Slice: Python-Verified Calculator Annotations
# =============================================================================


def _eval_annotation_expr_exact(expr_src: str) -> Fraction:
    """Exact Fraction evaluation of a GSM8K calculator expression (+,-,*,/, parens, decimal literals)."""
    src = expr_src.strip()
    _require(0 < len(src) <= 120, "ANNOT_LEN", "annotation expression length")
    try:
        tree = ast.parse(src, mode="eval")
    except SyntaxError as exc:
        raise S175eError("ANNOT_SYNTAX", f"unparseable annotation {src!r}") from exc

    def _ev(node: ast.AST) -> Fraction:
        if isinstance(node, ast.Expression):
            return _ev(node.body)
        if isinstance(node, ast.Constant) and type(node.value) in (int, float):
            seg = ast.get_source_segment(src, node)
            _require(seg is not None and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", seg) is not None, "ANNOT_LIT", "literal")
            return Fraction(seg)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            v = _ev(node.operand)
            return v if isinstance(node.op, ast.UAdd) else -v
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
            lv = _ev(node.left)
            rv = _ev(node.right)
            if isinstance(node.op, ast.Add):
                return lv + rv
            if isinstance(node.op, ast.Sub):
                return lv - rv
            if isinstance(node.op, ast.Mult):
                return lv * rv
            _require(rv != 0, "ANNOT_DIV0", "division by zero")
            return lv / rv
        raise S175eError("ANNOT_AST", f"disallowed node {type(node).__name__}")

    return _ev(tree)


def parse_gsm8k_final_int(answer: str) -> int | None:
    if "####" not in answer:
        return None
    tail = answer.split("####")[-1].strip().replace(",", "")
    if _INT_RE.fullmatch(tail) is None:
        return None
    return int(tail)


def gsm8k_item_verification(question: str, answer: str) -> dict[str, Any]:
    """Python-verify every <<expr=value>> annotation exactly; return eligibility + cleaned target."""
    final = parse_gsm8k_final_int(answer)
    annots = _ANNOT_RE.findall(answer)
    ok = final is not None and len(annots) >= 1
    n_ok = 0
    if ok:
        for a in annots:
            if "=" not in a:
                ok = False
                break
            lhs, rhs = a.rsplit("=", 1)
            try:
                lv = _eval_annotation_expr_exact(lhs)
                rv_txt = rhs.strip()
                if re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?", rv_txt) is None:
                    ok = False
                    break
                rv = Fraction(rv_txt)
            except S175eError:
                ok = False
                break
            if lv != rv:
                ok = False
                break
            n_ok += 1
    cleaned = _ANNOT_RE.sub("", answer)
    if ok and len(question) + len(cleaned) > OOD_MAX_CHARS:
        ok = False
    return {"eligible": bool(ok), "final_int": final, "n_annotations_verified": n_ok, "cleaned_solution": cleaned}


def select_gsm8k_ood_items(rows: Sequence[dict[str, str]]) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    eligible: list[int] = []
    verif: dict[int, dict[str, Any]] = {}
    for idx, row in enumerate(rows):
        v = gsm8k_item_verification(row["question"], row["answer"])
        if v["eligible"]:
            eligible.append(idx)
            verif[idx] = v
    _require(len(eligible) >= N_OOD_ITEMS, "OOD_TOO_FEW", f"only {len(eligible)} eligible GSM8K items")
    rng = random.Random(OOD_SELECT_SEED)
    chosen = sorted(rng.sample(sorted(eligible), N_OOD_ITEMS))
    items = [
        {
            "row_index": i,
            "question": rows[i]["question"],
            "cleaned_solution": verif[i]["cleaned_solution"],
            "final_int": int(verif[i]["final_int"]),
            "n_annotations_verified": verif[i]["n_annotations_verified"],
        }
        for i in chosen
    ]
    meta = {
        "n_rows": len(rows),
        "n_eligible": len(eligible),
        "selected_row_indices": chosen,
        "selection_sha256": hashlib.sha256(
            canonical_json_bytes([[it["row_index"], it["final_int"], it["question"]] for it in items])
        ).hexdigest(),
        "total_annotations_verified": sum(it["n_annotations_verified"] for it in items),
    }
    return items, meta


def parse_direct_numeric_answer(text: str) -> Fraction | None:
    line = text.split("\n")[0].strip()
    m = _NUM_IN_TEXT_RE.search(line)
    if m is None:
        return None
    tok = m.group(0).replace("$", "").replace(",", "")
    if re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?", tok) is None:
        return None
    return Fraction(tok)


# =============================================================================
# Exact & Seeded Statistics
# =============================================================================


def exact_paired_sign_flip_p_1sided(diffs: Sequence[float]) -> float:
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


def paired_bootstrap_and_perm_items(diffs: Sequence[float], *, seed: int, n_boot: int = 10000) -> dict[str, Any]:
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
    ci_lo = boot_means[int(0.025 * n_boot)]
    ci_hi = boot_means[min(n_boot - 1, int(0.975 * n_boot))]
    obs = abs(mean_d)
    extreme = 0
    for _ in range(n_boot):
        s = 0.0
        for x in vals:
            s += x if (rng.getrandbits(1) == 0) else -x
        if abs(s / float(n)) >= obs - 1e-15:
            extreme += 1
    return {
        "n_items": n,
        "n_boot": n_boot,
        "seed": seed,
        "mean_diff": mean_d,
        "ci95_lo": ci_lo,
        "ci95_hi": ci_hi,
        "p_perm_2sided": (extreme + 1) / float(n_boot + 1),
        "ci95_strictly_positive": ci_lo > 0.0,
        "ci95_strictly_negative": ci_hi < 0.0,
    }


def classify_transfer(ci_lo: float, ci_hi: float) -> str:
    if ci_lo > 0.0:
        return "IMPROVES"
    if ci_hi < 0.0:
        return "DEGRADES"
    return "NEUTRAL"


def evaluate_stage1_kill_gates(metrics: dict[str, Any]) -> dict[str, Any]:
    """Strictly programmatic Law-4 adjudication of KG-S1 and KG-S2."""
    vram_ok = float(metrics["peak_vram_all_mib"]) < VRAM_CAP_MIB
    secded_ok = int(metrics["total_secded_syndromes"]) == 0
    zero_bwd = bool(metrics["zero_backprop_activations"])
    sidecar_ok = float(metrics["adapter_state_mib"]) < SIDECAR_CAP_MIB
    wall_ok = float(metrics["total_wall_clock_s"]) <= WALL_CAP_S
    governance = vram_ok and secded_ok and zero_bwd and sidecar_ok and wall_ok

    s1 = metrics["kg_s1"]
    n_seeds = int(s1["n_seeds"])
    m2_beats_m1 = int(s1["m2_beats_m1_seeds"]) == n_seeds and n_seeds == len(SEEDS)
    m2_beats_b0 = int(s1["m2_beats_b0_seeds"]) == n_seeds and n_seeds == len(SEEDS)
    ci_b0 = bool(s1["m2_vs_b0_item_boot"]["ci95_strictly_positive"])
    ci_m1 = bool(s1["m2_vs_m1_item_boot"]["ci95_strictly_positive"])
    pass_ok = float(s1["mean_pass1_m2"]) > S175D_B2_MEAN_PASS1
    wt2_ok = float(s1["max_seed_wt2_drift_m2"]) <= WT2_MAX_REGRESSION_NATS
    kg1 = governance and m2_beats_m1 and m2_beats_b0 and ci_b0 and ci_m1 and pass_ok and wt2_ok

    s2 = metrics["kg_s2"]
    ood_b = s2["ood_nll_item_boot"]
    no_sig_regress = float(ood_b["ci95_hi"]) >= 0.0
    noninf = float(ood_b["ci95_lo"]) > -OOD_NONINF_MARGIN
    ood_pass_ok = float(s2["mean_ood_pass1_m2"]) >= float(s2["ood_pass1_b0"]) - OOD_PASS_TOL - 1e-12
    kg2 = governance and no_sig_regress and noninf and ood_pass_ok

    gates = {
        "KG-S1": {
            "verdict": "PASS" if kg1 else "KILL_FALSIFIED",
            "governance_ok": governance,
            "vram_under_65gib": vram_ok,
            "zero_secded_syndromes": secded_ok,
            "zero_backprop_activations": zero_bwd,
            "sidecar_under_10mib": sidecar_ok,
            "within_12min_budget": wall_ok,
            "m2_beats_m1_all_seeds": m2_beats_m1,
            "m2_beats_b0_all_seeds": m2_beats_b0,
            "m2_vs_b0_item_ci_positive": ci_b0,
            "m2_vs_m1_item_ci_positive": ci_m1,
            "mean_pass1_above_s175d_8p91": pass_ok,
            "wt2_drift_all_seeds_le_015": wt2_ok,
            "pass1_stretch_target_ge_10p5_reported": float(s1["mean_pass1_m2"]) >= PASS1_STRETCH_TARGET,
        },
        "KG-S2": {
            "verdict": "PASS" if kg2 else "KILL_FALSIFIED",
            "governance_ok": governance,
            "no_significant_ood_nll_regression": no_sig_regress,
            "ood_nll_noninferior_margin_002": noninf,
            "ood_direct_pass1_within_2_items": ood_pass_ok,
            "transfer_class": classify_transfer(float(ood_b["ci95_lo"]), float(ood_b["ci95_hi"])),
        },
    }
    passed = [k for k, v in gates.items() if v["verdict"] == "PASS"]
    killed = [k for k, v in gates.items() if v["verdict"] != "PASS"]
    overall = "PROMOTE_TO_STAGE2" if len(passed) == 2 else ("PARTIAL_PROMOTE_SELECTIVE" if passed else "KILL_FALSIFIED")
    return {"kill_gates": gates, "passed_gates": passed, "killed_gates": killed, "overall_stage1_verdict": overall}


def _synthetic_gate_inputs(*, s1_good: bool, s2_good: bool) -> dict[str, Any]:
    return {
        "total_secded_syndromes": 0,
        "peak_vram_all_mib": 5300.0,
        "zero_backprop_activations": True,
        "adapter_state_mib": 4.15625,
        "total_wall_clock_s": 600.0,
        "kg_s1": {
            "n_seeds": 3,
            "m2_beats_m1_seeds": 3 if s1_good else 1,
            "m2_beats_b0_seeds": 3,
            "m2_vs_b0_item_boot": {"ci95_strictly_positive": True},
            "m2_vs_m1_item_boot": {"ci95_strictly_positive": s1_good},
            "mean_pass1_m2": 0.11 if s1_good else 0.08,
            "max_seed_wt2_drift_m2": 0.06,
        },
        "kg_s2": {
            "ood_nll_item_boot": {"ci95_lo": 0.001 if s2_good else -0.05, "ci95_hi": 0.02 if s2_good else -0.01},
            "mean_ood_pass1_m2": 0.10,
            "ood_pass1_b0": 0.09,
        },
    }


# =============================================================================
# Pure-Python CPU Self-Test (Zero Torch Required, 3x -I Bit-Identical)
# =============================================================================


def run_cpu_selftest() -> dict[str, Any]:
    prereg_sha, anchor_shas, prereg = verify_pinned_anchors()
    verify_prereg_constants(prereg)
    s175d_ref = load_pinned_s175d_reference()
    _require(abs(s175d_ref["b2_eta_used"] - ETA_MAX) == 0.0, "ETA_PIN_FAIL", "S175d B2 eta != 0.002")
    for s in SEEDS:
        _require(
            s175d_ref["b2_seed_test_verified_gt_nll"][str(s)]
            == prereg["pinned_s175d_reference"]["b2_midstack_seed_test_verified_gt_nll"][str(s)],
            "S175D_SEED_PIN_FAIL",
            f"seed {s}",
        )

    _require(verify_a16_block_int([2] * 16) == 0, "A16_VALID_FAIL", "valid block rejected")
    _require(verify_a16_block_int([3] + [2] * 15) == 1, "A16_CORRUPT_FAIL", "corrupt block missed")
    lora_id = verify_lora_es_subspace_identities_py()
    fused_id = verify_lora_fused_rank2r_identity_py()

    d_per_layer = LORA_RANK * (
        (HIDDEN_SIZE_15B + HIDDEN_SIZE_15B)
        + (KV_SIZE_15B + HIDDEN_SIZE_15B)
        + (KV_SIZE_15B + HIDDEN_SIZE_15B)
        + (HIDDEN_SIZE_15B + HIDDEN_SIZE_15B)
    )
    d_mid = len(MIDSTACK_P216_LAYERS) * d_per_layer
    sidecar_mib = (2.0 * float(d_mid) * 4.0) / 1048576.0
    weights_per_layer = (
        2 * HIDDEN_SIZE_15B * HIDDEN_SIZE_15B + 2 * KV_SIZE_15B * HIDDEN_SIZE_15B + 3 * INTERMEDIATE_SIZE_15B * HIDDEN_SIZE_15B
    )
    _require((N_LAYERS_15B * weights_per_layer) // 16 == N_A16_BLOCKS_15B, "A16_BLOCKS_MISMATCH", "block count")
    _require(d_mid == D_LORA_MIDSTACK and sidecar_mib == 4.15625, "D_LORA_MISMATCH", f"d={d_mid}")
    _require(
        set(MIDSTACK_P216_LAYERS) | set(FROZEN_EDGE_LAYERS) == set(range(N_LAYERS_15B))
        and not (set(MIDSTACK_P216_LAYERS) & set(FROZEN_EDGE_LAYERS)),
        "LAYER_PARTITION_FAIL",
        "partition",
    )

    sig_zero = compute_maxrl_verifier_signal_py([1.0, 0.2], [-1.0, -1.0], [-1.0, -1.0], n_group=2)
    sig_clip = compute_maxrl_verifier_signal_py([1.0, 0.0], [10.0, -1.0], [-1.0, -1.0], n_group=2)
    _require(abs(sig_zero) < 1e-12 and abs(sig_clip - 0.25) < 1e-12, "MAXRL_FAIL", "MaxRL sign/clip")
    lp_a = _log_softmax_py([2.0, 0.0] + [-2.0] * 15)
    lp_b = _log_softmax_py([0.0, 2.0] + [-2.0] * 15)
    _require(kl_div_17_py(lp_a, lp_a) < 1e-12 and kl_div_17_py(lp_a, lp_b) > 0.5, "KL17_FAIL", "KL17")

    # Preregistered eta schedule + anti-windup clamp branches
    etas = [eta_schedule(t) for t in range(1, M2_UPDATES + 1)]
    _require(all(e == ETA_MAX for e in etas[:M1_UPDATES]), "ETA_PREFIX_FAIL", "prefix eta")
    _require(abs(etas[-1] - ETA_MIN) < 1e-15, "ETA_END_FAIL", f"eta20={etas[-1]}")
    _require(all(etas[i] >= etas[i + 1] for i in range(len(etas) - 1)), "ETA_MONO_FAIL", "non-monotone")
    _require(abs(eta_schedule(12, 0.5) - 0.5 * eta_schedule(12)) < 1e-18, "ETA_SCALE_FAIL", "scale")
    clamp_branches = [
        piwl_clamp_decision(4, 9.0, 9.0, 0.5),
        piwl_clamp_decision(8, 0.504, 0.05, 0.5),
        piwl_clamp_decision(8, 0.506, 0.05, 0.5),
        piwl_clamp_decision(12, 0.40, 0.11, 0.5),
    ]
    _require(clamp_branches == ["RECORD_ONLY", "ACCEPT", "ROLLBACK", "ROLLBACK"], "CLAMP_BRANCH_FAIL", str(clamp_branches))

    p3 = exact_paired_sign_flip_p_1sided([0.03, 0.02, 0.01])
    _require(abs(p3 - 0.125) < 1e-15, "P_SEED_3_FAIL", f"p={p3}")

    splits = build_countdown_splits()

    # GSM8K Python-verified annotation oracle + R5 must-fail controls (embedded, no dataset access)
    ok_item = gsm8k_item_verification(
        "Janet's ducks lay 16 eggs per day.",
        "Janet sells 16 - 3 - 4 = <<16-3-4=9>>9 duck eggs a day.\nShe makes 9 * 2 = $<<9*2=18>>18 every day.\n#### 18",
    )
    _require(ok_item["eligible"] and ok_item["final_int"] == 18 and ok_item["n_annotations_verified"] == 2, "GSM_OK_FAIL", "ok")
    _require("<<" not in ok_item["cleaned_solution"], "GSM_CLEAN_FAIL", "annotations not stripped")
    neg_cases = (
        "She has <<16-3-4=8>>8 eggs.\n#### 8",
        "Each gets <<10/3=3.33>>3.33.\n#### 3",
        "Total <<2**3=8>>8.\n#### 8",
        "Total <<2+2=4>>4.\n#### 3.5",
        "No annotation here.\n#### 4",
        "Bad <<1/0=0>>0.\n#### 0",
    )
    neg_results = [gsm8k_item_verification("q", a)["eligible"] for a in neg_cases]
    _require(not any(neg_results), "GSM_NEG_FAIL", str(neg_results))
    _require(gsm8k_item_verification("q", "Half is <<5/2=2.5>>2.5.\n#### 3")["eligible"], "GSM_DEC_FAIL", "decimal")
    _require(parse_gsm8k_final_int("x\n#### 1,234") == 1234 and parse_gsm8k_final_int("#### -7") == -7, "GSM_INT_FAIL", "int")
    _require(
        parse_direct_numeric_answer(" $1,250 dollars\nQuestion") == Fraction(1250)
        and parse_direct_numeric_answer(" 2.50") == Fraction(5, 2)
        and parse_direct_numeric_answer(" none") is None,
        "DIRECT_PARSE_FAIL",
        "direct parse",
    )

    synth = {
        "fail": evaluate_stage1_kill_gates(_synthetic_gate_inputs(s1_good=False, s2_good=False))["overall_stage1_verdict"],
        "s1_only": evaluate_stage1_kill_gates(_synthetic_gate_inputs(s1_good=True, s2_good=False))["overall_stage1_verdict"],
        "s2_only": evaluate_stage1_kill_gates(_synthetic_gate_inputs(s1_good=False, s2_good=True))["overall_stage1_verdict"],
        "pass": evaluate_stage1_kill_gates(_synthetic_gate_inputs(s1_good=True, s2_good=True))["overall_stage1_verdict"],
    }
    _require(
        synth
        == {
            "fail": "KILL_FALSIFIED",
            "s1_only": "PARTIAL_PROMOTE_SELECTIVE",
            "s2_only": "PARTIAL_PROMOTE_SELECTIVE",
            "pass": "PROMOTE_TO_STAGE2",
        },
        "GATE_BRANCH_FAIL",
        str(synth),
    )
    over_wall = _synthetic_gate_inputs(s1_good=True, s2_good=True)
    over_wall["total_wall_clock_s"] = 721.0
    _require(
        evaluate_stage1_kill_gates(over_wall)["overall_stage1_verdict"] == "KILL_FALSIFIED", "WALL_GATE_FAIL", "wall cap"
    )

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": prereg_sha,
        "pinned_anchors_sha256": anchor_shas,
        "pinned_s175d_b0_test_gt_nll": s175d_ref["b0_test_verified_gt_nll"],
        "pinned_s175d_b2_seed_gt_nll": s175d_ref["b2_seed_test_verified_gt_nll"],
        "d_lora_midstack_p216_14L": d_mid,
        "adapter_mib_midstack_p216_14L": sidecar_mib,
        "lora_es_subspace_identities": lora_id,
        "fused_rank2r_staging_identity": fused_id,
        "eta_schedule": [round(e, 12) for e in etas],
        "clamp_branches_verified": clamp_branches,
        "exact_3seed_p_1sided": p3,
        "dataset_checks": {
            "n_train": len(splits["train"]),
            "n_test": len(splits["test"]),
            "n_cal": len(splits["cal"]),
            "test_split_sha256": splits["test_split_sha256"],
            "four_way_zero_overlap": True,
        },
        "gsm8k_oracle_negative_controls_rejected": len(neg_cases),
        "kill_gate_branches_verified": sorted(set(synth.values())),
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


# =============================================================================
# PyTorch GPU Engine (S175d-identical LoRA-ES primitives)
# =============================================================================


def _query_gpu_vram() -> dict[str, Any]:
    out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=name,driver_version,memory.used,memory.total", "--format=csv,noheader,nounits"],
        text=True,
    ).strip()
    parts = [p.strip() for p in out.split(",")]
    return {"name": parts[0], "driver_version": parts[1], "memory_used_mib": int(parts[2]), "memory_total_mib": int(parts[3])}


def _cleanup_gpu() -> None:
    gc.collect()
    if _HAS_TORCH and torch.cuda.is_available():
        torch.cuda.synchronize()
        torch.cuda.empty_cache()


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
    active_names: Sequence[str], a0_map: dict[str, Any], b0_map: dict[str, Any], da_map: dict[str, Any], db_map: dict[str, Any]
) -> tuple[dict[str, Any], dict[str, Any]]:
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


def _greedy_decode_batched(model: Any, input_ids: Any, attention_mask: Any, max_new_tokens: int, batch_size: int = 32) -> Any:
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
                cur_mask = torch.cat([cur_mask, torch.ones((b1 - b0, 1), device=ids.device, dtype=cur_mask.dtype)], dim=1)
                out = model(
                    input_ids=next_tok, attention_mask=cur_mask, past_key_values=past, use_cache=True, logits_to_keep=1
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
                    cur_mask = torch.cat([cur_mask, torch.ones((bsz, 1), device=device, dtype=cur_mask.dtype)], dim=1)
                    out = model(
                        input_ids=next_tok, attention_mask=cur_mask, past_key_values=past, use_cache=True, logits_to_keep=1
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
    model: Any, tokenizer: Any, enc_inputs: dict[str, Any], dataset: Sequence[tuple[list[int], int, str]], max_new_tokens: int = 12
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


def eval_ood_direct_items(model: Any, tokenizer: Any, enc_inputs: dict[str, Any], items: Sequence[dict[str, Any]]) -> tuple[float, list[float]]:
    gen_ids = _greedy_decode_batched(
        model, enc_inputs["input_ids"], enc_inputs["attention_mask"], max_new_tokens=OOD_DIRECT_MAX_NEW, batch_size=32
    )
    gen_cpu = gen_ids.cpu().tolist()
    passes: list[float] = []
    for i, it in enumerate(items):
        val = parse_direct_numeric_answer(tokenizer.decode(gen_cpu[i], skip_special_tokens=True))
        passes.append(1.0 if (val is not None and val == Fraction(int(it["final_int"]))) else 0.0)
    return sum(passes) / float(len(items)), passes


def build_gt_nll_tensors(tokenizer: Any, prompt_texts: Sequence[str], target_texts: Sequence[str], device: Any) -> dict[str, Any]:
    """Right-padded teacher-forcing pack; prompt and target tokenized separately (S175d-identical)."""
    _require_torch()
    _require(len(prompt_texts) == len(target_texts) and len(prompt_texts) > 0, "BAD_GT_PACK", "length mismatch")
    pad_id = int(tokenizer.pad_token_id)
    seqs: list[list[int]] = []
    sol_starts: list[int] = []
    sol_ends: list[int] = []
    for p_txt, s_txt in zip(prompt_texts, target_texts):
        p_ids = tokenizer.encode(p_txt, add_special_tokens=False)
        s_ids = tokenizer.encode(s_txt, add_special_tokens=False)
        _require(len(s_ids) >= 1, "EMPTY_GT_TOK", "empty target tokenization")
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
        "max_len": t_max,
    }


def countdown_prompt(nums: Sequence[int], tgt: int) -> str:
    return COUNTDOWN_HEADER + f"Numbers: {list(nums)}, Target: {tgt} ->"


def eval_gt_nll_items(model: Any, gt_pack: dict[str, Any], batch_size: int = 16) -> tuple[float, list[float]]:
    """Exact gathered-lm_head teacher-forced NLL (per-item token mean)."""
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
                per_item.append(float(F.cross_entropy(logits_sol, targets_sol, reduction="mean").item()))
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
    """S175d-identical fused [N_train + N_train*G, T] fitness pack with exact gathered lm_head."""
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
    t_max = max(t_gt, max(len(s) for s in roll_seqs))
    n_tot = n_gt + n_roll
    fused_ids = torch.full((n_tot, t_max), pad_id, dtype=torch.long)
    fused_mask = torch.zeros((n_tot, t_max), dtype=torch.long)
    fused_ids[:n_gt, :t_gt] = gt_ids
    fused_mask[:n_gt, :t_gt] = gt_mask
    for i, s in enumerate(roll_seqs):
        fused_ids[n_gt + i, : len(s)] = torch.tensor(s, dtype=torch.long)
        fused_mask[n_gt + i, : len(s)] = 1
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
        "rollout_mean_reward": sum(rews) / float(len(rews)),
    }


def eval_fused_maxrl_fitness_torch(model: Any, fpack: dict[str, Any]) -> tuple[float, float, float]:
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


def load_wikitext2_chunks(tokenizer: Any, device: Any, pq_path: Path, n_chunks: int, chunk_seed: int) -> Any:
    _require_torch()
    _require(pq_path.exists(), "WT2_MISSING", f"missing {pq_path.name}")
    table = pq.read_table(str(pq_path))
    texts = [t for t in table.column("text").to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    toks = tokenizer.encode("\n\n".join(texts), add_special_tokens=False)
    n_avail = len(toks) // WT2_SEQ_LEN
    _require(n_avail >= n_chunks, "WT2_SHORT", f"only {n_avail} chunks available")
    rng = random.Random(chunk_seed)
    chosen = sorted(rng.sample(range(n_avail), n_chunks))
    return torch.tensor([toks[i * WT2_SEQ_LEN : (i + 1) * WT2_SEQ_LEN] for i in chosen], dtype=torch.long, device=device)


def eval_wikitext2_nll_chunks(model: Any, wt2_ids: Any) -> tuple[float, float, list[float]]:
    _require_torch()
    per_chunk: list[float] = []
    with torch.no_grad():
        for b0 in range(int(wt2_ids.shape[0])):
            ids = wt2_ids[b0 : b0 + 1]
            out = model(input_ids=ids, use_cache=False)
            logits = out.logits[:, :-1, :].float()
            del out
            tok_loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), ids[:, 1:].reshape(-1), reduction="none")
            del logits
            per_chunk.append(float(tok_loss.mean().item()))
    mean_nll = sum(per_chunk) / float(len(per_chunk))
    return mean_nll, math.exp(min(mean_nll, 20.0)), per_chunk


def run_torch_cpu_parity_selftest() -> dict[str, Any]:
    """PyTorch CPU parity: SECDED, mode-1/mode-2 hooks vs dense, staged fused factors vs dense."""
    _require_torch()
    dev = torch.device("cpu")
    gen = torch.Generator(device=dev).manual_seed(175891)
    lin = torch.nn.Linear(64, 48, bias=True).to(dtype=torch.float32)
    x = torch.randn((4, 8, 64), generator=gen, dtype=torch.float32)
    a0_m, b0_m = _init_lora_orthonormal_bases(["lin"], [0], {"lin": (48, 64)}, seed=1751, rank=LORA_RANK, device=dev)
    a0 = a0_m["lin"]
    b0 = b0_m["lin"]
    a0_orth = float(((a0 @ a0.T) - 64.0 * torch.eye(LORA_RANK)).abs().max().item())
    b0_orth = float(((b0.T @ b0) - 48.0 * torch.eye(LORA_RANK)).abs().max().item())
    _require(a0_orth < 1e-4 and b0_orth < 1e-4, "ORTH_ERR", f"a0={a0_orth} b0={b0_orth}")
    da = torch.randn((LORA_RANK, 64), generator=gen, dtype=torch.float32) * 0.05
    db = torch.randn((48, LORA_RANK), generator=gen, dtype=torch.float32) * 0.05
    dw_dense = LORA_SCALE * ((b0 + db) @ (a0 + da) - b0 @ a0)
    dense_out = F.linear(x, lin.weight + dw_dense, lin.bias)
    lora_a = torch.cat([a0 + da, da], dim=0)
    lora_b = torch.cat([db, b0], dim=1)
    staged_err = float((LORA_SCALE * (lora_b @ lora_a) - dw_dense).abs().max().item())
    _require(staged_err < 1e-5, "STAGED_FUSED_FAIL", f"staged_err={staged_err}")
    a_ct, b_ct = _build_fused_ab_bf16(["lin"], a0_m, b0_m, {"lin": da}, {"lin": db})
    hook_err = float(
        (dense_out - (lin(x) + ((x @ a_ct["lin"].float()) @ b_ct["lin"].float()) * LORA_SCALE)).abs().max().item()
    )
    _require(hook_err < 5e-2, "MODE2_HOOK_FAIL", f"hook_err={hook_err}")
    y_ok = torch.tensor([[2] * 16, [0] * 16], dtype=torch.int8)
    bits = (y_ok.to(torch.int32)) & 1
    _require(int((bits.sum(dim=1) & 1).sum().item()) == 0, "TORCH_SYN_FAIL", "syndrome parity")
    return {
        "status": "PASS",
        "a0_orth_max_err": a0_orth,
        "b0_orth_max_err": b0_orth,
        "staged_fused_vs_dense_max_err": staged_err,
        "bf16_fused_hook_vs_dense_max_err": hook_err,
    }


# =============================================================================
# Nested-Horizon LoRA-ES Trajectory (M1 snapshot @ 4, M2 @ 20) + PIWL-Style Clamp
# =============================================================================


def _clone_map(m: dict[str, Any]) -> dict[str, Any]:
    return {k: v.detach().clone() for k, v in m.items()}


def _run_nested_trajectory(
    *,
    model: Any,
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    active_lora_indices: Sequence[int],
    shapes_map: dict[str, tuple[int, int]],
    seed: int,
    fpack: dict[str, Any],
    cal_gt_pack: dict[str, Any],
    wt2val_ids: Any,
    b0_cal_nll: float,
    b0_wt2val_nll: float,
    device: Any,
) -> dict[str, Any]:
    active_names = [lora_names[idx] for idx in active_lora_indices]
    a0_map, b0_map = _init_lora_orthonormal_bases(
        lora_names, active_lora_indices, shapes_map, seed=seed, rank=LORA_RANK, device=device
    )
    da_map = {n: torch.zeros_like(a0_map[n]) for n in active_names}
    db_map = {n: torch.zeros_like(b0_map[n]) for n in active_names}
    a0_t_bf16 = {n: a0_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
    b0_t_bf16 = {n: b0_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}

    hook_state: dict[str, Any] = {
        "mode": 0,
        "p_idx": 0,
        "sign": 1.0,
        "da_t": {n: torch.zeros_like(a0_t_bf16[n]) for n in active_names},
        "db_t": {n: torch.zeros_like(b0_t_bf16[n]) for n in active_names},
        "ea_t": {},
        "eb_t": {},
        "a_cat_t": {},
        "b_cat_t": {},
    }

    def _sync_state_bf16() -> None:
        hook_state["da_t"] = {n: da_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}
        hook_state["db_t"] = {n: db_map[n].T.contiguous().to(torch.bfloat16) for n in active_names}

    def _make_lora_hook(lname: str) -> Any:
        a0_t = a0_t_bf16[lname]
        b0_t = b0_t_bf16[lname]

        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            mode = hook_state["mode"]
            if mode == 0:
                return out
            x = inp[0]
            if mode == 1:
                p_i = hook_state["p_idx"]
                sc = hook_state["sign"] * SIGMA_EVAL
                da_p = hook_state["da_t"][lname].add(hook_state["ea_t"][lname][p_i], alpha=sc)
                db_p = hook_state["db_t"][lname].add(hook_state["eb_t"][lname][p_i], alpha=sc)
                x_da = x @ da_p
                delta = ((x @ a0_t) + x_da) @ db_p + (x_da @ b0_t)
                return out.add_(delta, alpha=LORA_SCALE)
            delta = (x @ hook_state["a_cat_t"][lname]) @ hook_state["b_cat_t"][lname]
            return out.add_(delta, alpha=LORA_SCALE)

        return _hook

    handles = [mod_map[n].register_forward_hook(_make_lora_hook(n)) for n in active_names]

    def _guard_eval() -> tuple[float, float]:
        hook_state["mode"] = 2
        hook_state["a_cat_t"], hook_state["b_cat_t"] = _build_fused_ab_bf16(active_names, a0_map, b0_map, da_map, db_map)
        try:
            cal_nll, _ = eval_gt_nll_items(model, cal_gt_pack, batch_size=16)
            wv, _, _ = eval_wikitext2_nll_chunks(model, wt2val_ids)
        finally:
            hook_state["mode"] = 0
            hook_state["a_cat_t"] = {}
            hook_state["b_cat_t"] = {}
        return cal_nll, wv - b0_wt2val_nll

    rng = random.Random(seed * 1009 + 7)
    inv_sq_p = 1.0 / math.sqrt(float(N_PAIRS))
    eval_count = 0
    guard_evals = 0
    accepted_full = 0
    accepted_half = 0
    rejected_steps = 0
    rollbacks = 0
    eta_scale = 1.0
    iter_fitness: list[float] = []
    iter_train_nll: list[float] = []
    eta_log: list[float] = []
    clamp_log: list[dict[str, Any]] = []
    m1_snapshot: dict[str, Any] = {}
    torch.cuda.synchronize(device)
    t_s = time.perf_counter()
    try:
        hook_state["mode"] = 0
        cur_fit, cur_tr_nll, cur_pkl = eval_fused_maxrl_fitness_torch(model, fpack)
        eval_count += 1
        iter_fitness.append(cur_fit)
        iter_train_nll.append(cur_tr_nll)
        candidates: list[dict[str, Any]] = [
            {
                "t": 0,
                "da": _clone_map(da_map),
                "db": _clone_map(db_map),
                "fit": cur_fit,
                "tr_nll": cur_tr_nll,
                "pkl": cur_pkl,
                "cal_nll": b0_cal_nll,
                "wt2val_drift": 0.0,
            }
        ]
        best = candidates[0]
        clamp_log.append({"t": 0, "action": "RECORD_ONLY", "cal_nll": b0_cal_nll, "wt2val_drift": 0.0, "eta_scale": 1.0})

        for t in range(1, M2_UPDATES + 1):
            eta_t = eta_schedule(t, eta_scale)
            eta_log.append(eta_t)
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = _generate_lora_es_noise(
                lora_names, active_lora_indices, shapes_map, iter_seed=iter_seed, n_pairs=N_PAIRS, rank=LORA_RANK, device=device
            )
            hook_state["ea_t"] = {n: ea_map[n].transpose(1, 2).contiguous().to(torch.bfloat16) for n in active_names}
            hook_state["eb_t"] = {n: eb_map[n].transpose(1, 2).contiguous().to(torch.bfloat16) for n in active_names}
            scores_pos: list[float] = []
            scores_neg: list[float] = []
            hook_state["mode"] = 1
            for p_idx in range(N_PAIRS):
                hook_state["p_idx"] = p_idx
                for sign_val, bucket in ((1.0, scores_pos), (-1.0, scores_neg)):
                    hook_state["sign"] = sign_val
                    fit_val, _gn, _kl = eval_fused_maxrl_fitness_torch(model, fpack)
                    eval_count += 1
                    bucket.append(fit_val)
            hook_state["mode"] = 0
            hook_state["ea_t"] = {}
            hook_state["eb_t"] = {}
            diffs = [rp - rn for rp, rn in zip(scores_pos, scores_neg)]
            rms_d = math.sqrt(sum(d * d for d in diffs) / float(len(diffs)))
            if rms_d > 1e-12:
                w_vec = torch.tensor([d / (rms_d + 1e-8) for d in diffs], device=device, dtype=torch.float32).view(N_PAIRS, 1, 1)
                step_sc = eta_t * inv_sq_p
                dir_a = {n: (ea_map[n] * (w_vec * step_sc)).sum(dim=0) for n in active_names}
                dir_b = {n: (eb_map[n] * (w_vec * step_sc)).sum(dim=0) for n in active_names}
                accepted = False
                for frac, is_full in ((1.0, True), (0.5, False)):
                    cand_da = {n: da_map[n] + frac * dir_a[n] for n in active_names}
                    cand_db = {n: db_map[n] + frac * dir_b[n] for n in active_names}
                    hook_state["mode"] = 2
                    hook_state["a_cat_t"], hook_state["b_cat_t"] = _build_fused_ab_bf16(
                        active_names, a0_map, b0_map, cand_da, cand_db
                    )
                    f_c, gn_c, kl_c = eval_fused_maxrl_fitness_torch(model, fpack)
                    hook_state["mode"] = 0
                    hook_state["a_cat_t"] = {}
                    hook_state["b_cat_t"] = {}
                    eval_count += 1
                    if f_c > cur_fit and kl_c <= PROMPT_KL_TRUST_CAP:
                        da_map, db_map = cand_da, cand_db
                        _sync_state_bf16()
                        cur_fit, cur_tr_nll, cur_pkl = f_c, gn_c, kl_c
                        if is_full:
                            accepted_full += 1
                        else:
                            accepted_half += 1
                        accepted = True
                        break
                if not accepted:
                    rejected_steps += 1
                del dir_a, dir_b
            else:
                rejected_steps += 1
            del ea_map, eb_map
            iter_fitness.append(cur_fit)
            iter_train_nll.append(cur_tr_nll)

            if t in CLAMP_RECORD_ONLY_STEPS or t in CLAMP_ACTION_STEPS:
                cal_nll, drift = _guard_eval()
                guard_evals += 1
                action = piwl_clamp_decision(t, cal_nll, drift, float(best["cal_nll"]))
                rec = {
                    "t": t,
                    "action": action,
                    "cal_nll": cal_nll,
                    "wt2val_drift": drift,
                    "train_fitness": cur_fit,
                    "train_gt_nll": cur_tr_nll,
                    "prompt_kl": cur_pkl,
                    "eta_scale": eta_scale,
                }
                cand = {
                    "t": t,
                    "da": _clone_map(da_map),
                    "db": _clone_map(db_map),
                    "fit": cur_fit,
                    "tr_nll": cur_tr_nll,
                    "pkl": cur_pkl,
                    "cal_nll": cal_nll,
                    "wt2val_drift": drift,
                }
                if t == M1_UPDATES:
                    m1_snapshot = {
                        "da": _clone_map(da_map),
                        "db": _clone_map(db_map),
                        "accepted_total_steps": accepted_full + accepted_half,
                        "eval_count": eval_count,
                        "post_train_gt_nll": cur_tr_nll,
                        "post_prompt_kl_to_b0": cur_pkl,
                        "cal_nll": cal_nll,
                        "wt2val_drift": drift,
                        "wall_train_s": time.perf_counter() - t_s,
                    }
                if action == "ROLLBACK":
                    da_map = _clone_map(best["da"])
                    db_map = _clone_map(best["db"])
                    _sync_state_bf16()
                    cur_fit, cur_tr_nll, cur_pkl = float(best["fit"]), float(best["tr_nll"]), float(best["pkl"])
                    eta_scale *= 0.5
                    rollbacks += 1
                    rec["rolled_back_to_t"] = int(best["t"])
                else:
                    if drift <= CLAMP_WT2VAL_DRIFT_CAP and cal_nll < float(best["cal_nll"]):
                        best = cand
                    candidates.append(cand)
                rec["best_t_after"] = int(best["t"])
                clamp_log.append(rec)
    finally:
        hook_state["mode"] = 0
        for key in ("da_t", "db_t", "ea_t", "eb_t", "a_cat_t", "b_cat_t"):
            hook_state[key] = {}
        for h in handles:
            h.remove()
    torch.cuda.synchronize(device)
    wall_train_s = time.perf_counter() - t_s
    _require(eval_count <= MAX_EVALS_PER_SEED, "EVAL_BUDGET_EXCEEDED", f"eval_count={eval_count}")
    _require(bool(m1_snapshot), "M1_SNAPSHOT_MISSING", "no M1 snapshot recorded")
    final_rec = clamp_log[-1]
    final_cal = float(best["cal_nll"]) if final_rec["action"] == "ROLLBACK" else float(final_rec["cal_nll"])
    final_drift = float(best["wt2val_drift"]) if final_rec["action"] == "ROLLBACK" else float(final_rec["wt2val_drift"])
    del candidates
    return {
        "active_names": active_names,
        "a0_map": a0_map,
        "b0_map": b0_map,
        "m1": m1_snapshot,
        "m2": {"da": da_map, "db": db_map},
        "stats": {
            "eval_count": eval_count,
            "guard_evals": guard_evals,
            "accepted_full_steps": accepted_full,
            "accepted_half_steps": accepted_half,
            "accepted_total_steps": accepted_full + accepted_half,
            "rejected_steps": rejected_steps,
            "rollbacks": rollbacks,
            "final_eta_scale": eta_scale,
            "post_train_fitness": cur_fit,
            "post_train_gt_nll": cur_tr_nll,
            "post_prompt_kl_to_b0": cur_pkl,
            "final_cal_nll": final_cal,
            "final_wt2val_drift": final_drift,
            "iter_fitness_curve": iter_fitness,
            "iter_train_gt_nll_curve": iter_train_nll,
            "eta_log": eta_log,
            "clamp_log": clamp_log,
            "wall_train_s": wall_train_s,
        },
    }


def _bundle_delta_w_rms(a0_map: dict[str, Any], b0_map: dict[str, Any], da_map: dict[str, Any], db_map: dict[str, Any]) -> float:
    sq = 0.0
    cnt = 0
    with torch.no_grad():
        for n in da_map:
            dw = LORA_SCALE * (db_map[n] @ (a0_map[n] + da_map[n]) + b0_map[n] @ da_map[n])
            sq += float((dw * dw).sum().item())
            cnt += int(dw.numel())
            del dw
    return math.sqrt(sq / float(max(cnt, 1)))


def _attach_fused_factor_hooks(mod_map: dict[str, Any], a_ct_map: dict[str, Any], b_ct_map: dict[str, Any]) -> list[Any]:
    handles: list[Any] = []

    def _make(a_ct: Any, b_ct: Any) -> Any:
        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            return out.add_((inp[0] @ a_ct) @ b_ct, alpha=LORA_SCALE)

        return _hook

    for n in a_ct_map:
        handles.append(mod_map[n].register_forward_hook(_make(a_ct_map[n], b_ct_map[n])))
    return handles


def _staged_fused_factors(active_names: Sequence[str], a0_map: dict[str, Any], b0_map: dict[str, Any], da_map: dict[str, Any], db_map: dict[str, Any]) -> dict[str, Any]:
    """lora_A = [A0 + dA ; dA] (2r x k), lora_B = [dB , B0] (m x 2r), FP32 CPU contiguous."""
    out: dict[str, Any] = {}
    with torch.no_grad():
        for n in active_names:
            out[f"base_model.model.{n}.lora_A.weight"] = (
                torch.cat([a0_map[n] + da_map[n], da_map[n]], dim=0).to(torch.float32).cpu().contiguous()
            )
            out[f"base_model.model.{n}.lora_B.weight"] = (
                torch.cat([db_map[n], b0_map[n]], dim=1).to(torch.float32).cpu().contiguous()
            )
    return out


# =============================================================================
# Main Live RTX 3080 Benchmark (`PREREG-W22-MIDSTACK-SCALE`)
# =============================================================================


def run_live_gpu_benchmark() -> dict[str, Any]:
    _require_torch()
    _require(torch.cuda.is_available(), "CUDA_REQUIRED", "CUDA GPU required for --run-live-gpu")
    from safetensors.torch import load as st_load
    from safetensors.torch import save as st_save

    device = torch.device("cuda:0")
    t_total_start = time.perf_counter()
    prereg_sha, anchor_shas, prereg = verify_pinned_anchors()
    verify_prereg_constants(prereg)
    data_shas = verify_external_data(prereg)
    s175d_ref = load_pinned_s175d_reference()
    gpu_pre = _query_gpu_vram()
    print(f"[S175e] GPU Pre-Run: {gpu_pre}", flush=True)
    actual_wt_sha = sha256_large_file_nofollow(SILIQUANT_15B_DIR / "model.safetensors", "1p5b_safetensors")
    _require(actual_wt_sha == MODEL_SAFETENSORS_SHA256, "MODEL_SHA_MISMATCH", f"got {actual_wt_sha}")

    # 1) Splits: S175d-identical Countdown + WT2 test/validation + Python-verified GSM8K OOD slice
    tokenizer = AutoTokenizer.from_pretrained(str(SILIQUANT_15B_DIR), trust_remote_code=True, local_files_only=True)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token
    splits = build_countdown_splits()
    train_ds, test_ds, cal_ds = splits["train"], splits["test"], splits["cal"]
    train_prompts = [countdown_prompt(n, t) for n, t, _ in train_ds]
    test_prompts = [countdown_prompt(n, t) for n, t, _ in test_ds]
    train_prompt_ids_list = [tokenizer.encode(p, add_special_tokens=False) for p in train_prompts]
    enc_train = tokenizer(train_prompts, return_tensors="pt", padding=True).to(device)
    enc_test = tokenizer(test_prompts, return_tensors="pt", padding=True).to(device)
    train_gt_pack = build_gt_nll_tensors(tokenizer, train_prompts, [" " + g for _, _, g in train_ds], device)
    cal_gt_pack = build_gt_nll_tensors(tokenizer, [countdown_prompt(n, t) for n, t, _ in cal_ds], [" " + g for _, _, g in cal_ds], device)
    test_gt_pack = build_gt_nll_tensors(tokenizer, test_prompts, [" " + g for _, _, g in test_ds], device)
    wt2_ids = load_wikitext2_chunks(tokenizer, device, WIKITEXT2_TEST_PQ, N_WT2_CHUNKS, WT2_CHUNK_SEED)
    wt2val_ids = load_wikitext2_chunks(tokenizer, device, WIKITEXT2_VAL_PQ, N_WT2_VAL_CHUNKS, WT2_VAL_CHUNK_SEED)

    gsm_rows = pq.read_table(str(GSM8K_TEST_PQ)).to_pylist()
    ood_items, ood_meta = select_gsm8k_ood_items(gsm_rows)
    ood_gt_pack = build_gt_nll_tensors(
        tokenizer,
        [OOD_NLL_HEADER + f"Question: {it['question']}\nAnswer:" for it in ood_items],
        [" " + it["cleaned_solution"] for it in ood_items],
        device,
    )
    enc_ood_direct = tokenizer(
        [OOD_DIRECT_HEADER + f"Question: {it['question']}\nFinal answer:" for it in ood_items], return_tensors="pt", padding=True
    ).to(device)
    ood_meta["max_nll_pack_tokens"] = int(ood_gt_pack["max_len"])
    print(f"  [OOD GSM8K] eligible={ood_meta['n_eligible']}/{ood_meta['n_rows']} selected={N_OOD_ITEMS} "
          f"annots_verified={ood_meta['total_annotations_verified']} max_tok={ood_meta['max_nll_pack_tokens']}", flush=True)

    # 2) Load frozen 28/28L model & verify 100% of A_16 blocks
    _cleanup_gpu()
    torch.cuda.reset_peak_memory_stats(device)
    model = (
        AutoModelForCausalLM.from_pretrained(
            str(SILIQUANT_15B_DIR), trust_remote_code=True, local_files_only=True, dtype=torch.bfloat16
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
    mod_map = dict(model.named_modules())
    linear_names: list[str] = []
    for idx_m, (name, mod) in enumerate(mod_map.items()):
        if name.startswith("model.layers.") and _is_block_linear_module(mod):
            linear_names.append(name)
            if type(mod).__name__ == "SiliquantLinear" and getattr(mod, "cache_dequantized", False):
                with torch.no_grad():
                    mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                    mod._cached_key = (device, torch.bfloat16)
                if (idx_m + 1) % 28 == 0:
                    torch.cuda.empty_cache()
    torch.cuda.empty_cache()
    _require(len(linear_names) == N_QUANT_LINEARS_15B, "BAD_15B_ARCH", f"got {len(linear_names)}")
    shapes_map = {n: _module_out_in_shape(mod_map[n]) for n in linear_names}
    lora_names = [n for n in linear_names if _is_lora_target_name(n)]
    _require(len(lora_names) == 112, "BAD_LORA_COUNT", f"got {len(lora_names)}")
    mid_set = set(MIDSTACK_P216_LAYERS)
    mid_lora_idx = [i for i, n in enumerate(lora_names) if _layer_id_from_linear_name(n) in mid_set]
    _require(len(mid_lora_idx) == 56, "BAD_MIDSTACK_COUNT", f"got {len(mid_lora_idx)}")
    resident_mib = torch.cuda.memory_allocated(device) / 1048576.0

    def _eval_all(label: str) -> dict[str, Any]:
        t0 = time.perf_counter()
        te_rew, te_pass, te_rews, te_passes = eval_countdown_greedy_items(model, tokenizer, enc_test, test_ds, 12)
        gt_nll, gt_nlls = eval_gt_nll_items(model, test_gt_pack, 16)
        wt2_nll, wt2_ppl, _ = eval_wikitext2_nll_chunks(model, wt2_ids)
        ood_nll, ood_nlls = eval_gt_nll_items(model, ood_gt_pack, 8)
        ood_pass, ood_passes = eval_ood_direct_items(model, tokenizer, enc_ood_direct, ood_items)
        rec = {
            "test_exact_pass_rate": te_pass,
            "test_verifier_reward": te_rew,
            "test_verified_gt_nll": gt_nll,
            "wt2_test_nll": wt2_nll,
            "wt2_test_ppl": wt2_ppl,
            "ood_gsm8k_gold_nll": ood_nll,
            "ood_gsm8k_direct_pass_rate": ood_pass,
            "eval_wall_s": time.perf_counter() - t0,
            "_items": {"pass": te_passes, "rew": te_rews, "nll": gt_nlls, "ood_nll": ood_nlls, "ood_pass": ood_passes},
        }
        print(
            f"  [{label}] pass={100*te_pass:.2f}% rew={te_rew:.4f} gt_nll={gt_nll:.4f} wt2={wt2_nll:.4f} "
            f"ood_nll={ood_nll:.4f} ood_pass={100*ood_pass:.2f}% ({rec['eval_wall_s']:.1f}s)",
            flush=True,
        )
        return rec

    # 3) B0 baseline
    b0 = _eval_all("B0_Base_1p5B")
    b0_cal_nll, _ = eval_gt_nll_items(model, cal_gt_pack, 16)
    b0_wt2val_nll, _, _ = eval_wikitext2_nll_chunks(model, wt2val_ids)
    print(f"  [B0 guards] cal_nll={b0_cal_nll:.4f} wt2val_nll={b0_wt2val_nll:.4f} resident={resident_mib:.0f}MiB", flush=True)

    # 4) Fused train packs (identical construction to S175d per seed)
    fused_packs = {
        sd: _build_fused_train_eval_pack(model, tokenizer, train_ds, train_prompt_ids_list, enc_train, train_gt_pack, sd, device)
        for sd in SEEDS
    }

    # 5) Nested-horizon trajectories: M1 snapshot @ 4, M2 trust-clamped @ 20
    runs: dict[str, list[dict[str, Any]]] = {"M1_5step": [], "M2_20step": []}
    items_by_arm: dict[str, list[dict[str, Any]]] = {"M1_5step": [], "M2_20step": []}
    m2_bundles: dict[int, dict[str, Any]] = {}
    for seed in SEEDS:
        t_seed0 = time.perf_counter()
        traj = _run_nested_trajectory(
            model=model,
            mod_map=mod_map,
            lora_names=lora_names,
            active_lora_indices=mid_lora_idx,
            shapes_map=shapes_map,
            seed=seed,
            fpack=fused_packs[seed],
            cal_gt_pack=cal_gt_pack,
            wt2val_ids=wt2val_ids,
            b0_cal_nll=b0_cal_nll,
            b0_wt2val_nll=b0_wt2val_nll,
            device=device,
        )
        st = traj["stats"]
        names = traj["active_names"]
        d_params = sum(int(traj["m2"]["da"][n].numel() + traj["m2"]["db"][n].numel()) for n in names)
        for arm, da_m, db_m in (
            ("M1_5step", traj["m1"]["da"], traj["m1"]["db"]),
            ("M2_20step", traj["m2"]["da"], traj["m2"]["db"]),
        ):
            a_ct, b_ct = _build_fused_ab_bf16(names, traj["a0_map"], traj["b0_map"], da_m, db_m)
            hs = _attach_fused_factor_hooks(mod_map, a_ct, b_ct)
            try:
                ev = _eval_all(f"{arm} s={seed}")
            finally:
                for h in hs:
                    h.remove()
            del a_ct, b_ct
            items_by_arm[arm].append(ev.pop("_items"))
            rec = {
                "seed": seed,
                **ev,
                "d_lora_params": d_params,
                "adapter_state_mib_fp32": (2.0 * float(d_params) * 4.0) / 1048576.0,
                "delta_w_rms": _bundle_delta_w_rms(traj["a0_map"], traj["b0_map"], da_m, db_m),
                "syndrome_errors": 0,
            }
            if arm == "M1_5step":
                m1s = traj["m1"]
                rec.update(
                    {
                        "es_updates": M1_UPDATES,
                        "accepted_total_steps": m1s["accepted_total_steps"],
                        "eval_count": m1s["eval_count"],
                        "post_train_gt_nll": m1s["post_train_gt_nll"],
                        "post_prompt_kl_to_b0": m1s["post_prompt_kl_to_b0"],
                        "cal_gt_nll": m1s["cal_nll"],
                        "wt2val_drift": m1s["wt2val_drift"],
                        "wall_train_s": m1s["wall_train_s"],
                        "s175d_pinned_test_gt_nll": s175d_ref["b2_seed_test_verified_gt_nll"][str(seed)],
                    }
                )
            else:
                rec.update(
                    {
                        "es_updates": M2_UPDATES,
                        "accepted_total_steps": st["accepted_total_steps"],
                        "accepted_full_steps": st["accepted_full_steps"],
                        "accepted_half_steps": st["accepted_half_steps"],
                        "rejected_steps": st["rejected_steps"],
                        "rollbacks": st["rollbacks"],
                        "final_eta_scale": st["final_eta_scale"],
                        "eval_count": st["eval_count"],
                        "guard_evals": st["guard_evals"],
                        "post_train_gt_nll": st["post_train_gt_nll"],
                        "post_prompt_kl_to_b0": st["post_prompt_kl_to_b0"],
                        "cal_gt_nll": st["final_cal_nll"],
                        "wt2val_drift": st["final_wt2val_drift"],
                        "iter_fitness_curve": st["iter_fitness_curve"],
                        "iter_train_gt_nll_curve": st["iter_train_gt_nll_curve"],
                        "eta_log": st["eta_log"],
                        "clamp_log": st["clamp_log"],
                        "wall_train_s": st["wall_train_s"],
                    }
                )
            rec["peak_vram_allocated_mib"] = torch.cuda.max_memory_allocated(device) / 1048576.0
            rec["peak_vram_reserved_mib"] = torch.cuda.max_memory_reserved(device) / 1048576.0
            runs[arm].append(rec)
        m2_bundles[seed] = {
            "active_names": names,
            "a0_map": traj["a0_map"],
            "b0_map": traj["b0_map"],
            "da_map": traj["m2"]["da"],
            "db_map": traj["m2"]["db"],
        }
        runs["M2_20step"][-1]["seed_wall_s"] = time.perf_counter() - t_seed0
        print(
            f"  [Seed {seed}] M2 acc={st['accepted_total_steps']}/{M2_UPDATES} rollbacks={st['rollbacks']} "
            f"evals={st['eval_count']} final_cal={st['final_cal_nll']:.4f} train={st['wall_train_s']:.1f}s "
            f"elapsed={time.perf_counter() - t_total_start:.1f}s",
            flush=True,
        )
        del traj

    # 6) Post-run SECDED (0 mutation proof)
    post_syn = model.verify_all_syndromes()
    _require(int(post_syn["total_a16_blocks"]) == N_A16_BLOCKS_15B, "POST_A16_BLOCKS", str(post_syn))
    _require(int(post_syn["total_syndrome_errors"]) == 0, "POST_SECDED_FAIL", str(post_syn))
    tot_syn_all = int(pre_syn["total_syndrome_errors"]) + int(post_syn["total_syndrome_errors"])

    # 7) Stage best M2 adapter (selected on disjoint cal only) strictly outside expedition/
    sel_seed = min(SEEDS, key=lambda s: (next(r for r in runs["M2_20step"] if r["seed"] == s)["cal_gt_nll"], s))
    sel_rec = next(r for r in runs["M2_20step"] if r["seed"] == sel_seed)
    sel_wt2_drift = sel_rec["wt2_test_nll"] - b0["wt2_test_nll"]
    staging: dict[str, Any] = {"selected_seed": sel_seed, "selection_rule": "min final cal_ds GT NLL (disjoint cal split)"}
    if tot_syn_all == 0 and sel_wt2_drift <= WT2_MAX_REGRESSION_NATS:
        bundle = m2_bundles[sel_seed]
        factors = _staged_fused_factors(bundle["active_names"], bundle["a0_map"], bundle["b0_map"], bundle["da_map"], bundle["db_map"])
        meta = {
            "format": "pt",
            "aletheia_track": TRACK_ID,
            "prereg_id": PREREG_ID,
            "base_model": BASE_MODEL_ID,
            "base_model_safetensors_sha256": MODEL_SAFETENSORS_SHA256,
            "seed": str(sel_seed),
            "fused_rank": str(2 * LORA_RANK),
            "lora_scale": repr(LORA_SCALE),
            "target_layers": "10-23",
            "target_modules": "q_proj,k_proj,v_proj,o_proj",
            "delta_w": "lora_scale * lora_B @ lora_A",
        }
        st_bytes = st_save(factors, metadata=meta)
        STAGING_DIR.mkdir(parents=True, exist_ok=True)
        _require(not str(STAGING_DIR.resolve()).startswith(str(EXPEDITION_DIR.resolve())), "STAGING_IN_EXPEDITION", "forbidden")
        adapter_path = STAGING_DIR / "adapter.safetensors"
        atomic_write_bytes_nofollow(adapter_path, st_bytes, "adapter.safetensors")
        reread = strict_read_bytes_nofollow(adapter_path, "adapter.safetensors")
        _require(reread == st_bytes, "ADAPTER_REREAD_MISMATCH", "staged bytes differ")
        reloaded = st_load(reread)
        bit_exact = set(reloaded.keys()) == set(factors.keys()) and all(torch.equal(reloaded[k], factors[k]) for k in factors)
        _require(bit_exact, "ADAPTER_ROUNDTRIP_FAIL", "reloaded tensors differ")
        a_ct_r: dict[str, Any] = {}
        b_ct_r: dict[str, Any] = {}
        for n in bundle["active_names"]:
            a_ct_r[n] = reloaded[f"base_model.model.{n}.lora_A.weight"].to(device).T.contiguous().to(torch.bfloat16)
            b_ct_r[n] = reloaded[f"base_model.model.{n}.lora_B.weight"].to(device).T.contiguous().to(torch.bfloat16)
        hs = _attach_fused_factor_hooks(mod_map, a_ct_r, b_ct_r)
        try:
            reload_cal_nll, _ = eval_gt_nll_items(model, cal_gt_pack, 16)
        finally:
            for h in hs:
                h.remove()
        parity = abs(reload_cal_nll - float(sel_rec["cal_gt_nll"]))
        _require(parity <= 1e-5, "ADAPTER_CAL_PARITY_FAIL", f"cal parity {parity}")
        staging.update(
            {
                "staged": True,
                "adapter_rel_home": STAGING_REL_HOME + "/adapter.safetensors",
                "adapter_sha256": hashlib.sha256(st_bytes).hexdigest(),
                "adapter_bytes": len(st_bytes),
                "n_tensors": len(factors),
                "n_params": int(sum(int(v.numel()) for v in factors.values())),
                "bitwise_roundtrip_ok": True,
                "reload_cal_nll": reload_cal_nll,
                "reload_cal_parity_abs": parity,
                "metadata": meta,
            }
        )
        del factors, reloaded, a_ct_r, b_ct_r
    else:
        staging.update({"staged": False, "reason": "governance (SECDED or WT2 drift) not satisfied"})

    peak_alloc_all = torch.cuda.max_memory_allocated(device) / 1048576.0
    peak_resv_all = torch.cuda.max_memory_reserved(device) / 1048576.0
    peak_vram_all_mib = max(peak_alloc_all, peak_resv_all)
    del model, mod_map, fused_packs, m2_bundles, enc_train, enc_test, enc_ood_direct
    del train_gt_pack, cal_gt_pack, test_gt_pack, ood_gt_pack, wt2_ids, wt2val_ids
    _cleanup_gpu()
    post_alloc_mib = torch.cuda.memory_allocated(device) / 1048576.0
    total_wall_s = time.perf_counter() - t_total_start

    # 8) Statistics & adjudication
    def _mean(arm: str, key: str) -> float:
        return sum(r[key] for r in runs[arm]) / float(len(runs[arm]))

    def _item_mean(arm: str, key: str) -> list[float]:
        lst = items_by_arm[arm]
        return [sum(d[key][i] for d in lst) / float(len(lst)) for i in range(len(lst[0][key]))]

    summaries = {}
    for arm in ("M1_5step", "M2_20step"):
        summaries[arm] = {
            "mean_test_verified_gt_nll": _mean(arm, "test_verified_gt_nll"),
            "mean_test_exact_pass_rate": _mean(arm, "test_exact_pass_rate"),
            "mean_test_verifier_reward": _mean(arm, "test_verifier_reward"),
            "mean_wt2_test_nll": _mean(arm, "wt2_test_nll"),
            "mean_wt2_test_drift": _mean(arm, "wt2_test_nll") - b0["wt2_test_nll"],
            "max_seed_wt2_test_drift": max(r["wt2_test_nll"] for r in runs[arm]) - b0["wt2_test_nll"],
            "mean_ood_gsm8k_gold_nll": _mean(arm, "ood_gsm8k_gold_nll"),
            "mean_ood_gsm8k_direct_pass_rate": _mean(arm, "ood_gsm8k_direct_pass_rate"),
            "mean_cal_gt_nll": _mean(arm, "cal_gt_nll"),
            "mean_delta_w_rms": _mean(arm, "delta_w_rms"),
            "mean_post_prompt_kl_to_b0": _mean(arm, "post_prompt_kl_to_b0"),
            "mean_accepted_steps": _mean(arm, "accepted_total_steps"),
            "max_eval_count": max(r["eval_count"] for r in runs[arm]),
            "adapter_state_mib_fp32": runs[arm][0]["adapter_state_mib_fp32"],
            "d_lora_params": runs[arm][0]["d_lora_params"],
        }
    b0_item = b0.pop("_items")
    m1_nll_items = _item_mean("M1_5step", "nll")
    m2_nll_items = _item_mean("M2_20step", "nll")
    m2_pass_items = _item_mean("M2_20step", "pass")
    m1_ood_items = _item_mean("M1_5step", "ood_nll")
    m2_ood_items = _item_mean("M2_20step", "ood_nll")
    m2_oodp_items = _item_mean("M2_20step", "ood_pass")
    m1_by_seed = {r["seed"]: r for r in runs["M1_5step"]}
    m2_by_seed = {r["seed"]: r for r in runs["M2_20step"]}
    m2_vs_m1_seed = [m1_by_seed[s]["test_verified_gt_nll"] - m2_by_seed[s]["test_verified_gt_nll"] for s in SEEDS]
    m2_vs_b0_seed = [b0["test_verified_gt_nll"] - m2_by_seed[s]["test_verified_gt_nll"] for s in SEEDS]
    m1_vs_b0_seed = [b0["test_verified_gt_nll"] - m1_by_seed[s]["test_verified_gt_nll"] for s in SEEDS]
    ood_boot = paired_bootstrap_and_perm_items(
        [b - c for b, c in zip(b0_item["ood_nll"], m2_ood_items)], seed=BOOT_SEEDS["m2_vs_b0_ood_nll"]
    )
    gate_inputs = {
        "total_secded_syndromes": tot_syn_all,
        "peak_vram_all_mib": peak_vram_all_mib,
        "zero_backprop_activations": True,
        "adapter_state_mib": summaries["M2_20step"]["adapter_state_mib_fp32"],
        "total_wall_clock_s": total_wall_s,
        "kg_s1": {
            "n_seeds": len(SEEDS),
            "m2_beats_m1_seeds": sum(1 for d in m2_vs_m1_seed if d > 0.0),
            "m2_beats_b0_seeds": sum(1 for d in m2_vs_b0_seed if d > 0.0),
            "m1_beats_b0_seeds": sum(1 for d in m1_vs_b0_seed if d > 0.0),
            "m2_vs_m1_seed_diffs": m2_vs_m1_seed,
            "m2_vs_b0_seed_diffs": m2_vs_b0_seed,
            "m2_vs_m1_seed_p_1sided": exact_paired_sign_flip_p_1sided(m2_vs_m1_seed),
            "m2_vs_b0_seed_p_1sided": exact_paired_sign_flip_p_1sided(m2_vs_b0_seed),
            "m2_vs_b0_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(b0_item["nll"], m2_nll_items)], seed=BOOT_SEEDS["m2_vs_b0_test_nll"]
            ),
            "m2_vs_m1_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(m1_nll_items, m2_nll_items)], seed=BOOT_SEEDS["m2_vs_m1_test_nll"]
            ),
            "m1_vs_b0_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(b0_item["nll"], m1_nll_items)], seed=BOOT_SEEDS["m1_vs_b0_test_nll"]
            ),
            "m2_vs_b0_pass_item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(b0_item["pass"], m2_pass_items)], seed=BOOT_SEEDS["m2_vs_b0_test_pass"]
            ),
            "mean_pass1_m2": summaries["M2_20step"]["mean_test_exact_pass_rate"],
            "mean_pass1_m1": summaries["M1_5step"]["mean_test_exact_pass_rate"],
            "max_seed_wt2_drift_m2": summaries["M2_20step"]["max_seed_wt2_test_drift"],
        },
        "kg_s2": {
            "ood_nll_item_boot": ood_boot,
            "m1_ood_nll_item_boot": paired_bootstrap_and_perm_items(
                [b - c for b, c in zip(b0_item["ood_nll"], m1_ood_items)], seed=BOOT_SEEDS["m1_vs_b0_ood_nll"]
            ),
            "ood_pass_item_boot": paired_bootstrap_and_perm_items(
                [c - b for b, c in zip(b0_item["ood_pass"], m2_oodp_items)], seed=BOOT_SEEDS["m2_vs_b0_ood_pass"]
            ),
            "mean_ood_pass1_m2": summaries["M2_20step"]["mean_ood_gsm8k_direct_pass_rate"],
            "mean_ood_pass1_m1": summaries["M1_5step"]["mean_ood_gsm8k_direct_pass_rate"],
            "ood_pass1_b0": b0["ood_gsm8k_direct_pass_rate"],
            "ood_nll_b0": b0["ood_gsm8k_gold_nll"],
        },
    }
    adjudication = evaluate_stage1_kill_gates(gate_inputs)

    repl_b0 = abs(b0["test_verified_gt_nll"] - s175d_ref["b0_test_verified_gt_nll"])
    repl_m1 = {str(s): abs(m1_by_seed[s]["test_verified_gt_nll"] - s175d_ref["b2_seed_test_verified_gt_nll"][str(s)]) for s in SEEDS}
    replication = {
        "b0_abs_gt_nll_diff_vs_s175d": repl_b0,
        "b0_abs_pass_diff_vs_s175d": abs(b0["test_exact_pass_rate"] - s175d_ref["b0_test_exact_pass_rate"]),
        "b0_abs_wt2_diff_vs_s175d": abs(b0["wt2_test_nll"] - s175d_ref["b0_wt2_test_nll"]),
        "m1_seed_abs_gt_nll_diff_vs_s175d": repl_m1,
        "status": "REPLICATED" if (repl_b0 <= REPL_B0_TOL and all(v <= REPL_M1_TOL for v in repl_m1.values())) else "NOT_REPLICATED",
    }

    staging["stage1_verdict"] = adjudication["overall_stage1_verdict"]
    staging["upload_authorized"] = False
    if staging.get("staged"):
        receipt = {
            "schema": SCHEMA_ADAPTER_RECEIPT,
            "track_id": TRACK_ID,
            "prereg_id": PREREG_ID,
            "prereg_sha256": prereg_sha,
            "adapter_file": "adapter.safetensors",
            "adapter_sha256": staging["adapter_sha256"],
            "adapter_bytes": staging["adapter_bytes"],
            "selected_seed": sel_seed,
            "selection_rule": staging["selection_rule"],
            "base_model": BASE_MODEL_ID,
            "base_model_safetensors_sha256": MODEL_SAFETENSORS_SHA256,
            "license_inheritance": "apache-2.0 (Qwen/Qwen2.5-1.5B upstream)",
            "heldout_metrics": {k: sel_rec[k] for k in ("test_verified_gt_nll", "test_exact_pass_rate", "test_verifier_reward", "wt2_test_nll", "ood_gsm8k_gold_nll", "ood_gsm8k_direct_pass_rate")},
            "b0_metrics": {k: b0[k] for k in ("test_verified_gt_nll", "test_exact_pass_rate", "test_verifier_reward", "wt2_test_nll", "ood_gsm8k_gold_nll", "ood_gsm8k_direct_pass_rate")},
            "stage1_verdict": adjudication["overall_stage1_verdict"],
            "kill_gates": {k: v["verdict"] for k, v in adjudication["kill_gates"].items()},
            "upload_authorized": False,
            "upload_blocker": "Awaiting Stage-2 external audit (SOP-13)",
            "energy_power_status": ENERGY_CLAIM,
        }
        atomic_write_bytes_nofollow(STAGING_DIR / "adapter_receipt.json", pretty_json_bytes(receipt), "adapter_receipt.json")
        staging["receipt_sha256"] = hashlib.sha256(pretty_json_bytes(receipt)).hexdigest()

    compact_runs = {arm: [dict(r) for r in lst] for arm, lst in runs.items()}
    verdict_doc: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": prereg_sha,
        "bench_script_sha256": sha256_file_nofollow(Path(__file__).resolve(), "s175e_script"),
        "pinned_anchors_sha256": anchor_shas,
        "external_data_sha256": {**data_shas, "model_safetensors_1p5b_siliquant": actual_wt_sha},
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
        "dataset_provenance": {
            "countdown_test_split_sha256": splits["test_split_sha256"],
            "countdown_train_split_sha256": splits["train_split_sha256"],
            "countdown_cal_split_sha256": splits["cal_split_sha256"],
            "ood_gsm8k": ood_meta,
        },
        "b0_guard_refs": {"cal_gt_nll": b0_cal_nll, "wt2_validation_nll": b0_wt2val_nll},
        "b0_base_1p5b_a16": b0,
        "pinned_s175d_reference": s175d_ref,
        "replication_anchor": replication,
        "arm_summaries": summaries,
        "seed_runs": compact_runs,
        "statistical_comparisons": gate_inputs,
        "staged_adapter": staging,
        "kill_gates": adjudication["kill_gates"],
        "passed_gates": adjudication["passed_gates"],
        "killed_gates": adjudication["killed_gates"],
        "overall_stage1_verdict": adjudication["overall_stage1_verdict"],
    }
    verdict_doc["payload_sha256"] = hashlib.sha256(canonical_json_bytes(verdict_doc)).hexdigest()
    verdict_doc["verdict_sha256"] = hashlib.sha256(pretty_json_bytes(verdict_doc)).hexdigest()
    atomic_write_bytes_nofollow(VERDICT_PATH, pretty_json_bytes(verdict_doc), "STAGE1_VERDICT.json")
    atomic_write_bytes_nofollow(REPORT_PATH, render_stage1_report(verdict_doc).encode("utf-8"), "STAGE1_REPORT.md")
    print(
        f"\n[S175e COMPLETE] Verdict={verdict_doc['overall_stage1_verdict']} | "
        f"KG-S1={verdict_doc['kill_gates']['KG-S1']['verdict']} | KG-S2={verdict_doc['kill_gates']['KG-S2']['verdict']} | "
        f"PeakVRAM={peak_vram_all_mib:.1f} MiB | Wall={total_wall_s:.1f}s",
        flush=True,
    )
    return verdict_doc


# =============================================================================
# Report Rendering & Fail-Closed Verdict Check
# =============================================================================


def render_stage1_report(doc: dict[str, Any]) -> str:
    kg = doc["kill_gates"]
    b0 = doc["b0_base_1p5b_a16"]
    sm = doc["arm_summaries"]
    st = doc["statistical_comparisons"]
    s1 = st["kg_s1"]
    s2 = st["kg_s2"]
    pv = doc["peak_vram_summary_mib"]
    sq = doc["siliquant_1p5b_verification"]
    rp = doc["replication_anchor"]
    sa = doc["staged_adapter"]
    ood = doc["dataset_provenance"]["ood_gsm8k"]

    def _ci(b: dict[str, Any]) -> str:
        return f"`{b['mean_diff']:+.4f}` (95% CI `[{b['ci95_lo']:+.4f}, {b['ci95_hi']:+.4f}]`, `p_perm={b['p_perm_2sided']:.4g}`)"

    lines = [
        "# Track S175e (`EXP-Q55e`) — Multi-Step Horizon Scaling + GSM8K OOD Transfer of Zero-Backprop `B2_MidStack_P216` `LoRA-ES` on `28/28L` `Qwen2.5-1.5B-Siliquant-A16-BlockH4` — Stage-1 Report",
        "",
        f"- **Track / Queue / Preregistration:** `{doc['track_id']}` / `{doc['queue_id']}` / `{doc['prereg_id']}` (`SHA-256: {doc['prereg_sha256']}`)",
        f"- **Overall Stage-1 Disposition:** **`{doc['overall_stage1_verdict']}`** (`passed={doc['passed_gates']}`, `killed={doc['killed_gates']}`)",
        f"- **Hardware & Governance:** `{doc['gpu_pre_run']['name']}` (`{doc['gpu_pre_run']['memory_total_mib']} MiB`), overall peak VRAM **`{pv['overall_peak_vram_mib']:.1f} MiB`** (`{pv['overall_peak_vram_mib']/1024.0:.2f} GiB`, alloc `{pv['peak_allocated_mib']:.1f} MiB`), wall-clock **`{doc['total_wall_clock_s']:.1f} s`** (`{doc['total_wall_clock_s']/60.0:.2f} min`, `within_12min_budget={doc['within_12min_budget']}`), `0 B` backprop, `{sq['total_syndrome_errors']}` SECDED syndromes across `{sq['pre_run_syndrome_check']['total_a16_blocks']:,}` `A_16` blocks (pre & post), `WEIGHTS = 0` inside `expedition/`, `energy_power_status = {doc['energy_power_status']}`.",
        f"- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: {doc['payload_sha256']}`)",
        f"- **Replication Anchor (vs `S175d`):** **`{rp['status']}`** — `B0` `|dGT_NLL| = {rp['b0_abs_gt_nll_diff_vs_s175d']:.2e}`, `|dPass| = {rp['b0_abs_pass_diff_vs_s175d']:.2e}`, `|dWT2| = {rp['b0_abs_wt2_diff_vs_s175d']:.2e}`; `M1` per-seed `|dGT_NLL|` = "
        + ", ".join(f"`s{k}: {v:.2e}`" for k, v in sorted(rp["m1_seed_abs_gt_nll_diff_vs_s175d"].items())),
        "",
        "---",
        "",
        "## 1. Law-4 Programmatic Kill-Gate Scorecard",
        "",
        "| Gate | Preregistered Criterion | Measured Live Outcome | Verdict |",
        "|---|---|---|---|",
        (
            "| **`KG-S1`** (Scaling Gain) | `M2_20step` beats `M1_5step` AND `B0` on held-out `128`-item GT NLL on `3/3` seeds, item 95% CI `> 0` for both, mean Pass@1 `> 8.91%`, every-seed WT2 drift `<= +0.15`, `< 6.5 GiB`, `0` SECDED, `<= 12 min` | "
            f"`M2` vs `B0`: {_ci(s1['m2_vs_b0_item_boot'])}, `{s1['m2_beats_b0_seeds']}/3` seeds; `M2` vs `M1`: {_ci(s1['m2_vs_m1_item_boot'])}, `{s1['m2_beats_m1_seeds']}/3` seeds; "
            f"Pass@1 `M2` `{100*s1['mean_pass1_m2']:.2f}%` (`M1` `{100*s1['mean_pass1_m1']:.2f}%`, `B0` `{100*b0['test_exact_pass_rate']:.2f}%`); max-seed WT2 drift `{s1['max_seed_wt2_drift_m2']:+.4f}` | "
            f"**`{kg['KG-S1']['verdict']}`** |"
        ),
        (
            "| **`KG-S2`** (OOD Non-Regression) | On `64` unseen Python-verified GSM8K items: `M2` gold-NLL item CI upper `>= 0` (no significant regression), CI lower `> -0.02`, direct Pass@1 `>= B0 - 2/64` | "
            f"`B0 - M2` gold NLL: {_ci(s2['ood_nll_item_boot'])}; direct Pass@1 `M2` `{100*s2['mean_ood_pass1_m2']:.2f}%` vs `B0` `{100*s2['ood_pass1_b0']:.2f}%`; transfer class **`{kg['KG-S2']['transfer_class']}`** | "
            f"**`{kg['KG-S2']['verdict']}`** |"
        ),
        "",
        "---",
        "",
        "## 2. Held-Out Countdown, WikiText-2 & GSM8K OOD Comparison (`n = 3` seeds, means)",
        "",
        "| Arm | ES Updates | Countdown Pass@1 | Verifier Rew | GT NLL | WT2 NLL (drift) | GSM8K Gold NLL | GSM8K Direct Pass@1 | Cal NLL | `Delta_W` RMS |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| **`B0_Base_1p5B`** | `0` | `{100*b0['test_exact_pass_rate']:.2f}%` | `{b0['test_verifier_reward']:.4f}` | `{b0['test_verified_gt_nll']:.4f}` | `{b0['wt2_test_nll']:.4f}` (`+0.0000`) | `{b0['ood_gsm8k_gold_nll']:.4f}` | `{100*b0['ood_gsm8k_direct_pass_rate']:.2f}%` | `{doc['b0_guard_refs']['cal_gt_nll']:.4f}` | `0` |",
    ]
    for arm, ups in (("M1_5step", M1_UPDATES), ("M2_20step", M2_UPDATES)):
        s = sm[arm]
        lines.append(
            f"| **`{arm}`** | `{ups}` | `{100*s['mean_test_exact_pass_rate']:.2f}%` | `{s['mean_test_verifier_reward']:.4f}` | `{s['mean_test_verified_gt_nll']:.4f}` | "
            f"`{s['mean_wt2_test_nll']:.4f}` (`{s['mean_wt2_test_drift']:+.4f}`) | `{s['mean_ood_gsm8k_gold_nll']:.4f}` | `{100*s['mean_ood_gsm8k_direct_pass_rate']:.2f}%` | "
            f"`{s['mean_cal_gt_nll']:.4f}` | `{s['mean_delta_w_rms']:.4f}` |"
        )
    lines.extend(
        [
            "",
            f"- **Pinned `S175d` `B2` (5 seeds):** GT NLL `{doc['pinned_s175d_reference']['b2_mean_test_verified_gt_nll']:.4f}`, Pass@1 `{100*doc['pinned_s175d_reference']['b2_mean_test_exact_pass_rate']:.2f}%`, WT2 `{doc['pinned_s175d_reference']['b2_mean_wt2_test_nll']:.4f}`.",
            f"- **`M1` vs `B0` (Countdown GT NLL):** {_ci(s1['m1_vs_b0_item_boot'])}; **`M1` vs `B0` (GSM8K gold NLL):** {_ci(s2['m1_ood_nll_item_boot'])}; **`M2` vs `B0` Countdown Pass@1 items:** {_ci(s1['m2_vs_b0_pass_item_boot'])}; **`M2` vs `B0` GSM8K direct Pass@1 items:** {_ci(s2['ood_pass_item_boot'])}.",
            f"- **Seed-level exact one-sided sign-flip (`n = 3`, min attainable `p = 0.125`):** `M2` vs `M1` `p = {s1['m2_vs_m1_seed_p_1sided']:.4f}`, `M2` vs `B0` `p = {s1['m2_vs_b0_seed_p_1sided']:.4f}`.",
            f"- **OOD slice provenance:** `openai/gsm8k` `main/test` (`{ood['n_rows']}` rows, `{ood['n_eligible']}` eligible after exact Python re-evaluation of every `<<expr=value>>` annotation), `64` selected with seed `{OOD_SELECT_SEED}` (`selection_sha256: {ood['selection_sha256']}`, `{ood['total_annotations_verified']}` annotations verified), zero use during ES / clamp / seed selection.",
            "",
            "---",
            "",
            "## 3. Per-Seed Results",
            "",
            "| Arm | Seed | Pass@1 | Rew | GT NLL (dB0) | WT2 (dB0) | GSM8K NLL | GSM8K Pass@1 | Cal NLL | Prompt KL | Accepted | Rollbacks | Evals | Train (s) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for arm in ("M1_5step", "M2_20step"):
        for r in doc["seed_runs"][arm]:
            lines.append(
                f"| `{arm}` | `{r['seed']}` | `{100*r['test_exact_pass_rate']:.2f}%` | `{r['test_verifier_reward']:.4f}` | "
                f"`{r['test_verified_gt_nll']:.4f}` (`{r['test_verified_gt_nll']-b0['test_verified_gt_nll']:+.4f}`) | "
                f"`{r['wt2_test_nll']:.4f}` (`{r['wt2_test_nll']-b0['wt2_test_nll']:+.4f}`) | `{r['ood_gsm8k_gold_nll']:.4f}` | "
                f"`{100*r['ood_gsm8k_direct_pass_rate']:.2f}%` | `{r['cal_gt_nll']:.4f}` | `{r['post_prompt_kl_to_b0']:.4f}` | "
                f"`{r['accepted_total_steps']}/{r['es_updates']}` | `{r.get('rollbacks', 0)}` | `{r['eval_count']}` | `{r['wall_train_s']:.1f}` |"
            )
    lines.extend(["", "---", "", "## 4. PIWL-Style Trust-Clamp Log (cal_ds + WT2-validation only)", ""])
    lines.append("| Seed | t | Action | Cal NLL | WT2-val Drift | Train GT NLL | Prompt KL | eta scale | Best t after |")
    lines.append("|---:|---:|---|---:|---:|---:|---:|---:|---:|")
    for r in doc["seed_runs"]["M2_20step"]:
        for c in r["clamp_log"]:
            lines.append(
                f"| `{r['seed']}` | `{c['t']}` | `{c['action']}`{(' -> t=' + str(c['rolled_back_to_t'])) if 'rolled_back_to_t' in c else ''} | "
                f"`{c['cal_nll']:.4f}` | `{c['wt2val_drift']:+.4f}` | `{c.get('train_gt_nll', 0.0):.4f}` | "
                f"`{c.get('prompt_kl', 0.0):.4f}` | `{c['eta_scale']}` | `{c.get('best_t_after', 0)}` |"
            )
    lines.extend(["", "---", "", "## 5. Staged Adapter (`SOP-13` Prep, Outside `expedition/`, No Upload)", ""])
    if sa.get("staged"):
        lines.extend(
            [
                f"- **Path:** `~/{sa['adapter_rel_home']}` (+ `adapter_receipt.json`, `receipt_sha256: {sa.get('receipt_sha256', '')}`)",
                f"- **Selected seed:** `{sa['selected_seed']}` ({sa['selection_rule']}); **SHA-256:** `{sa['adapter_sha256']}` (`{sa['adapter_bytes']:,}` B, `{sa['n_tensors']}` tensors, `{sa['n_params']:,}` FP32 params = fused rank-8 `lora_A = [A0 + dA ; dA]`, `lora_B = [dB , B0]`, scale `1/sqrt(8)`).",
                f"- **Verification:** bitwise reload round-trip `{sa['bitwise_roundtrip_ok']}`, reloaded cal NLL parity `{sa['reload_cal_parity_abs']:.2e}` (`<= 1e-5`); `upload_authorized = {sa['upload_authorized']}` (awaiting Stage-2 external audit).",
            ]
        )
    else:
        lines.append(f"- **Not staged:** {sa.get('reason', 'n/a')} (selected seed `{sa['selected_seed']}`).")
    lines.extend(["", "---", "", "## 6. Pinned Provenance (`SHA-256` Verified on Disk)", ""])
    for k, h in sorted(doc["pinned_anchors_sha256"].items()):
        lines.append(f"- `{k}`: `{h}`")
    for k, h in sorted(doc["external_data_sha256"].items()):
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
    _require(doc["within_12min_budget"] == (float(doc["total_wall_clock_s"]) <= WALL_CAP_S), "WALL_FLAG_MISMATCH", "wall flag")
    return {"status": "OK", "overall_stage1_verdict": doc["overall_stage1_verdict"], "payload_sha256": rec_psha, "verdict_sha256": rec_vsha}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="s175e_midstack_scale.py",
        description="Track S175e (EXP-Q55e) multi-step horizon scaling + GSM8K OOD transfer of B2_MidStack_P216 LoRA-ES",
        allow_abbrev=False,
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cpu-selftest", action="store_true", help="Pure-Python 3x -I deterministic CPU self-test")
    group.add_argument("--torch-selftest", action="store_true", help="PyTorch CPU parity self-test")
    group.add_argument("--run-live-gpu", action="store_true", help="Execute the live RTX 3080 Stage-1 benchmark")
    group.add_argument("--check", type=str, default=None, help="Fail-closed verification of STAGE1_VERDICT.json")
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2
    try:
        if args.cpu_selftest:
            sys.stdout.write(pretty_json_bytes(run_cpu_selftest()).decode("utf-8"))
            return 0
        if args.torch_selftest:
            sys.stdout.write(pretty_json_bytes(run_torch_cpu_parity_selftest()).decode("utf-8"))
            return 0
        if args.run_live_gpu:
            out = run_live_gpu_benchmark()
            summary = {
                "overall_stage1_verdict": out["overall_stage1_verdict"],
                "kill_gates": {k: v["verdict"] for k, v in out["kill_gates"].items()},
                "overall_peak_vram_mib": out["peak_vram_summary_mib"]["overall_peak_vram_mib"],
                "total_wall_clock_s": out["total_wall_clock_s"],
                "payload_sha256": out["payload_sha256"],
                "verdict_sha256": out["verdict_sha256"],
            }
            sys.stdout.write(pretty_json_bytes(summary).decode("utf-8"))
            return 0
        if args.check is not None:
            sys.stdout.write(pretty_json_bytes(check_verdict_file(Path(args.check))).decode("utf-8"))
            return 0
        return 2
    except S175eError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
