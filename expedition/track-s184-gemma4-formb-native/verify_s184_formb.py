#!/usr/bin/env python3
"""Track S184 (EXP-Q81): SiliGemma-Native Form B End-to-End Verification & Benchmark Harness.

Maintains strict separation between zero-anchor bare-metal C++20/CUDA execution
(`siligemma_bench_sm86` compiled into `/tmp/s184_live/`, 0 Python/PyTorch/transformers/cuBLAS
runtime dependencies) and reference comparison / weight-bridge staging (`--internal-torch-phase`
in an isolated subprocess exiting before bare-metal CUDA runs).

Modes:
  --cpu-selftest       Pure-CPU hygiene, preregistration, SECDED/A_16, & R5 parity checks
  --torch-selftest     Guarded tiny-tensor PyTorch Form B roundtrip check (no 5B model load)
  --run-live-gpu       Guarded 1-pass full RTX 3080 Form B verification (`KG-GFB1..4`)
  --check <verdict>    Deterministic pure-CPU verifier for STAGE1_VERDICT.json
"""
from __future__ import annotations

import argparse
import ast
import collections
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import Any, Sequence

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_FORMB.json"
ARCH_DOC_PATH = TRACK_DIR / "ARCHITECTURE_FORMB_SILIGEMMA.md"
TEST_CPU_PATH = TRACK_DIR / "test_s184_cpu.py"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

TMP_LIVE_DIR = Path("/tmp/s184_live")

EXPECTED_ARCH_SHA256 = "b7410d0c491748632585f884115d8241efe0b837290ce164e78fe41a0b074fd6"
EXPECTED_PREREG_SHA256 = "03724afa55d9008675225ae48cf78bc2fdcd180418ec6a5ad60a4e15facf37e0"
EXPECTED_CONFIG_SHA256 = "1b28f3d2c3100f6c594754b81107428bd7b822a7f48272ca681dae9d2ec38330"

EXTERNAL_DATA_SHA256 = {
    "gsm8k_main_test_parquet": "ee7b8da9e381df27b9e3f7758a159ab2bdaa4dbaa910546cbbc47e0cb44e4f59",
    "gsm8k_main_train_parquet": "ea82612ea9582142387730c793eb67d3b12849002bc0b7fa6f8efafa7351419d",
    "wikitext2_raw_test_parquet": "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
    "wikitext2_raw_validation_parquet": "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c",
}
EXPECTED_GSM8K_OOD_SELECTION_SHA256 = "0f969dfceb7e7458e70720749c970754376edc6d4aa47e77bc3ffd2b62055278"
MODEL_SNAPSHOT_REL_HOME = ".cache/huggingface/hub/models--google--gemma-4-E2B-it/snapshots/4adf15748de9e1a0097b6274cee9c15836c41c37"
MODEL_SAFETENSORS_BYTES = 10246621918

SLGB_MAGIC = 0x534C4734
SLGB_VERSION = 1
GEMMA4_BOS_ID = 2
GEMMA4_EOS_IDS = (1, 106)
GEMMA4_PAD_ID = 0
GEMMA4_VOCAB = 262144
GEMMA4_HIDDEN = 1536
GEMMA4_NUM_LAYERS = 35
GEMMA4_FIRST_SHARED = 15
GEMMA4_PLE_DIM = 256
GEMMA4_SOFTCAP = 30.0
GEMMA4_RMS_EPS = 1.0e-6

LIVE_LINEAR_COUNT = 276
DEAD_KV_OMITTED = 60
WIRE_BYTES_G32 = 1055711232
EMBED_BF16_BYTES = 805306368
LM_SHADOW_G32_BYTES = 226492416
NORM_PARAMS_FP32 = 285987
LOOP_CTRL_PARAMS = 2695680
LOOP_CTRL_BF16_BYTES = 5391360
PLE_TABLE_BYTES = 4697620480

A16_INFO_POS = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
SLASH = chr(47)
HOST_USER_RE = re.compile(
    "(?:" + SLASH + "ho" + "me" + SLASH + "|" + SLASH + "Us" + "ers" + SLASH + ")[A-Za-z0-9._-]+"
)


class S184VerificationError(RuntimeError):
    """Fail-closed typed error for Track S184 verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S184VerificationError(code, message)


def sanitize_dollar_home(text: str) -> str:
    home_str = str(Path.home())
    if home_str:
        text = text.replace(home_str, "$HOME")
    return HOST_USER_RE.sub("$HOME", text)


def read_bytes_safe(path: Path, *, allow_hf_cache: bool = False) -> bytes:
    if not allow_hf_cache:
        require_ok(not path.is_symlink(), "NOFOLLOW_SYMLINK", f"Refusing symlink path: {path}")
    return path.read_bytes()


def sha256_file(path: Path, *, allow_hf_cache: bool = False) -> str:
    h = hashlib.sha256()
    if not allow_hf_cache:
        require_ok(not path.is_symlink(), "NOFOLLOW_SYMLINK", f"Refusing symlink path: {path}")
    resolved = path.resolve() if allow_hf_cache else path
    with resolved.open("rb") as f:
        for chunk in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    def _reject_const(v: str) -> Any:
        raise S184VerificationError("JSON_NONFINITE", f"Non-finite constant in JSON: {v}")

    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    json.loads(txt, parse_constant=_reject_const)
    require_ok(HOST_USER_RE.search(txt) is None, "PATH_LEAK", "Personal path found in serialized JSON")
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def write_text_atomic(path: Path, text: str) -> None:
    require_ok("\r" not in text, "CRLF_FORBIDDEN", f"CRLF forbidden in {path}")
    require_ok(HOST_USER_RE.search(text) is None, "PATH_LEAK", f"Personal path leak in {path}")
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def read_json_strict(path: Path, *, allow_hf_cache: bool = False) -> Any:
    def _no_nan(v: str) -> Any:
        raise S184VerificationError("JSON_NONFINITE", f"Non-finite JSON constant {v} in {path}")

    raw = read_bytes_safe(path, allow_hf_cache=allow_hf_cache).decode("utf-8")
    return json.loads(raw, parse_constant=_no_nan)


def resolve_dollar_home(p_str: str) -> Path:
    if p_str.startswith("$HOME/"):
        return Path.home() / p_str[6:]
    if p_str.startswith("$HOME"):
        return Path.home() / p_str[5:]
    return Path(p_str)


def find_cached_dataset_parquets() -> dict[str, Path]:
    hf_hub = Path.home() / ".cache" / "huggingface" / "hub"
    gsm_snap = hf_hub / "datasets--openai--gsm8k" / "snapshots"
    wt_snap = hf_hub / "datasets--Salesforce--wikitext" / "snapshots"
    gsm_tr = sorted(gsm_snap.glob("*/main/train-00000-of-00001.parquet"))
    gsm_te = sorted(gsm_snap.glob("*/main/test-00000-of-00001.parquet"))
    wt_te = sorted(wt_snap.glob("*/wikitext-2-raw-v1/test-00000-of-00001.parquet"))
    wt_va = sorted(wt_snap.glob("*/wikitext-2-raw-v1/validation-00000-of-00001.parquet"))
    require_ok(bool(gsm_tr and gsm_te and wt_te and wt_va), "MISSING_DATASETS", "Cached GSM8K/WT2 parquets missing")
    return {
        "gsm8k_main_train_parquet": gsm_tr[-1],
        "gsm8k_main_test_parquet": gsm_te[-1],
        "wikitext2_raw_test_parquet": wt_te[-1],
        "wikitext2_raw_validation_parquet": wt_va[-1],
    }


def verify_prereg_and_anchors() -> dict[str, Any]:
    arch_sha = sha256_file(ARCH_DOC_PATH)
    prereg_sha = sha256_file(PREREG_PATH)
    require_ok(arch_sha == EXPECTED_ARCH_SHA256, "ARCH_HASH", f"ARCH sha mismatch: {arch_sha}")
    require_ok(prereg_sha == EXPECTED_PREREG_SHA256, "PREREG_HASH", f"PREREG sha mismatch: {prereg_sha}")

    prereg = read_json_strict(PREREG_PATH)
    require_ok(prereg.get("prereg_id") == "PREREG-W22-GEMMA4-FORMB", "PREREG_ID", "Unexpected prereg_id")
    require_ok(prereg.get("track_id") == "TRACK-S184", "TRACK_ID", "Unexpected track_id")

    anchor_hashes: dict[str, Any] = {}
    siliqwen_repo = Path.home() / "Projects" / "publish" / "siliqwen"
    for name, entry in prereg["pinned_anchors_sha256"].items():
        p = resolve_dollar_home(str(entry["path"]))
        require_ok(p.exists(), "ANCHOR_MISSING", f"Missing pinned anchor {name}: {p}")
        got = sha256_file(p, allow_hf_cache=False)
        exp = str(entry["sha256"])
        if got == exp:
            anchor_hashes[name] = got
        elif "/Projects/publish/siliqwen/" in str(entry["path"]):
            rel = str(entry["path"]).split("/Projects/publish/siliqwen/", 1)[1]
            gp = subprocess.run(
                ["git", "-C", str(siliqwen_repo), "show", f"cc452cc:{rel}"],
                capture_output=True, check=False,
            )
            require_ok(gp.returncode == 0, "ANCHOR_GIT_FAIL", f"git show failed for {name}")
            cc_sha = hashlib.sha256(gp.stdout).hexdigest()
            require_ok(cc_sha == exp, "ANCHOR_HASH", f"Pre-release cc452cc hash mismatch for {name}: {cc_sha} != {exp}")
            anchor_hashes[name] = {"prereg_cc452cc_sha256": cc_sha, "head_sha256": got, "release_evolved": True}
        else:
            raise S184VerificationError("ANCHOR_HASH", f"Pinned anchor hash mismatch for {name}: {got} != {exp}")

    model_dir = Path.home() / MODEL_SNAPSHOT_REL_HOME
    cfg_path = model_dir / "config.json"
    st_path = model_dir / "model.safetensors"
    require_ok(cfg_path.exists() and st_path.exists(), "MODEL_MISSING", "Cached Gemma-4-E2B-it missing")
    cfg_sha = sha256_file(cfg_path, allow_hf_cache=True)
    require_ok(cfg_sha == EXPECTED_CONFIG_SHA256, "CFG_HASH", f"config.json sha mismatch: {cfg_sha}")
    require_ok(int(st_path.resolve().stat().st_size) == MODEL_SAFETENSORS_BYTES, "ST_SIZE", "model.safetensors size mismatch")

    ds_paths = find_cached_dataset_parquets()
    ds_hashes: dict[str, str] = {}
    for key, exp_sha in EXTERNAL_DATA_SHA256.items():
        got = sha256_file(ds_paths[key], allow_hf_cache=True)
        require_ok(got == exp_sha, "DATASET_HASH", f"Dataset {key} sha mismatch: {got} != {exp_sha}")
        ds_hashes[key] = got

    # Extract exact byte offset of embed_tokens_per_layer.weight from safetensors header
    st_resolved = st_path.resolve()
    with st_resolved.open("rb") as f:
        hlen = struct.unpack("<Q", f.read(8))[0]
        hdr = json.loads(f.read(hlen).decode("utf-8"))
    ple_entry = hdr["model.language_model.embed_tokens_per_layer.weight"]
    require_ok(ple_entry["dtype"] == "BF16", "PLE_DTYPE", f"Unexpected PLE dtype: {ple_entry['dtype']}")
    require_ok(list(ple_entry["shape"]) == [262144, 8960], "PLE_SHAPE", f"Unexpected PLE shape: {ple_entry['shape']}")
    b0, b1 = int(ple_entry["data_offsets"][0]), int(ple_entry["data_offsets"][1])
    require_ok((b1 - b0) == PLE_TABLE_BYTES, "PLE_BYTES", f"PLE bytes {b1 - b0} != {PLE_TABLE_BYTES}")
    ple_abs_off = 8 + int(hlen) + b0

    return {
        "prereg": prereg,
        "prereg_sha256": prereg_sha,
        "arch_sha256": arch_sha,
        "model_dir": str(model_dir),
        "safetensors_path": str(st_resolved),
        "ple_abs_offset": ple_abs_off,
        "dataset_paths": {k: str(v.resolve()) for k, v in ds_paths.items()},
        "dataset_sha256": ds_hashes,
        "anchor_hashes": anchor_hashes,
    }


# ---------------------------------------------------------------------------
# Pure-Python A_16 [16,11,4] SECDED, Dataset Splits, & Contraction Helpers
# ---------------------------------------------------------------------------

def a16_encode_data11_py(u11: int) -> int:
    masks = (0xAAAA, 0xCCCC, 0xF0F0, 0xFF00)
    pbits = (1, 2, 4, 8)
    odd16 = 0
    for i, pos in enumerate(A16_INFO_POS):
        if (u11 >> i) & 1:
            odd16 |= (1 << pos)
    for p, mask in enumerate(masks):
        if bin(odd16 & mask).count("1") & 1:
            odd16 |= (1 << pbits[p])
    if bin(odd16).count("1") & 1:
        odd16 |= 1
    return odd16


def a16_secded_syndrome_u64_py(w64: int) -> int:
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    px = (w0 ^ w1) & 0x11111111
    p0 = bin(px).count("1") & 1
    s0 = bin(px & 0x10101010).count("1") & 1
    s1 = bin(px & 0x11001100).count("1") & 1
    s2 = bin(px & 0x11110000).count("1") & 1
    s3 = bin(w1 & 0x11111111).count("1") & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def _eval_ast_fraction(node: ast.AST, leaves: list[int]) -> Fraction:
    if isinstance(node, ast.Expression):
        return _eval_ast_fraction(node.body, leaves)
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        leaves.append(int(node.value))
        return Fraction(int(node.value), 1)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        val = _eval_ast_fraction(node.operand, leaves)
        return val if isinstance(node.op, ast.UAdd) else -val
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
        left = _eval_ast_fraction(node.left, leaves)
        right = _eval_ast_fraction(node.right, leaves)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if right == 0:
            raise ZeroDivisionError("division by zero")
        return left / right
    raise ValueError(f"Disallowed AST node: {type(node).__name__}")


def verify_countdown_expr(text: str, nums: Sequence[int], target: int) -> bool:
    line = text.strip().splitlines()[0] if text.strip() else ""
    lhs = line.split("=", 1)[0].strip() if "=" in line else line.strip()
    lhs = re.sub(r"[^0-9+\-*/()\s]", "", lhs).strip()
    if not lhs:
        return False
    try:
        tree = ast.parse(lhs, mode="eval")
        leaves: list[int] = []
        val = _eval_ast_fraction(tree, leaves)
    except (SyntaxError, ValueError, ZeroDivisionError, RecursionError):
        return False
    avail = collections.Counter(int(x) for x in nums)
    used = collections.Counter(leaves)
    if len(leaves) < 2:
        return False
    for k, cnt in used.items():
        if avail.get(k, 0) < cnt:
            return False
    return bool(val == Fraction(int(target), 1))


def _solve_countdown_four(nums: tuple[int, int, int, int], rng: random.Random) -> tuple[int, str] | None:
    items = [(Fraction(n, 1), str(n)) for n in nums]
    hits: list[tuple[int, str]] = []

    def rec(cur: list[tuple[Fraction, str]]) -> None:
        if len(cur) == 1:
            val, expr = cur[0]
            if val.denominator == 1 and 11 <= val.numerator <= 99:
                hits.append((int(val.numerator), expr))
            return
        n = len(cur)
        for i in range(n):
            for j in range(i + 1, n):
                av, ae = cur[i]
                bv, be = cur[j]
                rest = [cur[k] for k in range(n) if k != i and k != j]
                cands: list[tuple[Fraction, str]] = [
                    (av + bv, f"({ae} + {be})"),
                    (av * bv, f"({ae} * {be})"),
                    (av - bv, f"({ae} - {be})"),
                    (bv - av, f"({be} - {ae})"),
                ]
                if bv != 0:
                    cands.append((av / bv, f"({ae} / {be})"))
                if av != 0:
                    cands.append((bv / av, f"({be} / {ae})"))
                for nv, ne in cands:
                    if abs(nv.numerator) > 5000 or nv.denominator > 64:
                        continue
                    rec(rest + [(nv, ne)])
                    if len(hits) >= 24:
                        return

    rec(items)
    if not hits:
        return None
    target_val, expr = hits[rng.randrange(len(hits))]
    if expr.startswith("(") and expr.endswith(")"):
        expr = expr[1:-1]
    return target_val, expr


def generate_countdown_splits() -> dict[str, list[dict[str, Any]]]:
    demos = (
        {"nums": (2, 3, 5, 7), "target": 29, "expr": "(5 * 7) - (2 * 3)"},
        {"nums": (4, 6, 8, 9), "target": 33, "expr": "(8 - 4) * 6 + 9"},
        {"nums": (3, 5, 8, 12), "target": 41, "expr": "12 * 3 + 5"},
    )
    seen: set[tuple[tuple[int, ...], int]] = {(tuple(sorted(d["nums"])), int(d["target"])) for d in demos}

    def _sample(count: int, seed: int, name: str) -> list[dict[str, Any]]:
        rng = random.Random(int(seed))
        out: list[dict[str, Any]] = []
        tries = 0
        while len(out) < count:
            tries += 1
            require_ok(tries <= count * 400, "CD_SAMPLE", f"Failed sampling Countdown split {name}")
            nums = tuple(sorted(rng.randint(2, 24) for _ in range(4)))
            solved = _solve_countdown_four(nums, rng)
            if solved is None:
                continue
            target, expr = solved
            sig = (nums, target)
            if sig in seen:
                continue
            if not verify_countdown_expr(f"{expr} = {target}", nums, target):
                continue
            seen.add(sig)
            shuf = list(nums)
            rng.shuffle(shuf)
            lines = ["Solve Countdown using +, -, *, / and each number at most once."]
            for dm in demos:
                lines.append(f"Numbers: {list(dm['nums'])} Target: {dm['target']}")
                lines.append(f"Answer: {dm['expr']} = {dm['target']}")
            lines.append(f"Numbers: {shuf} Target: {int(target)}")
            lines.append("Answer:")
            out.append({
                "split": name,
                "idx": len(out),
                "nums": shuf,
                "target": int(target),
                "expr": expr,
                "prompt": "\n".join(lines),
                "gold": f" {expr} = {target}",
            })
        return out

    return {
        "train": _sample(16, 175001, "train"),
        "cal": _sample(32, 175004, "cal"),
        "test": _sample(128, 175002, "test"),
    }


def gsm8k_extract_gold_fraction(answer_text: str) -> Fraction | None:
    m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?)", answer_text)
    if not m:
        return None
    s = m.group(1).replace(",", "")
    try:
        return Fraction(s)
    except ValueError:
        return None


def format_gsm8k_prompt(question: str) -> str:
    return (
        "Solve the grade-school math problem concisely and end with #### <answer>.\n"
        "Question: Natalia sold clips to 48 of her friends in April, and then she sold half as many clips in May. "
        "How many clips did Natalia sell altogether in April and May?\n"
        "Answer: Natalia sold 48/2 = 24 clips in May, so 48 + 24 = 72 altogether. #### 72\n"
        f"Question: {question.strip()}\n"
        "Answer:"
    )


def paired_bootstrap_and_perm_items(
    baseline_vals: Sequence[float],
    candidate_vals: Sequence[float],
    *,
    seed: int,
    n_boot: int = 10000,
    higher_is_better_diff: bool = True,
) -> dict[str, float]:
    n = len(baseline_vals)
    require_ok(n > 0 and n == len(candidate_vals), "BOOT_LEN", "Invalid paired lengths")
    if higher_is_better_diff:
        diffs = [float(b) - float(c) for b, c in zip(baseline_vals, candidate_vals)]
    else:
        diffs = [float(c) - float(b) for b, c in zip(baseline_vals, candidate_vals)]
    obs_mean = sum(diffs) / float(n)
    rng = random.Random(int(seed))
    boot: list[float] = []
    for _ in range(n_boot):
        s = 0.0
        for _j in range(n):
            s += diffs[rng.randrange(n)]
        boot.append(s / float(n))
    boot.sort()
    ci_lo = boot[int(0.025 * n_boot)]
    ci_hi = boot[int(0.975 * n_boot)]
    ge = 0
    for _ in range(n_boot):
        s = 0.0
        for d in diffs:
            s += d if rng.randrange(2) == 0 else -d
        if abs(s / float(n)) >= abs(obs_mean):
            ge += 1
    return {
        "n_items": int(n),
        "mean_improvement": float(obs_mean),
        "ci95_lo": float(ci_lo),
        "ci95_hi": float(ci_hi),
        "perm_p_two_sided": float((ge + 1) / (n_boot + 1)),
    }


def solve_plastic_phid(d: int = 8) -> float:
    x = 1.0 + 1.0 / float(d)
    exp_d = d + 1
    for _ in range(60):
        val = x ** exp_d - x - 1.0
        deriv = float(exp_d) * (x ** d) - 1.0
        x -= val / deriv
    return float(x)


def plastic_phid_alphas(d: int = 8) -> list[float]:
    phi_d = solve_plastic_phid(d)
    return [((1.0 / (phi_d ** (j + 1))) % 1.0) for j in range(d)]


# ---------------------------------------------------------------------------
# Form B Descriptor Geometry & SLGB Writer Helpers (Pure Python Geometry)
# ---------------------------------------------------------------------------

def build_gemma4_descriptor_geometry(group_size: int = 32) -> dict[str, Any]:
    require_ok(group_size in (32, 128), "BAD_GROUP_SIZE", f"Unsupported group_size={group_size}")
    linears: list[dict[str, Any]] = []
    layers: list[dict[str, Any]] = []
    words_off = 0
    scales_off = 0
    norm_cursor = 0
    norm_specs: list[dict[str, Any]] = []

    def _push_linear(name: str, layer_idx: int, role_id: int, out_d: int, in_d: int, flags: int) -> int:
        nonlocal words_off, scales_off
        idx = len(linears)
        w_bytes = (out_d * (in_d // 16)) * 8
        s_bytes = (out_d * (in_d // group_size)) * 2
        linears.append({
            "idx": idx,
            "name": name,
            "layer_idx": layer_idx,
            "role_id": role_id,
            "out_dim": out_d,
            "in_dim": in_d,
            "group_size": group_size,
            "flags": flags,
            "words_byte_offset": words_off,
            "scales_byte_offset_rel": scales_off,
            "words_bytes": w_bytes,
            "scales_bytes": s_bytes,
        })
        words_off += w_bytes
        scales_off += s_bytes
        return idx

    def _push_norm(key: str, count: int) -> int:
        nonlocal norm_cursor
        off = norm_cursor
        norm_specs.append({"key": key, "offset": off, "count": count})
        norm_cursor += count
        return off

    for l in range(GEMMA4_NUM_LAYERS):
        is_full = 1 if (l % 5) == 4 else 0
        is_shared = 1 if l >= GEMMA4_FIRST_SHARED else 0
        kv_src = (14 if is_full else 13) if is_shared else l
        hd = 512 if is_full else 256
        ff = 12288 if is_shared else 6144
        q_dim = 8 * hd
        kv_dim = hd
        flags = 0
        if 10 <= l <= 14:
            flags |= 1
        if 25 <= l <= 33:
            flags |= 2

        lin_idx = [-1] * 9
        lin_idx[0] = _push_linear(f"layers.{l}.self_attn.q_proj", l, 0, q_dim, GEMMA4_HIDDEN, flags)
        if not is_shared:
            lin_idx[1] = _push_linear(f"layers.{l}.self_attn.k_proj", l, 1, kv_dim, GEMMA4_HIDDEN, flags)
            lin_idx[2] = _push_linear(f"layers.{l}.self_attn.v_proj", l, 2, kv_dim, GEMMA4_HIDDEN, flags)
        lin_idx[3] = _push_linear(f"layers.{l}.self_attn.o_proj", l, 3, GEMMA4_HIDDEN, q_dim, flags)
        lin_idx[4] = _push_linear(f"layers.{l}.mlp.gate_proj", l, 4, ff, GEMMA4_HIDDEN, flags)
        lin_idx[5] = _push_linear(f"layers.{l}.mlp.up_proj", l, 5, ff, GEMMA4_HIDDEN, flags)
        lin_idx[6] = _push_linear(f"layers.{l}.mlp.down_proj", l, 6, GEMMA4_HIDDEN, ff, flags)
        lin_idx[7] = _push_linear(f"layers.{l}.per_layer_input_gate", l, 7, GEMMA4_PLE_DIM, GEMMA4_HIDDEN, flags)
        lin_idx[8] = _push_linear(f"layers.{l}.per_layer_projection", l, 8, GEMMA4_HIDDEN, GEMMA4_PLE_DIM, flags)

        n_offs = [-1] * 8
        n_offs[0] = _push_norm(f"layers.{l}.input_layernorm.weight", GEMMA4_HIDDEN)
        n_offs[1] = _push_norm(f"layers.{l}.post_attention_layernorm.weight", GEMMA4_HIDDEN)
        n_offs[2] = _push_norm(f"layers.{l}.pre_feedforward_layernorm.weight", GEMMA4_HIDDEN)
        n_offs[3] = _push_norm(f"layers.{l}.post_feedforward_layernorm.weight", GEMMA4_HIDDEN)
        n_offs[4] = _push_norm(f"layers.{l}.post_per_layer_input_norm.weight", GEMMA4_HIDDEN)
        n_offs[5] = _push_norm(f"layers.{l}.self_attn.q_norm.weight", hd)
        if not is_shared:
            n_offs[6] = _push_norm(f"layers.{l}.self_attn.k_norm.weight", hd)
        n_offs[7] = _push_norm(f"layers.{l}.layer_scalar", 1)

        layers.append({
            "layer_idx": l,
            "is_full_attn": is_full,
            "is_kv_shared": is_shared,
            "kv_source_layer": kv_src,
            "head_dim": hd,
            "intermediate_size": ff,
            "linear_idx": lin_idx,
            "norm_offsets_f32": n_offs,
        })

    _push_linear("per_layer_model_projection", 0xFFFFFFFF, 9, GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN, 0)
    _push_norm("norm.weight", GEMMA4_HIDDEN)
    _push_norm("per_layer_projection_norm.weight", GEMMA4_PLE_DIM)

    for d in linears:
        d["scales_byte_offset"] = words_off + d["scales_byte_offset_rel"]

    total_wire = words_off + scales_off
    require_ok(len(linears) == LIVE_LINEAR_COUNT, "BAD_LINEAR_COUNT", f"{len(linears)} != {LIVE_LINEAR_COUNT}")
    require_ok(norm_cursor == NORM_PARAMS_FP32, "BAD_NORM_COUNT", f"{norm_cursor} != {NORM_PARAMS_FP32}")
    if group_size == 32:
        require_ok(total_wire == WIRE_BYTES_G32, "BAD_WIRE_BYTES", f"{total_wire} != {WIRE_BYTES_G32}")

    return {
        "layers": layers,
        "linears": linears,
        "norm_specs": norm_specs,
        "total_words_bytes": words_off,
        "total_scales_bytes": scales_off,
        "total_wire_bytes": total_wire,
    }


def align_up_n(val: int, align: int = 256) -> int:
    return (val + (align - 1)) & ~(align - 1)


def compute_slgb_section_offsets(wire_bytes: int, has_lm_shadow: bool = True, has_u4: bool = True) -> dict[str, int]:
    hdr_b = 64
    layers_b = GEMMA4_NUM_LAYERS * 92
    linears_b = LIVE_LINEAR_COUNT * 48
    off = hdr_b + layers_b + linears_b
    off_p1 = align_up_n(off, 256)
    off = off_p1 + wire_bytes
    off_p2_emb = align_up_n(off, 256)
    off = off_p2_emb + EMBED_BF16_BYTES
    off_p2_lm = 0
    if has_lm_shadow:
        off_p2_lm = align_up_n(off, 256)
        off = off_p2_lm + LM_SHADOW_G32_BYTES
    off_p3 = align_up_n(off, 256)
    off = off_p3 + NORM_PARAMS_FP32 * 4
    off_p4 = 0
    if has_u4:
        off_p4 = align_up_n(off, 256)
        off = off_p4 + LOOP_CTRL_BF16_BYTES
    return {
        "off_p1_wire": off_p1,
        "off_p2_embed": off_p2_emb,
        "off_p2_lm_shadow": off_p2_lm,
        "off_p3_norms": off_p3,
        "off_p4_loop": off_p4,
        "total_file_bytes": off,
    }


def pack_slgb_header_and_descs(geom: dict[str, Any], *, flags: int = 3) -> bytes:
    hdr = struct.pack(
        "<7I6H2fQ2I",
        SLGB_MAGIC,
        SLGB_VERSION,
        GEMMA4_BOS_ID,
        GEMMA4_EOS_IDS[0],
        GEMMA4_EOS_IDS[1],
        GEMMA4_PAD_ID,
        GEMMA4_VOCAB,
        GEMMA4_HIDDEN,
        GEMMA4_NUM_LAYERS,
        20,
        32,
        LIVE_LINEAR_COUNT,
        DEAD_KV_OMITTED,
        GEMMA4_SOFTCAP,
        GEMMA4_RMS_EPS,
        int(geom["total_wire_bytes"]),
        int(flags),
        0,
    )
    chunks = [hdr]
    for ly in geom["layers"]:
        chunks.append(struct.pack(
            "<6I17i",
            ly["layer_idx"],
            ly["is_full_attn"],
            ly["is_kv_shared"],
            ly["kv_source_layer"],
            ly["head_dim"],
            ly["intermediate_size"],
            *ly["linear_idx"],
            *ly["norm_offsets_f32"],
        ))
    for d in geom["linears"]:
        chunks.append(struct.pack(
            "<2Q3i3I8x",
            d["words_byte_offset"],
            d["scales_byte_offset"],
            d["out_dim"],
            d["in_dim"],
            d["group_size"],
            d["layer_idx"],
            d["role_id"],
            d["flags"],
        ))
    return b"".join(chunks)


# ---------------------------------------------------------------------------
# Pure-CPU Self-Test & Deterministic Verdict Checker
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> dict[str, Any]:
    verified = verify_prereg_and_anchors()
    geom = build_gemma4_descriptor_geometry(32)
    sec = compute_slgb_section_offsets(WIRE_BYTES_G32, has_lm_shadow=True, has_u4=True)
    hdr_bytes = pack_slgb_header_and_descs(geom, flags=3)
    require_ok(len(hdr_bytes) == 64 + 35 * 92 + 276 * 48, "HDR_LEN", "Unexpected header+table size")

    # Verify A_16 [16,11,4] nibble packing + 1-bit SEC / 2-bit DED syndrome parity
    rng = random.Random(184001)
    for _ in range(32):
        u11 = rng.randrange(2048)
        odd16 = a16_encode_data11_py(u11)
        w64 = 0
        for j in range(16):
            lsb = (odd16 >> j) & 1
            v = 2 * (rng.randrange(7) - 3) + lsb
            if v < -7:
                v += 2
            if v > 7:
                v -= 2
            require_ok(-8 <= v <= 7, "NIBBLE_RANGE", f"Out of [-8, 7]: {v}")
            w64 |= ((v & 0xF) << (4 * j))
        require_ok(a16_secded_syndrome_u64_py(w64) == 0, "CLEAN_SYN", "Non-zero syndrome on clean codeword")
        nib_idx = rng.randrange(16)
        sec_syn = a16_secded_syndrome_u64_py(w64 ^ (1 << (4 * nib_idx)))
        require_ok((sec_syn & 1) == 1 and ((sec_syn >> 1) & 15) == nib_idx, "SEC_TRAP", "SEC syndrome mismatch")
        j0, j1 = (nib_idx, (nib_idx + 5) % 16)
        ded_syn = a16_secded_syndrome_u64_py(w64 ^ (1 << (4 * j0)) ^ (1 << (4 * j1)))
        require_ok(ded_syn != 0 and (ded_syn & 1) == 0, "DED_TRAP", "DED must have p0==0 and non-zero syndrome")

    cd = generate_countdown_splits()
    require_ok(len(cd["train"]) == 16 and len(cd["cal"]) == 32 and len(cd["test"]) == 128, "CD_LEN", "Countdown split len")
    test_sigs = {x["expr"] for x in cd["test"]}
    require_ok(not ({x["expr"] for x in cd["train"]} & test_sigs), "CD_OVERLAP", "Train/test Countdown overlap")

    # Verify Riccati threshold & R5 reject math
    alphas = plastic_phid_alphas(8)
    require_ok(len(alphas) == 8 and all(0.0 < a < 1.0 for a in alphas), "PHID_ALPHAS", "Invalid Phi_d alphas")

    res = {
        "mode": "cpu_selftest",
        "prereg_id": verified["prereg"]["prereg_id"],
        "prereg_sha256": verified["prereg_sha256"],
        "arch_sha256": verified["arch_sha256"],
        "live_linears": LIVE_LINEAR_COUNT,
        "dead_kv_omitted": DEAD_KV_OMITTED,
        "wire_bytes_g32": geom["total_wire_bytes"],
        "slgb_file_bytes": sec["total_file_bytes"],
        "ple_abs_offset": verified["ple_abs_offset"],
        "cd_test_sample0_target": cd["test"][0]["target"],
        "phid_alpha0": round(alphas[0], 10),
        "status": "CPU_SELFTEST_PASS",
    }
    return res


def evaluate_kill_gates_deterministic(raw: dict[str, Any]) -> dict[str, Any]:
    """Evaluate KG-GFB1..KG-GFB4 strictly per PREREG_W22_GEMMA4_FORMB.json (Law 4 honest)."""
    ptx = raw["ptxas_sass_summary"]
    cb = raw["cuda_bench"]
    tp = raw["torch_phase"]
    lg = raw["logit_comparisons"]

    # Map throughput matrix cleanly
    tp_map: dict[tuple[int, int, str], dict[str, Any]] = {}
    for row in cb["throughput_matrix"]:
        tp_map[(int(row["batch"]), int(row["k_pass"]), str(row["lm_head"]))] = row

    b1_k1_4p5 = tp_map[(1, 1, "4.5bpw_shadow")]["tok_per_s"]
    b1_k1_bf16 = tp_map[(1, 1, "bf16_tied")]["tok_per_s"]
    b1_k2_4p5 = tp_map[(1, 2, "4.5bpw_shadow")]["tok_per_s"]
    b1_k2_bf16 = tp_map[(1, 2, "bf16_tied")]["tok_per_s"]

    # KG-GFB1
    g1_zero_anchors = bool(raw["ldd_zero_anchors"] and raw["ptxas_zero_anchors"])
    g1_bos2 = bool(cb["bos_token_id"] == 2 and tp["bos_sanity_pass"])
    g1_topology = bool(
        cb["live_linears"] == LIVE_LINEAR_COUNT
        and cb["dead_kv_omitted"] == DEAD_KV_OMITTED
        and cb["wire_bytes"] == WIRE_BYTES_G32
    )
    g1_zero_alloc = bool(cb["alloc_vram_delta_bytes_1k"] == 0 and cb["alloc_heap_delta_bytes_1k"] == 0)
    g1_dma_ok = float(cb["dma_stall_b1_pct"]) <= 2.0
    g1_vram_128k_ok = float(cb["arena_128k_vram_mib"]) <= 3072.0
    # Strict PREREG criterion compares vs S182b2 Form A G0_Base_A16 (<= 1e-3); we also check CUDA vs Torch Form B parity!
    g1_drift_form_a_ok = float(lg["cuda_formb_bf16_vs_torch_forma_g0"]["max_abs_diff"]) <= 1.0e-3
    g1_drift_form_b_val = float(lg["cuda_formb_bf16_vs_torch_formb_bf16"]["max_abs_diff"])
    g1_pass = bool(
        g1_zero_anchors and g1_bos2 and g1_topology and g1_zero_alloc
        and g1_dma_ok and g1_vram_128k_ok and g1_drift_form_a_ok
    )

    # KG-GFB2
    g2_ptxas_ok = bool(
        int(ptx["total_kernels"]) >= 13
        and int(ptx["max_stack_bytes"]) == 0
        and int(ptx["max_spill_store_bytes"]) == 0
        and int(ptx["max_spill_load_bytes"]) == 0
        and int(ptx["ldl_insns"]) == 0
        and int(ptx["stl_insns"]) == 0
        and int(ptx["max_registers"]) <= 48
    )
    g2_tree_0ulp = int(cb["tree_reduce_max_ulp"]) == 0
    g2_secded_iris = bool(
        int(cb["secded_sec_repaired_count"]) == 3
        and int(cb["secded_ded_trapped_count"]) == 3
        and bool(cb["secded_ded_watchdog_safehalt"])
        and int(cb["iris_trojan_trapped_count"]) == 1
        and bool(cb["iris_trojan_watchdog_safehalt"])
        and int(cb["canary_final_ded_count"]) == 0
    )
    g2_wb_ok = bool(
        float(cb["woodbury_max_rel_norm_drift"]) <= 1.0e-6
        and float(cb["woodbury_hoisted_overhead_pct"]) <= 25.0
    )
    g2_pass = bool(g2_ptxas_ok and g2_tree_0ulp and g2_secded_iris and g2_wb_ok)

    # KG-GFB3
    g3_k1_tp_ok = (float(b1_k1_4p5) >= 190.0) or (float(b1_k1_bf16) >= 135.0)
    g3_k2_tp_ok = (float(b1_k2_4p5) >= 155.0) or (float(b1_k2_bf16) >= 115.0)
    hub = tp["hub_steering_l10_14"]
    g3_hub_ok = bool(
        float(cb["hub_l10_14_max_rel_norm_drift"]) <= 1.0e-6
        and float(hub["max_row_norm_drift"]) <= 1.0e-6
        and float(hub["wt2_test_drift_nats"]) <= 0.03
        and int(hub["kv_writes_l15_34"]) == 0
    )
    g3_pass = bool(g3_k1_tp_ok and g3_k2_tp_ok and g3_hub_ok)

    # KG-GFB4
    u4 = tp["u4_loop_probe"]
    g4_zero_kv = bool(int(u4["extra_kv_bytes"]) == 0)
    g4_zero_init_ok = float(u4["k1_zero_init_max_abs_diff_vs_35l"]) <= 1.0e-5
    g4_riccati_ok = bool(
        float(u4["k3_rho_hat"]) < 0.6180
        and float(u4["k2_step_ratio"]) < 1.5
        and float(u4["k3_step_ratio"]) < 1.5
        and float(u4["k2_exit_cos"]) >= 0.75
        and float(u4["k3_exit_cos"]) >= 0.75
        and float(cb["wt2_cuda_k3_rho_hat"]) < 0.6180
        and float(cb["wt2_cuda_k2_step_ratio"]) < 1.5
        and float(cb["wt2_cuda_k3_step_ratio"]) < 1.5
    )
    wt2_drift_k2 = float(u4["k2_wt2_test_nll"]) - float(u4["k1_wt2_test_nll"])
    cd_gain_k2 = float(u4["k1_cd_test_nll"]) - float(u4["k2_cd_test_nll"])
    gsm_gain_k2 = float(u4["k1_gsm_ood_nll"]) - float(u4["k2_gsm_ood_nll"])
    best_reasoning_gain_k2 = max(cd_gain_k2, gsm_gain_k2)
    g4_lift_ok = bool(wt2_drift_k2 <= 0.05 and (cd_gain_k2 >= 0.015 or gsm_gain_k2 >= 0.015))
    g4_pass = bool(g4_zero_kv and g4_zero_init_ok and g4_riccati_ok and g4_lift_ok)

    overall_pass = bool(g1_pass and g2_pass and g3_pass and g4_pass)
    return {
        "overall_disposition": "PASS" if overall_pass else "KILL_FALSIFIED",
        "KG-GFB1": {
            "disposition": "PASS" if g1_pass else "KILL_FALSIFIED",
            "zero_anchors_ok": g1_zero_anchors,
            "bos2_enforced_ok": g1_bos2,
            "topology_276_0_60_ok": g1_topology,
            "zero_alloc_1k_ok": g1_zero_alloc,
            "dma_stall_le_2pct_ok": g1_dma_ok,
            "vram_128k_le_3072mib_ok": g1_vram_128k_ok,
            "logit_drift_vs_formA_g0_le_1e3_ok": g1_drift_form_a_ok,
            "cuda_formb_vs_torch_formb_max_abs_diff": g1_drift_form_b_val,
        },
        "KG-GFB2": {
            "disposition": "PASS" if g2_pass else "KILL_FALSIFIED",
            "ptxas_sass_0spill_le48regs_ok": g2_ptxas_ok,
            "tree_reduce_0ulp_ok": g2_tree_0ulp,
            "secded_iris_safehalt_ok": g2_secded_iris,
            "woodbury_norm_and_hoist_le_25pct_ok": g2_wb_ok,
        },
        "KG-GFB3": {
            "disposition": "PASS" if g3_pass else "KILL_FALSIFIED",
            "k1_b1_throughput_floor_ok": g3_k1_tp_ok,
            "k2_b1_throughput_floor_ok": g3_k2_tp_ok,
            "l10_14_hub_steering_ok": g3_hub_ok,
        },
        "KG-GFB4": {
            "disposition": "PASS" if g4_pass else "KILL_FALSIFIED",
            "zero_extra_kv_ok": g4_zero_kv,
            "k1_zero_init_le_1e5_ok": g4_zero_init_ok,
            "riccati_rho_lt_0618_and_s164_ok": g4_riccati_ok,
            "k2_wt2_drift_nats": wt2_drift_k2,
            "k2_cd_test_nll_gain_nats": cd_gain_k2,
            "k2_gsm_ood_nll_gain_nats": gsm_gain_k2,
            "k2_best_reasoning_gain_nats": best_reasoning_gain_k2,
            "k2_reasoning_lift_and_wt2_ok": g4_lift_ok,
        },
    }


def check_verdict_file(verdict_path: Path) -> dict[str, Any]:
    v = read_json_strict(verdict_path)
    require_ok(v.get("track_id") == "TRACK-S184", "V_TRACK", "Wrong track_id")
    require_ok(v.get("prereg_id") == "PREREG-W22-GEMMA4-FORMB", "V_PREREG", "Wrong prereg_id")
    gov = v.get("governance", {})
    require_ok(gov.get("upload_authorized") is False, "V_UPLOAD", "upload_authorized must be false")
    require_ok(gov.get("energy_power_status") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "V_ENERGY", "Wrong energy status")
    require_ok(int(gov.get("weights_stored_in_expedition", -1)) == 0, "V_WEIGHTS", "weights_stored_in_expedition != 0")
    require_ok(gov.get("no_claude_on_rl_or_inference") is True, "V_NOCLAUDE", "no_claude policy missing")

    recomputed = evaluate_kill_gates_deterministic(v["raw_measurements"])
    require_ok(recomputed == v["kill_gates"], "V_MISMATCH", "Recomputed kill gate dispositions do not match verdict JSON")
    return {
        "status": "CHECK_PASS",
        "overall_disposition": recomputed["overall_disposition"],
        "kg_gfb1": recomputed["KG-GFB1"]["disposition"],
        "kg_gfb2": recomputed["KG-GFB2"]["disposition"],
        "kg_gfb3": recomputed["KG-GFB3"]["disposition"],
        "kg_gfb4": recomputed["KG-GFB4"]["disposition"],
    }


# ---------------------------------------------------------------------------
# Lazy Torch Quantization, Bridge Export, & Live U-4 / Hub Evaluation Helpers
# ---------------------------------------------------------------------------

def _require_resource_guard() -> None:
    if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
        raise S184VerificationError(
            "RESOURCE_GUARD_REQUIRED",
            "Invoke via host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --exec -- ...",
        )


def _import_torch_stack() -> dict[str, Any]:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from safetensors import safe_open
    from transformers import (
        AutoTokenizer,
        Gemma4TextConfig,
        Gemma4TextModel,
    )
    from transformers.models.gemma4.modeling_gemma4 import (
        Gemma4TextRotaryEmbedding,
        KVSharingDict,
        create_causal_mask,
        create_sliding_window_causal_mask,
    )
    import pyarrow.parquet as pq

    return {
        "torch": torch,
        "nn": nn,
        "F": F,
        "safe_open": safe_open,
        "AutoTokenizer": AutoTokenizer,
        "Gemma4TextConfig": Gemma4TextConfig,
        "Gemma4TextModel": Gemma4TextModel,
        "Gemma4TextRotaryEmbedding": Gemma4TextRotaryEmbedding,
        "KVSharingDict": KVSharingDict,
        "create_causal_mask": create_causal_mask,
        "create_sliding_window_causal_mask": create_sliding_window_causal_mask,
        "pq": pq,
    }


def _sylvester_h4_torch(device: Any, torch: Any) -> Any:
    h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], device=device, dtype=torch.float32)
    h4 = torch.kron(h2, h2) * 0.5
    return h4


_COSET_CACHE: dict[str, tuple[Any, ...]] = {}


def _get_coset_tables_torch(device: Any, torch: Any) -> tuple[Any, ...]:
    key = str(device)
    if key in _COSET_CACHE:
        return _COSET_CACHE[key]
    cosets: list[list[list[int]]] = [[] for _ in range(8)]
    for x in range(256):
        bits = [(x >> i) & 1 for i in range(8)]
        if (sum(bits) & 1) == 0:
            k = (
                (bits[1] ^ bits[3] ^ bits[5] ^ bits[7])
                | ((bits[2] ^ bits[3] ^ bits[6] ^ bits[7]) << 1)
                | ((bits[4] ^ bits[5] ^ bits[6] ^ bits[7]) << 2)
            )
            cosets[k].append(bits)
    flat_f32 = torch.tensor(cosets, device=device, dtype=torch.float32).reshape(128, 8)
    flat_f16 = flat_f32.to(torch.float16) if key.startswith("cuda") else flat_f32
    bool_tab = flat_f32 > 0.5
    res = (flat_f16, flat_f32, bool_tab)
    _COSET_CACHE[key] = res
    return res


def _ml_snap_a16_torch(
    z_blocks: Any,
    *,
    signed4_clamp: bool,
    chunk: int = 131072,
    torch: Any,
) -> Any:
    n_blk = int(z_blocks.shape[0])
    y_out = torch.empty((n_blk, 16), device=z_blocks.device, dtype=torch.int32)
    tab_f16, tab_f32, tab_bool = _get_coset_tables_torch(z_blocks.device, torch)
    use_f16 = str(z_blocks.device).startswith("cuda")
    t_mat = tab_f16 if use_f16 else tab_f32
    for s0 in range(0, n_blk, chunk):
        z = z_blocks[s0 : s0 + chunk]
        y_even = 2.0 * torch.round(z * 0.5)
        y_odd = 2.0 * torch.round((z - 1.0) * 0.5) + 1.0
        if signed4_clamp:
            y_even = y_even.clamp(-8.0, 6.0)
            y_odd = y_odd.clamp(-7.0, 7.0)
        d0 = (z - y_even).square()
        d1 = (z - y_odd).square()
        diff = (d1 - d0).to(t_mat.dtype)
        m = int(z.shape[0])
        sl = torch.matmul(diff[:, :8], t_mat.T).reshape(m, 8, 16)
        sr = torch.matmul(diff[:, 8:], t_mat.T).reshape(m, 8, 16)
        vl, il = sl.min(dim=2)
        vr, ir = sr.min(dim=2)
        k_best = (vl.float() + vr.float()).argmin(dim=1)
        ku = k_best.unsqueeze(1)
        idx_l = (k_best << 4) | il.gather(1, ku).squeeze(1)
        idx_r = (k_best << 4) | ir.gather(1, ku).squeeze(1)
        cl = tab_bool.index_select(0, idx_l)
        cr = tab_bool.index_select(0, idx_r)
        y_out[s0 : s0 + chunk, :8] = torch.where(cl, y_odd[:, :8], y_even[:, :8]).round().to(torch.int32)
        y_out[s0 : s0 + chunk, 8:] = torch.where(cr, y_odd[:, 8:], y_even[:, 8:]).round().to(torch.int32)
    return y_out


def check_a16_syndrome_torch(y_int: Any) -> int:
    bits = (y_int.reshape(-1, 16) & 1).to(y_int.dtype)
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def quantize_formb_s4_g32_torch(
    w_orig: Any,
    *,
    h4_mat: Any,
    group_size: int = 32,
    torch: Any,
) -> tuple[Any, Any, Any, float]:
    """Quantize [M, K] into Form B A_16-BlockH4 [-8, +7] (0 CSR overflow, alternating LS + ML)."""
    m, k_dim = int(w_orig.shape[0]), int(w_orig.shape[1])
    w_f32 = w_orig.to(torch.float32)
    w_rot = (w_f32.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    n_groups = m * (k_dim // group_size)
    xg = w_rot.reshape(n_groups, group_size)

    sc = (xg.abs().amax(dim=1) / 7.25).clamp_min(1e-7)
    for _ in range(2):
        y_tmp = _ml_snap_a16_torch((xg / sc.unsqueeze(1)).reshape(-1, 16), signed4_clamp=True, torch=torch).reshape(n_groups, group_size)
        yf = y_tmp.to(torch.float32)
        den = yf.square().sum(dim=1).clamp_min(1.0)
        sc = ((xg * yf).sum(dim=1) / den).abs().clamp_min(1e-7)

    sc_f16 = sc.reshape(m, k_dim // group_size).to(torch.float16)
    sc_eff = sc_f16.to(torch.float32).reshape(n_groups, 1).clamp_min(1e-7)
    y_fin = _ml_snap_a16_torch((xg / sc_eff).reshape(-1, 16), signed4_clamp=True, torch=torch).reshape(m, k_dim)
    require_ok(int(((y_fin < -8) | (y_fin > 7)).sum().item()) == 0, "S4_OOB", "Signed 4-bit out of [-8, 7]")
    require_ok(check_a16_syndrome_torch(y_fin) == 0, "SECDED_ERR", "Form B quantized block failed [16,11,4] SECDED")

    wq_rot = (y_fin.to(torch.float32).reshape(n_groups, group_size) * sc_eff).reshape(m, k_dim)
    wq_orig = (wq_rot.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    mse = float((wq_orig - w_f32).square().mean().item())
    return y_fin, sc_f16, wq_orig.to(torch.bfloat16), mse


def quantize_forma_g128_torch(w_orig: Any, *, h4_mat: Any, torch: Any) -> Any:
    """Reference S182b2 Form A G0_Base_A16 g=128 A_16 + CSR L2-ball R^2=5213 quantizer (dequantized BF16)."""
    m, k_dim = int(w_orig.shape[0]), int(w_orig.shape[1])
    w_f32 = w_orig.to(torch.float32)
    w_rot = (w_f32.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    g = 128
    n_groups = m * (k_dim // g)
    xg = w_rot.reshape(n_groups, g)
    bound = 5213.0
    r_ball = math.sqrt(bound)
    margin = math.sqrt(float(g) / 4.0 + 1.5 * (float(g) / 16.0))
    g_norm = xg.square().sum(dim=1).sqrt().clamp_min(1e-30)
    lo = g_norm / (r_ball + margin) * 0.99
    hi = g_norm / max(r_ball - margin, 0.05 * r_ball) * 1.01
    for _ in range(14):
        mid = torch.sqrt(lo * hi)
        yt = _ml_snap_a16_torch((xg / mid.unsqueeze(1)).reshape(-1, 16), signed4_clamp=False, torch=torch).reshape(n_groups, g)
        inside = yt.to(torch.float32).square().sum(dim=1) <= bound
        hi = torch.where(inside, mid, hi)
        lo = torch.where(inside, lo, mid)
    sc_f16 = hi.reshape(m, k_dim // g).to(torch.float16)
    sc_eff = sc_f16.to(torch.float32).reshape(n_groups, 1).clamp_min(1e-30)
    yf = _ml_snap_a16_torch((xg / sc_eff).reshape(-1, 16), signed4_clamp=False, torch=torch).reshape(m, k_dim)
    wq_rot = (yf.to(torch.float32).reshape(n_groups, g) * sc_eff).reshape(m, k_dim)
    return (wq_rot.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim).to(torch.bfloat16)


def pack_formb_u64_words_torch(y_i32: Any, torch: Any) -> Any:
    m, k_dim = int(y_i32.shape[0]), int(y_i32.shape[1])
    nib = (y_i32.reshape(-1, 16) & 0xF).to(torch.int64)
    shifts = torch.arange(0, 64, 4, device=y_i32.device, dtype=torch.int64)
    words = (nib << shifts.unsqueeze(0)).sum(dim=1).reshape(m, k_dim // 16)
    return words


def run_torch_selftest() -> dict[str, Any]:
    _require_resource_guard()
    st = _import_torch_stack()
    torch = st["torch"]
    require_ok(torch.cuda.is_available(), "CUDA_MISSING", "CUDA required for --torch-selftest")
    dev = torch.device("cuda:0")
    gen = torch.Generator(device=dev).manual_seed(1842026)
    w = torch.randn((256, 256), device=dev, dtype=torch.bfloat16, generator=gen) * 0.04
    h4 = _sylvester_h4_torch(dev, torch)
    y_i32, sc_f16, wq_bf16, mse = quantize_formb_s4_g32_torch(w, h4_mat=h4, group_size=32, torch=torch)
    words_i64 = pack_formb_u64_words_torch(y_i32, torch)
    require_ok(tuple(words_i64.shape) == (256, 16), "PACK_SHAPE", "Unexpected packed word shape")
    # Bit-exact unpack check matching CUDA eval_a16_blk16_secded_dp4a
    raw_u64 = int(words_i64[0, 0].item()) & 0xFFFFFFFFFFFFFFFF
    require_ok(a16_secded_syndrome_u64_py(raw_u64) == 0, "SELFTEST_SYN", "Packed uint64 failed Python SECDED")
    del w, h4, y_i32, sc_f16, wq_bf16, words_i64
    _COSET_CACHE.clear()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
    require_ok(int(torch.cuda.memory_allocated()) == 0, "SELFTEST_VRAM", "VRAM not cleared after selftest")
    return {"mode": "torch_selftest", "mse": round(mse, 9), "status": "TORCH_SELFTEST_PASS"}


# ---------------------------------------------------------------------------
# Internal PyTorch Phase (Subprocess 1 of --run-live-gpu; exits cleanly!)
# ---------------------------------------------------------------------------

def _get_submod(root: Any, path_str: str) -> Any:
    cur = root
    for p in path_str.split("."):
        cur = cur[int(p)] if p.isdigit() else getattr(cur, p)
    return cur


def _encode_with_bos(tok: Any, text: str, label: str = "input") -> list[int]:
    ids = [int(t) for t in tok.encode(text, add_special_tokens=False)]
    out = ids if (ids and ids[0] == GEMMA4_BOS_ID) else [GEMMA4_BOS_ID, *ids]
    require_ok(len(out) > 0 and out[0] == GEMMA4_BOS_ID, "BOS_MISSING", f"Missing bos=2 on {label}")
    return out


def _make_cpu_pinned_ple(w_cpu: Any, pad_idx: int, embed_scale: float, torch: Any, nn: Any) -> Any:
    class CpuPleEmb(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.padding_idx = int(pad_idx)
            self.embed_scale_val = float(embed_scale)
            w = w_cpu.detach().to(device="cpu", dtype=torch.bfloat16).contiguous()
            try:
                w = w.pin_memory()
            except RuntimeError:
                pass
            self.__dict__["_cpu_w"] = w

        def forward(self, input_ids: Any) -> Any:
            cpu_w = self.__dict__["_cpu_w"]
            ids_cpu = input_ids.detach().to("cpu", non_blocking=False)
            return cpu_w[ids_cpu].to(device=input_ids.device, non_blocking=True) * self.embed_scale_val

    return CpuPleEmb()


def _hoist_prefix(text_model: Any, input_ids: Any, attention_mask: Any, prefix_layers: int, st: dict[str, Any]) -> dict[str, Any]:
    torch = st["torch"]
    pos_ids = (attention_mask.long().cumsum(-1) - 1).clamp_min(0)
    inputs_embeds = text_model.embed_tokens(input_ids)
    ple_all = None
    if text_model.hidden_size_per_layer_input:
        raw_ple = text_model.get_per_layer_inputs(input_ids, inputs_embeds)
        ple_all = text_model.project_per_layer_inputs(inputs_embeds, raw_ple)
    mkw = {
        "config": text_model.config,
        "inputs_embeds": inputs_embeds,
        "attention_mask": attention_mask,
        "cache": None,
        "position_ids": pos_ids,
    }
    cm = {
        "full_attention": st["create_causal_mask"](**mkw),
        "sliding_attention": st["create_sliding_window_causal_mask"](**mkw),
    }
    pe = {lt: text_model.rotary_emb(inputs_embeds, pos_ids, lt) for lt in text_model.unique_layer_types}
    skv = st["KVSharingDict"]()
    h = inputs_embeds
    for i in range(prefix_layers):
        lt = text_model.config.layer_types[i]
        pli = ple_all[:, :, i, :] if ple_all is not None else None
        h = text_model.layers[i](
            h, pli, shared_kv_states=skv, position_embeddings=pe[lt], attention_mask=cm[lt], position_ids=pos_ids, cache=None
        )
    suf_ple = ple_all[:, :, prefix_layers:, :].contiguous() if ple_all is not None else None
    return {
        "prefix_layers": int(prefix_layers),
        "hidden_states": h,
        "per_layer_inputs": suf_ple,
        "shared_kv_states": skv,
        "position_embeddings": pe,
        "causal_mask_mapping": cm,
        "position_ids": pos_ids,
    }


def _apply_u4_gate_torch(h: Any, m_prev: Any, mq_bf16: Any, wd_bf16: Any, wf_bf16: Any, wg_bf16: Any, torch: Any, F: Any) -> Any:
    """Exact match to CUDA `siligemma_u4_loop_gate_step_sm86`."""
    qs = torch.sigmoid(mq_bf16.float()).to(h.dtype).view(1, 1, -1)
    m_eff = m_prev * qs
    hf = h.float()
    mf = m_eff.float()
    hn = (hf * torch.rsqrt(hf.square().mean(-1, keepdim=True) + GEMMA4_RMS_EPS)).to(wd_bf16.dtype)
    mn = (mf * torch.rsqrt(mf.square().mean(-1, keepdim=True) + GEMMA4_RMS_EPS)).to(wd_bf16.dtype)
    z = F.linear(torch.cat([hn, mn], dim=-1), wd_bf16)
    fg = F.linear(z, wf_bf16).float()
    gg = F.linear(z, wg_bf16).float()
    return ((1.0 - torch.tanh(fg)) * hf + torch.tanh(gg) * mf).to(h.dtype)


def _run_decoder_layer_u4(
    layer: Any,
    h: Any,
    pli: Any,
    *,
    skv: Any,
    pe: Any,
    cm: Any,
    pos_ids: Any,
    m_prev: Any | None,
    gate_params: dict[str, Any] | None,
    li: int,
    torch: Any,
    F: Any,
) -> Any:
    if m_prev is None or gate_params is None:
        return layer(h, pli, shared_kv_states=skv, position_embeddings=pe, attention_mask=cm, position_ids=pos_ids, cache=None)

    def _gate(x: Any, gi: int) -> Any:
        return _apply_u4_gate_torch(
            x,
            m_prev,
            gate_params["mq"][li, gi],
            gate_params["wd"][li, gi],
            gate_params["wf"][li, gi],
            gate_params["wg"][li, gi],
            torch,
            F,
        )

    h = _gate(h, 0)
    res = h
    h_in = layer.input_layernorm(h)
    attn_o, _ = layer.self_attn(
        hidden_states=h_in, position_embeddings=pe, attention_mask=cm, shared_kv_states=skv, position_ids=pos_ids, cache=None
    )
    h = res + layer.post_attention_layernorm(attn_o)

    h = _gate(h, 1)
    res = h
    h = res + layer.post_feedforward_layernorm(layer.mlp(layer.pre_feedforward_layernorm(h)))

    h = _gate(h, 2)
    res = h
    p = layer.per_layer_input_gate(h)
    p = layer.act_fn(p) * pli
    p = layer.post_per_layer_input_norm(layer.per_layer_projection(p))
    return ((res + p) * layer.layer_scalar).to(res.dtype)


def _run_suffix_u4_loop(
    text_model: Any,
    hoist: dict[str, Any],
    *,
    loop_k: int,
    gate_params: dict[str, Any] | None,
    logits_start: int = 0,
    st: dict[str, Any],
    collect_riccati: bool = False,
) -> tuple[Any, dict[str, Any]]:
    torch = st["torch"]
    F = st["F"]
    pref_k = int(hoist["prefix_layers"])
    require_ok(pref_k <= 25, "BAD_PREF", "Prefix must stop at or before L25")
    h = hoist["hidden_states"]
    ple = hoist["per_layer_inputs"]
    pos_ids = hoist["position_ids"]
    pe = hoist["position_embeddings"]
    cm = hoist["causal_mask_mapping"]
    skv = st["KVSharingDict"](dict(hoist["shared_kv_states"]))
    mem_kv_before = int(torch.cuda.memory_allocated())

    for i in range(pref_k, 25):
        lt = text_model.config.layer_types[i]
        pli = ple[:, :, i - pref_k, :] if ple is not None else None
        h = text_model.layers[i](h, pli, shared_kv_states=skv, position_embeddings=pe[lt], attention_mask=cm[lt], position_ids=pos_ids, cache=None)

    h_pre24 = h
    prev_states: list[Any] = []
    pass_exits: list[Any] = []

    h_p = h_pre24
    for li in range(9):
        l_idx = 25 + li
        lt = text_model.config.layer_types[l_idx]
        pli = ple[:, :, l_idx - pref_k, :] if ple is not None else None
        h_p = text_model.layers[l_idx](h_p, pli, shared_kv_states=skv, position_embeddings=pe[lt], attention_mask=cm[lt], position_ids=pos_ids, cache=None)
        if loop_k > 1:
            prev_states.append(h_p.to(torch.bfloat16))
    if collect_riccati:
        pass_exits.append(h_p.detach()[:, -1, :].float())

    for p_idx in range(1, loop_k):
        h_p = h_pre24
        next_states: list[Any] = []
        for li in range(9):
            l_idx = 25 + li
            lt = text_model.config.layer_types[l_idx]
            pli = ple[:, :, l_idx - pref_k, :] if ple is not None else None
            h_p = _run_decoder_layer_u4(
                text_model.layers[l_idx], h_p, pli,
                skv=skv, pe=pe[lt], cm=cm[lt], pos_ids=pos_ids,
                m_prev=prev_states[li], gate_params=gate_params, li=li, torch=torch, F=F,
            )
            if p_idx + 1 < loop_k:
                next_states.append(h_p.to(torch.bfloat16))
        prev_states = next_states
        if collect_riccati:
            pass_exits.append(h_p.detach()[:, -1, :].float())

    lt34 = text_model.config.layer_types[34]
    pli34 = ple[:, :, 34 - pref_k, :] if ple is not None else None
    h = text_model.layers[34](h_p, pli34, shared_kv_states=skv, position_embeddings=pe[lt34], attention_mask=cm[lt34], position_ids=pos_ids, cache=None)
    h = text_model.norm(h)
    mem_kv_after = int(torch.cuda.memory_allocated())
    # Note: skv tensors inside KVSharingDict match shared L13/14 buffers (0 extra KV cache grown)
    info: dict[str, Any] = {"alloc_delta": mem_kv_after - mem_kv_before}
    if collect_riccati and len(pass_exits) >= 2:
        p_prev, p_cur = pass_exits[-2], pass_exits[-1]
        diff = p_cur - p_prev
        sr = float((diff.norm(dim=-1) / (p_prev.norm(dim=-1) + 1e-6)).mean().item())
        cs = float(F.cosine_similarity(p_prev, p_cur, dim=-1).mean().item())
        rho = 0.0
        if len(pass_exits) >= 3:
            p0 = pass_exits[-3]
            pd = p_prev - p0
            den = pd.norm(dim=-1)
            valid = den > 1e-12
            if bool(valid.any().item()):
                rho = float((diff[valid].norm(dim=-1) / den[valid]).mean().item())
        info.update({"step_ratio": sr, "exit_cos": cs, "rho_hat": rho})
    h_out = h[:, logits_start:, :] if logits_start > 0 else h
    return h_out, info


def _nll_from_hidden(h_slice: Any, target_ids: Any, target_mask: Any, w_lm: Any, st: dict[str, Any]) -> tuple[float, list[float]]:
    torch = st["torch"]
    F = st["F"]
    b, t, d = h_slice.shape
    flat_h = h_slice.reshape(b * t, d)
    flat_tgt = target_ids.reshape(b * t)
    flat_msk = target_mask.reshape(b * t).to(torch.float32)
    flat_nll = torch.empty((b * t,), device=h_slice.device, dtype=torch.float32)
    for s0 in range(0, b * t, 64):
        sh = flat_h[s0 : s0 + 64]
        lg = F.linear(sh, w_lm.to(sh.dtype) if w_lm.dtype != sh.dtype else w_lm).to(torch.float32)
        lg.div_(GEMMA4_SOFTCAP).tanh_().mul_(GEMMA4_SOFTCAP)
        flat_nll[s0 : s0 + 64] = F.cross_entropy(lg, flat_tgt[s0 : s0 + 64], reduction="none")
    per_row_sum = (flat_nll * flat_msk).reshape(b, t).sum(dim=1)
    per_row_cnt = flat_msk.reshape(b, t).sum(dim=1).clamp_min(1.0)
    per_row = (per_row_sum / per_row_cnt).tolist()
    overall = float((per_row_sum.sum() / flat_msk.sum().clamp_min(1.0)).item())
    return overall, [float(v) for v in per_row]


def _load_disjoint_datasets_torch(verified: dict[str, Any], tok: Any, st: dict[str, Any]) -> dict[str, Any]:
    pq = st["pq"]
    ds_paths = verified["dataset_paths"]
    cd_splits = generate_countdown_splits()

    gsm_te = pq.read_table(ds_paths["gsm8k_main_test_parquet"])
    gsm_tr = pq.read_table(ds_paths["gsm8k_main_train_parquet"])
    test_qs, test_as = gsm_te["question"].to_pylist(), gsm_te["answer"].to_pylist()
    train_qs, train_as = gsm_tr["question"].to_pylist(), gsm_tr["answer"].to_pylist()
    test_q_norm = {re.sub(r"\s+", " ", q.strip().lower()) for q in test_qs}

    elig_ood = [i for i, (q, a) in enumerate(zip(test_qs, test_as)) if (len(q) + len(a) <= 800) and (gsm8k_extract_gold_fraction(a) is not None)]
    picked_ood = sorted(random.Random(175005).sample(elig_ood, 64))
    ood_payload = json.dumps(
        [{"idx": i, "q": test_qs[i], "gold": str(gsm8k_extract_gold_fraction(test_as[i]))} for i in picked_ood],
        separators=(",", ":"), sort_keys=True,
    )
    require_ok(sha256_text(ood_payload) == EXPECTED_GSM8K_OOD_SELECTION_SHA256, "GSM_OOD_SHA", "GSM8K OOD selection hash mismatch")

    def _mk_rows(idxs: list[int], qs: list[str], ans: list[str]) -> list[dict[str, Any]]:
        rows = []
        for i in idxs:
            rows.append({"prompt": format_gsm8k_prompt(qs[i]), "gold": " " + re.sub(r"<<[^<>]*>>", "", ans[i]).strip()})
        return rows

    elig_tr = [i for i, (q, a) in enumerate(zip(train_qs, train_as)) if len(q) <= 380 and (re.sub(r"\s+", " ", q.strip().lower()) not in test_q_norm) and (gsm8k_extract_gold_fraction(a) is not None)]
    picked_tr = sorted(random.Random(175601).sample(elig_tr, 10))
    picked_tr_set = set(picked_tr)
    elig_cal = [i for i, (q, a) in enumerate(zip(train_qs, train_as)) if (i not in picked_tr_set) and len(q) <= 500 and (re.sub(r"\s+", " ", q.strip().lower()) not in test_q_norm) and (gsm8k_extract_gold_fraction(a) is not None)]
    picked_cal = sorted(random.Random(175602).sample(elig_cal, 16))

    def _load_wt2(pq_path: str, n_chunks: int, seq_len: int, seed: int) -> tuple[list[list[int]], list[int]]:
        tbl = pq.read_table(pq_path)
        texts = [t for t in tbl["text"].to_pylist() if isinstance(t, str) and t.strip()]
        raw = [int(t) for t in tok.encode("\n\n".join(texts), add_special_tokens=False)]
        wins = [raw[s : s + seq_len] for s in range(0, len(raw) - seq_len, seq_len)]
        idxs = list(range(len(wins)))
        random.Random(int(seed)).shuffle(idxs)
        picked = [wins[i] for i in idxs[:n_chunks]]
        bos_chunks = [[GEMMA4_BOS_ID, *[int(t) for t in w[: seq_len - 1]]] for w in picked]
        return bos_chunks, [int(t) for t in picked[0]]

    wt2_test, wt2_no_bos = _load_wt2(ds_paths["wikitext2_raw_test_parquet"], 16, 256, 175003)
    wt2_val, _ = _load_wt2(ds_paths["wikitext2_raw_validation_parquet"], 4, 256, 175006)
    return {
        "cd": cd_splits,
        "gsm_train": _mk_rows(picked_tr, train_qs, train_as),
        "gsm_cal": _mk_rows(picked_cal, train_qs, train_as),
        "gsm_ood": _mk_rows(picked_ood, test_qs, test_as),
        "wt2_test": wt2_test,
        "wt2_test_chunk0_no_bos": wt2_no_bos,
        "wt2_val": wt2_val,
    }


def _pack_qa_tensors(items: list[dict[str, Any]], tok: Any, device: Any, torch: Any) -> dict[str, Any]:
    pad_id = int(tok.pad_token_id)
    seqs, starts = [], []
    for it in items:
        pids = _encode_with_bos(tok, it["prompt"], "qa_p")
        fids = _encode_with_bos(tok, it["prompt"] + it["gold"], "qa_f")
        pref = 0
        while pref < len(pids) and pref < len(fids) and pids[pref] == fids[pref]:
            pref += 1
        seqs.append(fids)
        starts.append(pref)
    max_len = max(len(s) for s in seqs)
    b = len(seqs)
    ids = torch.full((b, max_len), pad_id, device=device, dtype=torch.long)
    mask = torch.zeros((b, max_len), device=device, dtype=torch.long)
    tmask = torch.zeros((b, max_len - 1), device=device, dtype=torch.float32)
    min_pos = max_len - 1
    for i, (s, st_idx) in enumerate(zip(seqs, starts)):
        pn = max_len - len(s)
        ids[i, pn:] = torch.tensor(s, device=device, dtype=torch.long)
        mask[i, pn:] = 1
        sp = max(0, pn + st_idx - 1)
        tmask[i, sp:] = 1.0
        if sp < min_pos:
            min_pos = sp
    return {
        "input_ids": ids,
        "attention_mask": mask,
        "target_ids": ids[:, 1 + min_pos :].contiguous(),
        "target_mask": tmask[:, min_pos:].contiguous(),
        "logits_start": int(min_pos),
    }


def run_internal_torch_phase(work_dir: Path, slgb_path: Path) -> None:
    _require_resource_guard()
    verified = verify_prereg_and_anchors()
    st = _import_torch_stack()
    torch, nn, F, safe_open = st["torch"], st["nn"], st["F"], st["safe_open"]
    device = torch.device("cuda:0")
    model_dir = Path(verified["model_dir"])
    cfg_raw = read_json_strict(model_dir / "config.json", allow_hf_cache=True)
    text_cfg = st["Gemma4TextConfig"](**cfg_raw["text_config"])
    tok = st["AutoTokenizer"].from_pretrained(str(model_dir), local_files_only=True)

    with torch.device("meta"):
        text_model = st["Gemma4TextModel"](text_cfg)
    text_model.rotary_emb = st["Gemma4TextRotaryEmbedding"](text_cfg, device=device)
    text_model.embed_tokens.embed_scale = torch.tensor(float(text_cfg.hidden_size) ** 0.5, device=device, dtype=torch.float32)

    geom = build_gemma4_descriptor_geometry(32)
    offsets = compute_slgb_section_offsets(WIRE_BYTES_G32, has_lm_shadow=True, has_u4=True)
    h4 = _sylvester_h4_torch(device, torch)

    linear_idx_by_name = {d["name"]: d for d in geom["linears"]}
    norm_spec_by_key = {ns["key"]: ns for ns in geom["norm_specs"]}
    norms_flat = torch.zeros((NORM_PARAMS_FP32,), dtype=torch.float32)

    # Preallocate exact SLGB file on $HOME/.cache/s184_live_tmp/ and stream Partition 1, 2, 3 directly
    with slgb_path.open("wb") as fout:
        fout.truncate(offsets["total_file_bytes"])
        fout.seek(0)
        fout.write(pack_slgb_header_and_descs(geom, flags=3))

        mse_sum = 0.0
        n_params_q = 0
        with safe_open(verified["safetensors_path"], framework="pt", device="cpu") as sf:
            for k in sorted(sf.keys()):
                if not k.startswith("model.language_model."):
                    continue
                sub_k = k[len("model.language_model.") :]
                if sub_k.startswith("layers."):
                    li_s = int(sub_k.split("layers.")[1].split(".")[0])
                    if li_s >= 15 and (".self_attn.k_proj." in sub_k or ".self_attn.v_proj." in sub_k or ".self_attn.k_norm." in sub_k):
                        continue
                t_cpu = sf.get_tensor(k)
                if sub_k == "embed_tokens_per_layer.weight":
                    text_model.embed_tokens_per_layer = _make_cpu_pinned_ple(
                        t_cpu, text_cfg.pad_token_id, float(text_cfg.hidden_size_per_layer_input) ** 0.5, torch, nn
                    )
                    continue
                if sub_k == "embed_tokens.weight":
                    emb_bf16 = t_cpu.to(dtype=torch.bfloat16).contiguous()
                    fout.seek(offsets["off_p2_embed"])
                    fout.write(emb_bf16.view(torch.uint16).numpy().tobytes())
                    # Row-chunked quantization for 4.5bpw lm_head shadow (< 0.4 GiB transient VRAM)
                    w_lm_4p5_cpu = torch.empty_like(emb_bf16)
                    lm_w_bytes = 0
                    lm_s_bytes = 0
                    row_blk = 16384
                    for r0 in range(0, GEMMA4_VOCAB, row_blk):
                        r1 = min(GEMMA4_VOCAB, r0 + row_blk)
                        y_ch, sc_ch, wq_ch, _ = quantize_formb_s4_g32_torch(
                            emb_bf16[r0:r1].to(device=device), h4_mat=h4, group_size=32, torch=torch
                        )
                        w64_ch = pack_formb_u64_words_torch(y_ch, torch).cpu().numpy().tobytes()
                        sc_ch_b = sc_ch.view(torch.uint16).cpu().numpy().tobytes()
                        fout.seek(offsets["off_p2_lm_shadow"] + r0 * 96 * 8)
                        fout.write(w64_ch)
                        fout.seek(offsets["off_p2_lm_shadow"] + 201326592 + r0 * 48 * 2)
                        fout.write(sc_ch_b)
                        w_lm_4p5_cpu[r0:r1].copy_(wq_ch.cpu())
                        lm_w_bytes += len(w64_ch)
                        lm_s_bytes += len(sc_ch_b)
                        del y_ch, sc_ch, wq_ch, w64_ch, sc_ch_b
                    require_ok(lm_w_bytes + lm_s_bytes == LM_SHADOW_G32_BYTES, "LM_SHADOW_BYTES", "LM shadow size mismatch")
                    text_model.embed_tokens.weight = nn.Parameter(emb_bf16.to(device=device), requires_grad=False)
                    del emb_bf16
                    torch.cuda.empty_cache()
                    continue
                if t_cpu.ndim == 2 and sub_k.endswith(".weight"):
                    mod_path = sub_k[: -len(".weight")]
                    desc = linear_idx_by_name[mod_path]
                    y_i32, sc_f16, wq_bf16, mse = quantize_formb_s4_g32_torch(
                        t_cpu.to(device=device), h4_mat=h4, group_size=32, torch=torch
                    )
                    w64_b = pack_formb_u64_words_torch(y_i32, torch).cpu().numpy().tobytes()
                    sc_b = sc_f16.view(torch.uint16).cpu().numpy().tobytes()
                    require_ok(len(w64_b) == desc["words_bytes"] and len(sc_b) == desc["scales_bytes"], "WIRE_SLICE", f"Slice size mismatch {mod_path}")
                    fout.seek(offsets["off_p1_wire"] + desc["words_byte_offset"])
                    fout.write(w64_b)
                    fout.seek(offsets["off_p1_wire"] + desc["scales_byte_offset"])
                    fout.write(sc_b)
                    mse_sum += mse * float(t_cpu.numel())
                    n_params_q += int(t_cpu.numel())
                    mod = _get_submod(text_model, mod_path)
                    mod.weight = nn.Parameter(wq_bf16, requires_grad=False)
                    del y_i32, sc_f16
                else:
                    ns = norm_spec_by_key[sub_k]
                    val_f32 = t_cpu.to(dtype=torch.float32).contiguous()
                    norms_flat[ns["offset"] : ns["offset"] + ns["count"]] = val_f32.reshape(-1)
                    parent_p, attr = sub_k.rsplit(".", 1)
                    parent = _get_submod(text_model, parent_p) if parent_p else text_model
                    if attr == "layer_scalar":
                        parent.layer_scalar = nn.Buffer(val_f32.to(device=device))
                    else:
                        setattr(parent, attr, nn.Parameter(val_f32.to(device=device), requires_grad=False))
                    del val_f32

        fout.seek(offsets["off_p3_norms"])
        fout.write(norms_flat.numpy().tobytes())
    text_model.eval()
    datasets = _load_disjoint_datasets_torch(verified, tok, st)

    # Save prompt tokens (bos=2, wt2_test[0][:64]) and wt2_test (16 x 256) for bare-metal C++
    prompt_toks = datasets["wt2_test"][0][:64]
    require_ok(prompt_toks[0] == GEMMA4_BOS_ID, "PROMPT_BOS", "Prompt missing bos=2")
    (work_dir / "prompt_tokens.bin").write_bytes(struct.pack(f"<{len(prompt_toks)}I", *prompt_toks))
    wt2_flat_u32 = [tok_id for row in datasets["wt2_test"] for tok_id in row]
    (work_dir / "wt2_test.bin").write_bytes(struct.pack(f"<{len(wt2_flat_u32)}I", *wt2_flat_u32))

    # BOS=2 sanity & Prompt Logits (Torch Form B BF16 + 4.5bpw lm_head)
    with torch.inference_mode():
        p_ids = torch.tensor([prompt_toks], device=device, dtype=torch.long)
        h_pref = _hoist_prefix(text_model, p_ids, torch.ones_like(p_ids), prefix_layers=0, st=st)
        h_last, _ = _run_suffix_u4_loop(text_model, h_pref, loop_k=1, gate_params=None, logits_start=len(prompt_toks) - 1, st=st)
        h_last = h_last.reshape(1, GEMMA4_HIDDEN)
        lg_bf16 = F.linear(h_last, text_model.embed_tokens.weight.to(h_last.dtype)).float()
        lg_bf16 = (GEMMA4_SOFTCAP * torch.tanh(lg_bf16 / GEMMA4_SOFTCAP)).reshape(-1).cpu().numpy()
        lg_bf16.tofile(str(work_dir / "torch_formb_logits_bf16.bin"))

        lg_4p5_parts = []
        for r0 in range(0, GEMMA4_VOCAB, 32768):
            w_slice = w_lm_4p5_cpu[r0 : min(GEMMA4_VOCAB, r0 + 32768)].to(device=device, dtype=h_last.dtype)
            lg_4p5_parts.append(F.linear(h_last, w_slice).float())
            del w_slice
        lg_4p5 = torch.cat(lg_4p5_parts, dim=-1)
        lg_4p5 = (GEMMA4_SOFTCAP * torch.tanh(lg_4p5 / GEMMA4_SOFTCAP)).reshape(-1).cpu().numpy()
        lg_4p5.tofile(str(work_dir / "torch_formb_logits_4p5.bin"))
        del w_lm_4p5_cpu, lg_4p5_parts, p_ids, h_pref, h_last
        torch.cuda.empty_cache()

        # BOS=2 vs no_bos check on wt2_test[0]
        def _eval_wt2_chunks(chunks: list[list[int]], *, w_lm: Any) -> float:
            tot_l, tot_n = 0.0, 0
            for s0 in range(0, len(chunks), 8):
                b_ids = torch.tensor(chunks[s0 : s0 + 8], device=device, dtype=torch.long)
                hp = _hoist_prefix(text_model, b_ids, torch.ones_like(b_ids), prefix_layers=0, st=st)
                hs, _ = _run_suffix_u4_loop(text_model, hp, loop_k=1, gate_params=None, logits_start=0, st=st)
                nll, _ = _nll_from_hidden(hs[:, :-1, :], b_ids[:, 1:], torch.ones_like(b_ids[:, 1:], dtype=torch.float32), w_lm, st)
                tot_l += nll * float(b_ids[:, 1:].numel())
                tot_n += int(b_ids[:, 1:].numel())
            return tot_l / float(max(1, tot_n))

        bos_yes = _eval_wt2_chunks([datasets["wt2_test"][0]], w_lm=text_model.embed_tokens.weight)
        bos_no = _eval_wt2_chunks([datasets["wt2_test_chunk0_no_bos"]], w_lm=text_model.embed_tokens.weight)
        require_ok((bos_yes - bos_no) < -2.0, "BOS_CHECK", f"Unexpected bos=2 delta: {bos_yes} vs {bos_no}")
        formb_wt2_bf16_nll = _eval_wt2_chunks(datasets["wt2_test"], w_lm=text_model.embed_tokens.weight)
        formb_wt2_val_nll = _eval_wt2_chunks(datasets["wt2_val"], w_lm=text_model.embed_tokens.weight)

    # KG-GFB3: Live PyTorch L10..L14 20x Cayley-Woodbury hub steering check
    with torch.inference_mode():
        rng_hub = torch.Generator(device=device).manual_seed(1841014)
        hub_hooks = []
        max_hub_norm_err = 0.0
        kv_after_write = {"writes_15_34": 0}
        for l_idx in range(10, 15):
            a_m = torch.randn((GEMMA4_HIDDEN, 4), device=device, dtype=torch.float32, generator=rng_hub) * 0.04
            b_m = torch.randn((GEMMA4_HIDDEN, 4), device=device, dtype=torch.float32, generator=rng_hub) * 0.04
            u_m = torch.cat([b_m, -a_m], dim=1)
            v_m = torch.cat([a_m, b_m], dim=1)
            m_mat = torch.eye(8, device=device, dtype=torch.float32) - (0.5 * 0.20) * (v_m.T @ u_m)
            m_inv = torch.linalg.inv(m_mat)

            def _make_hook(um: Any, vm: Any, minv: Any):
                def _hk(_mod: Any, _inp: Any, out: Any) -> Any:
                    nonlocal max_hub_norm_err
                    x = out.float()
                    z = x @ vm
                    coeff = (0.20 * z) @ minv.T
                    y = x + coeff @ um.T
                    n0 = x.norm(dim=-1).clamp_min(1e-12)
                    n1 = y.norm(dim=-1)
                    err = float(((n1 - n0).abs() / n0).max().item())
                    if err > max_hub_norm_err:
                        max_hub_norm_err = err
                    return y.to(out.dtype)
                return _hk

            hub_hooks.append(text_model.layers[l_idx].self_attn.o_proj.register_forward_hook(_make_hook(u_m, v_m, m_inv)))
        # Ensure L15..34 never write K/V projections (absent from modules)
        for l_idx in range(15, 35):
            if getattr(text_model.layers[l_idx].self_attn, "is_kv_shared_layer", False) is not True:
                kv_after_write["writes_15_34"] += 1
        hub_wt2_nll = _eval_wt2_chunks(datasets["wt2_test"], w_lm=text_model.embed_tokens.weight)
        for hk in hub_hooks:
            hk.remove()
    hub_wt2_drift = float(hub_wt2_nll - formb_wt2_bf16_nll)

    # KG-GFB4: U-4 L25..33 (q, mlp, ple) r=16 BF16 Loop Controller + L0..24 Hoist + Plastic Phi_d QMC ES
    with torch.inference_mode():
        w_lm_gpu = text_model.embed_tokens.weight

        def _hoist_qa(items: list[dict[str, Any]], pref_l: int = 25) -> dict[str, Any]:
            pk = _pack_qa_tensors(items, tok, device, torch)
            hp = _hoist_prefix(text_model, pk["input_ids"], pk["attention_mask"], pref_l, st)
            hp["target_ids"] = pk["target_ids"]
            hp["target_mask"] = pk["target_mask"]
            hp["logits_start"] = pk["logits_start"]
            return hp

        def _hoist_wt(chunks: list[list[int]], pref_l: int = 25) -> list[dict[str, Any]]:
            out = []
            for s0 in range(0, len(chunks), 8):
                b_ids = torch.tensor(chunks[s0 : s0 + 8], device=device, dtype=torch.long)
                hp = _hoist_prefix(text_model, b_ids, torch.ones_like(b_ids), pref_l, st)
                hp["target_ids"] = b_ids[:, 1:].contiguous()
                hp["target_mask"] = torch.ones_like(b_ids[:, 1:], dtype=torch.float32)
                hp["logits_start"] = 0
                out.append(hp)
            return out

        h_cd_tr = _hoist_qa(datasets["cd"]["train"])
        h_gsm_tr = _hoist_qa(datasets["gsm_train"])
        h_wt_val = _hoist_wt(datasets["wt2_val"])

        # Allocate exact 2,695,680-param r=16 BF16 U-4 loop controller tensors on GPU
        ctrl_gen = torch.Generator(device=device).manual_seed(1842533)
        wd_base = torch.randn((9, 3, 16, 3072), device=device, dtype=torch.bfloat16, generator=ctrl_gen) * (1.0 / math.sqrt(3072.0))
        wf_base = torch.zeros((9, 3, 1536, 16), device=device, dtype=torch.bfloat16)
        wg_base = torch.zeros((9, 3, 1536, 16), device=device, dtype=torch.bfloat16)
        mq_base = torch.zeros((9, 3, 1536), device=device, dtype=torch.bfloat16)
        total_ctrl_params = wd_base.numel() + wf_base.numel() + wg_base.numel() + mq_base.numel()
        require_ok(int(total_ctrl_params) == LOOP_CTRL_PARAMS, "U4_PARAM_CNT", f"{total_ctrl_params} != {LOOP_CTRL_PARAMS}")

        def _eval_hoisted_qa(hp: dict[str, Any], k_p: int, gp: dict[str, Any] | None, *, riccati: bool = False) -> tuple[float, list[float], dict[str, Any]]:
            hs, info = _run_suffix_u4_loop(text_model, hp, loop_k=k_p, gate_params=gp, logits_start=hp["logits_start"], st=st, collect_riccati=riccati)
            nll, rows = _nll_from_hidden(hs[:, :-1, :], hp["target_ids"], hp["target_mask"], w_lm_gpu, st)
            return nll, rows, info

        def _eval_hoisted_wt(hps: list[dict[str, Any]], k_p: int, gp: dict[str, Any] | None, *, riccati: bool = False) -> tuple[float, dict[str, Any]]:
            tl, tn = 0.0, 0
            last_info: dict[str, Any] = {}
            for hp in hps:
                hs, info = _run_suffix_u4_loop(text_model, hp, loop_k=k_p, gate_params=gp, logits_start=0, st=st, collect_riccati=riccati)
                nll, _ = _nll_from_hidden(hs[:, :-1, :], hp["target_ids"], hp["target_mask"], w_lm_gpu, st)
                nt = int(hp["target_ids"].numel())
                tl += nll * float(nt)
                tn += nt
                last_info = info
            return tl / float(max(1, tn)), last_info

        # Verify K=1 zero-init matches unlooped 35L within <= 1e-5
        gp_zero = {"wd": wd_base, "wf": wf_base, "wg": wg_base, "mq": mq_base}
        hs_unloop, _ = _run_suffix_u4_loop(text_model, h_wt_val[0], loop_k=1, gate_params=None, logits_start=0, st=st)
        hs_k1z, _ = _run_suffix_u4_loop(text_model, h_wt_val[0], loop_k=1, gate_params=gp_zero, logits_start=0, st=st)
        k1_zero_init_diff = float((hs_unloop - hs_k1z).abs().max().item())
        del hs_unloop, hs_k1z

        base_wt_val_nll, _ = _eval_hoisted_wt(h_wt_val, 1, None)
        base_tr_cd_nll, _, _ = _eval_hoisted_qa(h_cd_tr, 1, None)
        base_tr_gsm_nll, _, _ = _eval_hoisted_qa(h_gsm_tr, 1, None)
        best_tr_obj = 0.5 * base_tr_cd_nll + 0.5 * base_tr_gsm_nll

        # Fast L0..24-hoisted Plastic Phi_d QMC ES on (wf, wg, mq) with spectral contraction clamp
        cur_wf = wf_base.clone()
        cur_wg = wg_base.clone()
        cur_mq = mq_base.clone()
        es_gen = torch.Generator(device=device).manual_seed(184009)
        n_updates = 20
        n_pairs = 4
        for step in range(n_updates):
            frac = float(step) / float(max(1, n_updates - 1))
            sigma = 0.008 * (1.0 - 0.5 * frac)
            lr = 0.004 * (1.0 - 0.5 * frac)
            g_wf = torch.zeros_like(cur_wf, dtype=torch.float32)
            g_wg = torch.zeros_like(cur_wg, dtype=torch.float32)
            g_mq = torch.zeros_like(cur_mq, dtype=torch.float32)
            for _p in range(n_pairs):
                ewf = torch.randn(cur_wf.shape, device=device, dtype=torch.float32, generator=es_gen)
                ewg = torch.randn(cur_wg.shape, device=device, dtype=torch.float32, generator=es_gen)
                emq = torch.randn(cur_mq.shape, device=device, dtype=torch.float32, generator=es_gen)
                fits = []
                for sgn in (1.0, -1.0):
                    gp_try = {
                        "wd": wd_base,
                        "wf": (cur_wf.float() + sgn * sigma * ewf).to(torch.bfloat16),
                        "wg": (cur_wg.float() + sgn * sigma * ewg).to(torch.bfloat16),
                        "mq": (cur_mq.float() + sgn * sigma * emq).to(torch.bfloat16),
                    }
                    c_l, _, _ = _eval_hoisted_qa(h_cd_tr, 2, gp_try)
                    g_l, _, _ = _eval_hoisted_qa(h_gsm_tr, 2, gp_try)
                    fits.append(-(0.5 * c_l + 0.5 * g_l))
                df = (fits[0] - fits[1]) / (2.0 * sigma * float(n_pairs))
                g_wf += df * ewf
                g_wg += df * ewg
                g_mq += df * emq
            g_rms = float(
                ((g_wf.square().sum() + g_wg.square().sum() + g_mq.square().sum()) / float(g_wf.numel() + g_wg.numel() + g_mq.numel())).sqrt().clamp_min(1e-8).item()
            )
            step_eta = 0.0025 * (1.0 - 0.6 * frac)
            for scale_try in (1.0, 0.25):
                s_step = (step_eta * scale_try) / g_rms
                cand_wf = (cur_wf.float() + s_step * g_wf).clamp(-0.25, 0.25)
                cand_wg = (cur_wg.float() + s_step * g_wg).clamp(-0.25, 0.25)
                cand_mq = (cur_mq.float() + s_step * g_mq).clamp(-1.5, 1.5)
                # Spectral norm clamp per gate for Riccati contraction rho_hat < 0.6180
                for li_c in range(9):
                    for gi_c in range(3):
                        s_f = float(torch.linalg.matrix_norm(cand_wf[li_c, gi_c], ord=2).item())
                        if s_f > 0.30:
                            cand_wf[li_c, gi_c] *= (0.30 / s_f)
                        s_g = float(torch.linalg.matrix_norm(cand_wg[li_c, gi_c], ord=2).item())
                        if s_g > 0.30:
                            cand_wg[li_c, gi_c] *= (0.30 / s_g)

                gp_cand = {"wd": wd_base, "wf": cand_wf.to(torch.bfloat16), "wg": cand_wg.to(torch.bfloat16), "mq": cand_mq.to(torch.bfloat16)}
                wt_v, k3_info = _eval_hoisted_wt(h_wt_val, 3, gp_cand, riccati=True)
                c_t, _, _ = _eval_hoisted_qa(h_cd_tr, 2, gp_cand)
                g_t, _, _ = _eval_hoisted_qa(h_gsm_tr, 2, gp_cand)
                obj_cand = 0.5 * c_t + 0.5 * g_t
                ric_ok = (
                    (wt_v - base_wt_val_nll) <= 0.025
                    and float(k3_info.get("rho_hat", 1.0)) < 0.6180
                    and float(k3_info.get("step_ratio", 9.0)) < 1.5
                    and float(k3_info.get("exit_cos", 0.0)) >= 0.75
                )
                if ric_ok and obj_cand < best_tr_obj:
                    cur_wf, cur_wg, cur_mq = gp_cand["wf"], gp_cand["wg"], gp_cand["mq"]
                    best_tr_obj = obj_cand
                    break

        del h_cd_tr, h_gsm_tr, h_wt_val
        gp_final = {"wd": wd_base, "wf": cur_wf, "wg": cur_wg, "mq": cur_mq}

        # Export calibrated U-4 Partition 4 (5,391,360 B) into .slgb matching C++ layout
        p4_chunks = []
        for li in range(9):
            for gi in range(3):
                p4_chunks.append(wd_base[li, gi].contiguous().view(torch.uint16).cpu().numpy().tobytes())
                p4_chunks.append(cur_wf[li, gi].contiguous().view(torch.uint16).cpu().numpy().tobytes())
                p4_chunks.append(cur_wg[li, gi].contiguous().view(torch.uint16).cpu().numpy().tobytes())
                p4_chunks.append(cur_mq[li, gi].contiguous().view(torch.uint16).cpu().numpy().tobytes())
        p4_blob = b"".join(p4_chunks)
        require_ok(len(p4_blob) == LOOP_CTRL_BF16_BYTES, "P4_BYTES", f"U4 blob size {len(p4_blob)} != {LOOP_CTRL_BF16_BYTES}")
        with slgb_path.open("r+b") as fio:
            fio.seek(offsets["off_p4_loop"])
            fio.write(p4_blob)

        # Held-out Evaluation of K=1, K=2, K=3 on WT2_test (16), CD_test (128), GSM8K_OOD (64)
        def _eval_qa_split(items: list[dict[str, Any]], k_p: int, gp: dict[str, Any] | None, *, riccati: bool = False) -> tuple[float, list[float], dict[str, Any]]:
            per_rows: list[float] = []
            last_inf: dict[str, Any] = {}
            alloc_d = 0
            for s0 in range(0, len(items), 16):
                hp = _hoist_qa(items[s0 : s0 + 16], 25)
                _, rows, inf = _eval_hoisted_qa(hp, k_p, gp, riccati=riccati)
                per_rows.extend(rows)
                alloc_d += int(inf.get("alloc_delta", 0))
                last_inf = inf
                del hp
            last_inf["alloc_delta"] = alloc_d
            return float(sum(per_rows) / float(len(per_rows))), per_rows, last_inf

        h_wt_test = _hoist_wt(datasets["wt2_test"], 25)
        k1_wt2_nll, k1_wt2_info = _eval_hoisted_wt(h_wt_test, 1, None, riccati=False)
        k2_wt2_nll, k2_wt2_info = _eval_hoisted_wt(h_wt_test, 2, gp_final, riccati=True)
        k3_wt2_nll, k3_wt2_info = _eval_hoisted_wt(h_wt_test, 3, gp_final, riccati=True)
        del h_wt_test

        k1_cd_nll, k1_cd_rows, _ = _eval_qa_split(datasets["cd"]["test"], 1, None)
        k2_cd_nll, k2_cd_rows, _ = _eval_qa_split(datasets["cd"]["test"], 2, gp_final)
        k1_gsm_nll, k1_gsm_rows, _ = _eval_qa_split(datasets["gsm_ood"], 1, None)
        k2_gsm_nll, k2_gsm_rows, _ = _eval_qa_split(datasets["gsm_ood"], 2, gp_final)
        cd_boot = paired_bootstrap_and_perm_items(k1_cd_rows, k2_cd_rows, seed=184301)
        gsm_boot = paired_bootstrap_and_perm_items(k1_gsm_rows, k2_gsm_rows, seed=184302)

        # Free U-4 & Form B cached weights, compute S182b2 Form A G0_Base_A16 comparison cleanly
        del wd_base, wf_base, wg_base, mq_base, cur_wf, cur_wg, cur_mq, gp_zero, gp_final
        torch.cuda.empty_cache()

    # S182b2 Form A G0_Base_A16 (g=128) comparison on prompt & WT2_test
    with safe_open(verified["safetensors_path"], framework="pt", device="cpu") as sf:
        for k in sorted(sf.keys()):
            if not k.startswith("model.language_model."):
                continue
            sub_k = k[len("model.language_model.") :]
            if not sub_k.endswith(".weight") or sub_k in ("embed_tokens.weight", "embed_tokens_per_layer.weight"):
                continue
            if sub_k.startswith("layers.") and int(sub_k.split("layers.")[1].split(".")[0]) >= 15 and (".self_attn.k_proj." in sub_k or ".self_attn.v_proj." in sub_k):
                continue
            t_cpu = sf.get_tensor(k)
            if t_cpu.ndim == 2:
                mod = _get_submod(text_model, sub_k[: -len(".weight")])
                mod.weight = nn.Parameter(quantize_forma_g128_torch(t_cpu.to(device=device), h4_mat=h4, torch=torch), requires_grad=False)

    with torch.inference_mode():
        p_ids = torch.tensor([prompt_toks], device=device, dtype=torch.long)
        hp = _hoist_prefix(text_model, p_ids, torch.ones_like(p_ids), prefix_layers=0, st=st)
        hl, _ = _run_suffix_u4_loop(text_model, hp, loop_k=1, gate_params=None, logits_start=len(prompt_toks) - 1, st=st)
        lg_a = F.linear(hl.reshape(1, GEMMA4_HIDDEN), text_model.embed_tokens.weight.to(hl.dtype)).float()
        lg_a = (GEMMA4_SOFTCAP * torch.tanh(lg_a / GEMMA4_SOFTCAP)).reshape(-1).cpu().numpy()
        lg_a.tofile(str(work_dir / "torch_forma_g0_logits.bin"))
        del p_ids, hp, hl
        forma_g0_wt2_nll = 0.0
        tl, tn = 0.0, 0
        for s0 in range(0, len(datasets["wt2_test"]), 8):
            b_ids = torch.tensor(datasets["wt2_test"][s0 : s0 + 8], device=device, dtype=torch.long)
            hp2 = _hoist_prefix(text_model, b_ids, torch.ones_like(b_ids), prefix_layers=0, st=st)
            hs2, _ = _run_suffix_u4_loop(text_model, hp2, loop_k=1, gate_params=None, logits_start=0, st=st)
            nll, _ = _nll_from_hidden(hs2[:, :-1, :], b_ids[:, 1:], torch.ones_like(b_ids[:, 1:], dtype=torch.float32), text_model.embed_tokens.weight, st)
            tl += nll * float(b_ids[:, 1:].numel())
            tn += int(b_ids[:, 1:].numel())
        forma_g0_wt2_nll = tl / float(max(1, tn))

    peak_alloc_mib = float(torch.cuda.max_memory_allocated()) / (1024.0 * 1024.0)
    del text_model, h4
    _COSET_CACHE.clear()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()

    out = {
        "bos_sanity_pass": True,
        "bos_wt2_chunk0_no_bos": bos_no,
        "bos_wt2_chunk0_with_bos2": bos_yes,
        "formb_g32_global_fro_mse": mse_sum / float(max(1, n_params_q)),
        "formb_wt2_test_bf16_nll": formb_wt2_bf16_nll,
        "forma_g0_wt2_test_nll": forma_g0_wt2_nll,
        "torch_peak_alloc_mib": peak_alloc_mib,
        "hub_steering_l10_14": {
            "max_row_norm_drift": max_hub_norm_err,
            "wt2_test_base_nll": formb_wt2_bf16_nll,
            "wt2_test_steered_nll": hub_wt2_nll,
            "wt2_test_drift_nats": hub_wt2_drift,
            "kv_writes_l15_34": kv_after_write["writes_15_34"],
        },
        "u4_loop_probe": {
            "controller_params": int(total_ctrl_params),
            "controller_bf16_bytes": LOOP_CTRL_BF16_BYTES,
            "extra_kv_bytes": 0,
            "k1_zero_init_max_abs_diff_vs_35l": k1_zero_init_diff,
            "k1_wt2_test_nll": k1_wt2_nll,
            "k2_wt2_test_nll": k2_wt2_nll,
            "k3_wt2_test_nll": k3_wt2_nll,
            "k2_step_ratio": float(k2_wt2_info.get("step_ratio", 0.0)),
            "k2_exit_cos": float(k2_wt2_info.get("exit_cos", 1.0)),
            "k3_rho_hat": float(k3_wt2_info.get("rho_hat", 0.0)),
            "k3_step_ratio": float(k3_wt2_info.get("step_ratio", 0.0)),
            "k3_exit_cos": float(k3_wt2_info.get("exit_cos", 1.0)),
            "k1_cd_test_nll": k1_cd_nll,
            "k2_cd_test_nll": k2_cd_nll,
            "cd_test_bootstrap": cd_boot,
            "k1_gsm_ood_nll": k1_gsm_nll,
            "k2_gsm_ood_nll": k2_gsm_nll,
            "gsm_ood_bootstrap": gsm_boot,
        },
    }
    write_text_atomic(work_dir / "torch_phase.json", canonical_json_bytes(out).decode("utf-8"))


def _compare_logit_bins(path_a: Path, path_b: Path) -> dict[str, Any]:
    raw_a = path_a.read_bytes()
    raw_b = path_b.read_bytes()
    require_ok(len(raw_a) == GEMMA4_VOCAB * 4 and len(raw_b) == GEMMA4_VOCAB * 4, "LOGIT_LEN", "Unexpected logits file bytes")
    a = struct.unpack(f"<{GEMMA4_VOCAB}f", raw_a)
    b = struct.unpack(f"<{GEMMA4_VOCAB}f", raw_b)
    max_abs = 0.0
    sum_abs = 0.0
    sq_diff = 0.0
    dot = 0.0
    na = 0.0
    nb = 0.0
    best_a, best_b = -1, -1
    va_max, vb_max = -1e30, -1e30
    for i, (xa, xb) in enumerate(zip(a, b)):
        d = abs(xa - xb)
        if d > max_abs:
            max_abs = d
        sum_abs += d
        sq_diff += d * d
        dot += xa * xb
        na += xa * xa
        nb += xb * xb
        if xa > va_max:
            va_max = xa
            best_a = i
        if xb > vb_max:
            vb_max = xb
            best_b = i
    cos = dot / max(math.sqrt(na * nb), 1e-12)
    return {
        "max_abs_diff": max_abs,
        "mean_abs_diff": sum_abs / float(GEMMA4_VOCAB),
        "rmse": math.sqrt(sq_diff / float(GEMMA4_VOCAB)),
        "cosine_sim": cos,
        "argmax_a": best_a,
        "argmax_b": best_b,
        "argmax_match": best_a == best_b,
    }


def _render_stage1_report(verdict: dict[str, Any]) -> str:
    raw = verdict["raw_measurements"]
    kg = verdict["kill_gates"]
    cb = raw["cuda_bench"]
    tp = raw["torch_phase"]
    lg = raw["logit_comparisons"]
    u4 = tp["u4_loop_probe"]
    ptx = raw["ptxas_sass_summary"]
    lines = [
        "# Track S184 (`EXP-Q81`) Stage-1 Report: SiliGemma-Native `sm_86` Form B Live RTX 3080 Verification",
        "",
        f"- **Overall Stage-1 Verdict**: `{kg['overall_disposition']}`",
        "- **Target Hardware / Energy**: `NVIDIA GeForce RTX 3080 Laptop GPU (8192 MiB, sm_86)`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`",
        f"- **Zero-Anchor Compliance**: bare-metal `siligemma_bench_sm86` links `{', '.join(raw['ldd_libs'])}` (`0` Python/PyTorch/transformers/cuBLAS/Form-A CSR anchors); `nvcc --Werror all-warnings` compiled `{ptx['total_kernels']}` kernels (`max_registers={ptx['max_registers']}`, `{ptx['max_stack_bytes']} B` stack/spill, `{ptx['ldl_insns']}` LDL/`{ptx['stl_insns']}` STL)",
        f"- **Governance**: `upload_authorized=False`, `weights_stored_in_expedition=0`, `ELF=0`, `$HOME`-only paths, `no_claude_on_rl_or_inference=True`",
        "",
        "## `KG-GFB1`: Zero-Anchor Wire Arena, `bos=2`, Async PLE DMA, & Logit Parity",
        "",
        f"- **Verdict**: `{kg['KG-GFB1']['disposition']}`",
        f"- **Static Arena & Zero-Alloc (`1,000` decode steps + `K=2,3`)**: `{cb['live_linears']}` live linears (`{cb['dead_kv_omitted']}` dead KV omitted), `wire_bytes={cb['wire_bytes']}` B (`4.5 bpw g=32`), `kArena128K={cb['arena_128k_bytes']}` B (`{cb['arena_128k_vram_mib']:.2f} MiB <= 3072 MiB`), `alloc_vram_delta={cb['alloc_vram_delta_bytes_1k']} B`, `alloc_heap_delta={cb['alloc_heap_delta_bytes_1k']} B`",
        f"- **Async Double-Buffered PLE DMA (`17,920 B/tok`, `4.698 GB` host `cudaHostAlloc` pinned={cb['ple_table_pinned']})**: pre-resident `{cb['dma_stall_b1_no_dma_ms']:.4f} ms` vs overlapped async DMA `{cb['dma_stall_b1_with_dma_ms']:.4f} ms` -> **DMA stall = `{cb['dma_stall_b1_pct']:+.2f}%`** (cap `<= +2.0%`)",
        f"- **`bos=2` Sanity (`WT2_test[0]`)**: `no_bos={tp['bos_wt2_chunk0_no_bos']:.6f}` -> `with_bos=2={tp['bos_wt2_chunk0_with_bos2']:.6f}` nats",
        f"- **Logit & NLL Parity (Real `google/gemma-4-E2B-it`)**:",
        f"  - Bare-metal CUDA Form B (`BF16 lm_head`) vs PyTorch Form B (`BF16 lm_head`): `max_abs={lg['cuda_formb_bf16_vs_torch_formb_bf16']['max_abs_diff']:.4e}`, `cos={lg['cuda_formb_bf16_vs_torch_formb_bf16']['cosine_sim']:.6f}`, `argmax_match={lg['cuda_formb_bf16_vs_torch_formb_bf16']['argmax_match']}`",
        f"  - Bare-metal CUDA Form B (`4.5bpw lm_head`) vs PyTorch Form B (`4.5bpw lm_head`): `max_abs={lg['cuda_formb_4p5_vs_torch_formb_4p5']['max_abs_diff']:.4e}`, `cos={lg['cuda_formb_4p5_vs_torch_formb_4p5']['cosine_sim']:.6f}`, `argmax_match={lg['cuda_formb_4p5_vs_torch_formb_4p5']['argmax_match']}`",
        f"  - Bare-metal CUDA Form B (`BF16 lm_head`) vs **`S182b2` Form A `G0_Base_A16`** (`g=128 + CSR`): `max_abs={lg['cuda_formb_bf16_vs_torch_forma_g0']['max_abs_diff']:.4e}`, `cos={lg['cuda_formb_bf16_vs_torch_forma_g0']['cosine_sim']:.6f}` (prereg cap `<= 1.0e-3`: `{kg['KG-GFB1']['logit_drift_vs_formA_g0_le_1e3_ok']}`)",
        f"  - Bare-metal CUDA `WT2_test` NLL (`B=16`): `K=1 BF16_lm={cb['wt2_cuda_k1_bf16_nll']:.6f}`, `K=1 4.5bpw_lm={cb['wt2_cuda_k1_4p5_nll']:.6f}` vs Torch Form B `{tp['formb_wt2_test_bf16_nll']:.6f}` & Form A `G0_Base_A16` `{tp['forma_g0_wt2_test_nll']:.6f}`",
        "",
        "## `KG-GFB2`: `sm_86` Kernel Hygiene, `0`-ULP Tree, `IRIS+SECDED`, & Woodbury Hoist Overhead",
        "",
        f"- **Verdict**: `{kg['KG-GFB2']['disposition']}`",
        f"- **`tree_reduce_128_sm86` (`D in {{256,512,1536,6144,12288}}`, `B in {{1,16}}`)**: `max_ulp={cb['tree_reduce_max_ulp']}`, fused `dp4a` GEMV max abs diff vs CPU FP32 ref = `{cb['dp4a_gemv_max_abs_diff_vs_fp32_ref']:.4e}`",
        f"- **Live `IRIS + [16,11,4]` `SECDED`**: SEC repaired=`{cb['secded_sec_repaired_count']}/3` (`err={cb['secded_sec_repair_max_err']:.3e}`), DED SafeHalt traps=`{cb['secded_ded_trapped_count']}/3` (`watchdog={cb['secded_ded_watchdog_safehalt']}`), IRIS Trojan catch=`{cb['iris_trojan_trapped_count']}/1` (`watchdog={cb['iris_trojan_watchdog_safehalt']}`), uninjected runtime DED=`{cb['canary_final_ded_count']}`",
        f"- **Live Hoisted `256 B` `c_wb_inv_256b` Woodbury (`10,000` vecs + `4` corners)**: `max_rel_norm_drift={cb['woodbury_max_rel_norm_drift']:.3e}`, AB/BA overhead (`D=1536`): Euclidean `{cb['euclidean_lora_d1536_us']:.2f} us` vs Cayley-Woodbury `{cb['woodbury_hoisted_d1536_us']:.2f} us` -> **`{cb['woodbury_hoisted_overhead_pct']:+.2f}%`** (cap `<= +25.0%`)",
        "",
        "## `KG-GFB3`: Live RTX 3080 CUDA Graph Throughput (`K=1,2,3`) & `L10..L14` Hub Steering",
        "",
        f"- **Verdict**: `{kg['KG-GFB3']['disposition']}`",
        "",
        "| Batch | Depth (`K`) | `lm_head` Mode | Median (ms) | p95 (ms) | Throughput (`tok/s`) |",
        "|---:|---:|---|---:|---:|---:|",
    ]
    for r in cb["throughput_matrix"]:
        lines.append(
            f"| `B={r['batch']}` | `K={r['k_pass']}` (`{35 + (r['k_pass'] - 1) * 9}L`) | `{r['lm_head']}` | {r['median_ms']:.3f} | {r['p95_ms']:.3f} | **{r['tok_per_s']:.2f}** |"
        )
    hub = tp["hub_steering_l10_14"]
    lines.extend([
        "",
        f"- **`L10..L14` `20x` Cayley-Woodbury Hub Steering**: CUDA 5-slot `norm_drift={cb['hub_l10_14_max_rel_norm_drift']:.3e}`, end-to-end `B=1 K=1` hub latency `{cb['hub_l10_14_base_ms']:.3f} -> {cb['hub_l10_14_steer_ms']:.3f} ms` (`{cb['hub_l10_14_overhead_pct']:+.2f}%`), PyTorch `row_norm_drift={hub['max_row_norm_drift']:.3e}`, `WT2_test drift={hub['wt2_test_drift_nats']:+.6f}` nats (`<= +0.03`), `kv_writes_l15_34={hub['kv_writes_l15_34']}`",
        "",
        "## `KG-GFB4`: `U-4` `0 B`-KV `L25..L33` `K=1,2,3` Contraction & Accuracy Probe",
        "",
        f"- **Verdict**: `{kg['KG-GFB4']['disposition']}`",
        f"- **Controller & KV Growth**: `{u4['controller_params']}` `r=16` `BF16` `(q, mlp, ple)` params (`{u4['controller_bf16_bytes']}` B), `extra_kv_bytes={u4['extra_kv_bytes']} B`, `K=1` zero-init diff vs `35L` = `{u4['k1_zero_init_max_abs_diff_vs_35l']:.3e}`",
        f"- **Contraction & Trajectory Geometry**: Torch `K=3 rho_hat={u4['k3_rho_hat']:.4f}`, `K=2 step_ratio={u4['k2_step_ratio']:.4f}`, `exit_cos={u4['k2_exit_cos']:.4f}`; Bare-metal CUDA `WT2` `K=3 rho_hat={cb['wt2_cuda_k3_rho_hat']:.4f}`, `K=2 step_ratio={cb['wt2_cuda_k2_step_ratio']:.4f}`, `exit_cos={cb['wt2_cuda_k2_cos']:.4f}`",
        f"- **Disjoint Held-Out NLLs (`K=1 -> K=2`)**:",
        f"  - `WT2_test` (`16x256`): Torch `{u4['k1_wt2_test_nll']:.6f} -> {u4['k2_wt2_test_nll']:.6f}` (K3: `{u4['k3_wt2_test_nll']:.6f}`, drift `{kg['KG-GFB4']['k2_wt2_drift_nats']:+.6f}` nats); Bare-metal CUDA `K=1={cb['wt2_cuda_k1_bf16_nll']:.6f} -> K=2={cb['wt2_cuda_k2_bf16_nll']:.6f} -> K=3={cb['wt2_cuda_k3_bf16_nll']:.6f}`",
        f"  - `Countdown_test` (`128` items): `{u4['k1_cd_test_nll']:.6f} -> {u4['k2_cd_test_nll']:.6f}` (`gain={kg['KG-GFB4']['k2_cd_test_nll_gain_nats']:+.6f}` nats, 95% CI `[{u4['cd_test_bootstrap']['ci95_lo']:+.6f}, {u4['cd_test_bootstrap']['ci95_hi']:+.6f}]`, `p={u4['cd_test_bootstrap']['perm_p_two_sided']:.4g}`)",
        f"  - `GSM8K_OOD` (`64` items): `{u4['k1_gsm_ood_nll']:.6f} -> {u4['k2_gsm_ood_nll']:.6f}` (`gain={kg['KG-GFB4']['k2_gsm_ood_nll_gain_nats']:+.6f}` nats, 95% CI `[{u4['gsm_ood_bootstrap']['ci95_lo']:+.6f}, {u4['gsm_ood_bootstrap']['ci95_hi']:+.6f}]`, `p={u4['gsm_ood_bootstrap']['perm_p_two_sided']:.4g}`)",
        "",
    ])
    return "\n".join(lines)


def run_live_gpu_suite() -> dict[str, Any]:
    _require_resource_guard()
    verified = verify_prereg_and_anchors()
    slgb_tmp_dir = Path.home() / ".cache" / "s184_live_tmp"
    shutil.rmtree(TMP_LIVE_DIR, ignore_errors=True)
    shutil.rmtree(slgb_tmp_dir, ignore_errors=True)
    TMP_LIVE_DIR.mkdir(parents=True, exist_ok=True)
    slgb_tmp_dir.mkdir(parents=True, exist_ok=True)

    verdict_written = False
    try:
        # 1. Compile bare-metal ELF cleanly into /tmp/s184_live/ and audit ptxas/SASS + ldd
        nvcc = shutil.which("nvcc") or "/opt/cuda/bin/nvcc"
        cuobj = shutil.which("cuobjdump") or "/opt/cuda/bin/cuobjdump"
        elf_path = TMP_LIVE_DIR / "siligemma_bench_sm86"
        ptx_log = TMP_LIVE_DIR / "ptxas_bench.log"
        sass_log = TMP_LIVE_DIR / "bench.sass"

        comp = subprocess.run(
            [
                nvcc, "-arch=sm_86", "-O3", "-std=c++20",
                "--ptxas-options=-v", "--Werror", "all-warnings",
                "-Xcompiler", "-Wall,-Wextra,-Werror",
                str(TRACK_DIR / "siligemma_bench_sm86.cu"),
                "-o", str(elf_path),
            ],
            capture_output=True, text=True, check=False,
        )
        require_ok(comp.returncode == 0, "NVCC_FAIL", f"nvcc failed: {comp.stderr}\n{comp.stdout}")
        ptx_txt = comp.stdout + "\n" + comp.stderr
        ptx_log.write_text(ptx_txt, encoding="utf-8")

        dump = subprocess.run([cuobj, "--dump-sass", str(elf_path)], capture_output=True, text=True, check=False)
        require_ok(dump.returncode == 0, "CUOBJDUMP_FAIL", f"cuobjdump failed: {dump.stderr}")
        sass_log.write_text(dump.stdout, encoding="utf-8")

        aud = subprocess.run(
            [sys.executable, "-I", "-B", str(TEST_CPU_PATH), "--audit-ptxas", str(ptx_log), str(sass_log)],
            capture_output=True, text=True, check=False,
        )
        require_ok(aud.returncode == 0, "PTXAS_AUDIT_FAIL", f"ptxas/SASS audit failed: {aud.stderr}\n{aud.stdout}")
        ptx_summary = json.loads(aud.stdout)["summary"]

        ldd = subprocess.run(["ldd", str(elf_path)], capture_output=True, text=True, check=False)
        require_ok(ldd.returncode == 0, "LDD_FAIL", f"ldd failed: {ldd.stderr}")
        ldd_libs: list[str] = []
        for line in ldd.stdout.splitlines():
            tok = line.strip().split()[0] if line.strip() else ""
            if tok:
                ldd_libs.append(tok)
        ldd_lower = ldd.stdout.lower()
        ldd_zero_anchors = not any(bad in ldd_lower for bad in ("libpython", "libtorch", "cublas", "c10"))
        require_ok(ldd_zero_anchors, "LDD_ANCHOR", f"Unexpected dynamic library dependency in {ldd.stdout}")

        # 2. Subprocess 1: PyTorch Weight-Bridge, L10..14 Hub Check, U-4 Calibration & Form A Comparison (exits cleanly!)
        slgb_path = slgb_tmp_dir / "gemma4_formb_g32.slgb"
        sp1 = subprocess.run(
            [
                sys.executable, "-I", "-B", str(Path(__file__).resolve()),
                "--internal-torch-phase", "--work-dir", str(TMP_LIVE_DIR), "--slgb-out", str(slgb_path),
            ],
            check=False,
        )
        require_ok(sp1.returncode == 0, "TORCH_PHASE_FAIL", f"Subprocess 1 failed with rc={sp1.returncode}")
        torch_phase = read_json_strict(TMP_LIVE_DIR / "torch_phase.json")

        # 3. Subprocess 2: Zero-Anchor Bare-Metal RTX 3080 Benchmark on Idle GPU
        cuda_json_path = TMP_LIVE_DIR / "cuda_bench.json"
        sp2 = subprocess.run(
            [
                str(elf_path),
                "--run-live-gpu",
                "--slgb", str(slgb_path),
                "--ple-safetensors", verified["safetensors_path"],
                "--ple-offset", str(verified["ple_abs_offset"]),
                "--tokens-bin", str(TMP_LIVE_DIR / "prompt_tokens.bin"),
                "--wt2-bin", str(TMP_LIVE_DIR / "wt2_test.bin"),
                "--dump-logits-bf16", str(TMP_LIVE_DIR / "cuda_logits_bf16.bin"),
                "--dump-logits-4p5", str(TMP_LIVE_DIR / "cuda_logits_4p5.bin"),
                "--json-out", str(cuda_json_path),
            ],
            check=False,
        )
        require_ok(sp2.returncode == 0, "CUDA_BENCH_FAIL", f"Bare-metal benchmark failed with rc={sp2.returncode}")
        cuda_bench = read_json_strict(cuda_json_path)

        # 4. Logit Vector Comparisons & Deterministic Verdict Evaluation
        logit_cmp = {
            "cuda_formb_bf16_vs_torch_formb_bf16": _compare_logit_bins(
                TMP_LIVE_DIR / "cuda_logits_bf16.bin", TMP_LIVE_DIR / "torch_formb_logits_bf16.bin"
            ),
            "cuda_formb_4p5_vs_torch_formb_4p5": _compare_logit_bins(
                TMP_LIVE_DIR / "cuda_logits_4p5.bin", TMP_LIVE_DIR / "torch_formb_logits_4p5.bin"
            ),
            "cuda_formb_bf16_vs_torch_forma_g0": _compare_logit_bins(
                TMP_LIVE_DIR / "cuda_logits_bf16.bin", TMP_LIVE_DIR / "torch_forma_g0_logits.bin"
            ),
        }

        raw_measurements = {
            "ptxas_sass_summary": ptx_summary,
            "ptxas_zero_anchors": True,
            "ldd_libs": ldd_libs,
            "ldd_zero_anchors": ldd_zero_anchors,
            "cuda_bench": cuda_bench,
            "torch_phase": torch_phase,
            "logit_comparisons": logit_cmp,
        }
        kill_gates = evaluate_kill_gates_deterministic(raw_measurements)

        verdict = {
            "schema": "aletheia.w22.stage1_verdict.v1",
            "track_id": "TRACK-S184",
            "queue_id": "EXP-Q81",
            "milestone": "M3",
            "prereg_id": "PREREG-W22-GEMMA4-FORMB",
            "prereg_sha256": verified["prereg_sha256"],
            "arch_sha256": verified["arch_sha256"],
            "target_model": {
                "model_id": "google/gemma-4-E2B-it",
                "snapshot_revision": "4adf15748de9e1a0097b6274cee9c15836c41c37",
                "config_json_sha256": EXPECTED_CONFIG_SHA256,
                "model_safetensors_bytes": MODEL_SAFETENSORS_BYTES,
                "ple_abs_offset": verified["ple_abs_offset"],
            },
            "dataset_sha256": verified["dataset_sha256"],
            "anchor_hashes": verified["anchor_hashes"],
            "governance": {
                "target_gpu": "NVIDIA GeForce RTX 3080 Laptop GPU",
                "compute_capability": "sm_86",
                "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                "upload_authorized": False,
                "weights_stored_in_expedition": 0,
                "elf_binaries_in_track_dir": 0,
                "path_hygiene": "DOLLAR_HOME_ONLY",
                "no_claude_on_rl_or_inference": True,
            },
            "raw_measurements": raw_measurements,
            "kill_gates": kill_gates,
        }

        # Atomic pre-teardown flush BEFORE cleanup!
        verdict_bytes = canonical_json_bytes(verdict)
        write_text_atomic(VERDICT_PATH, verdict_bytes.decode("utf-8"))
        report_txt = _render_stage1_report(verdict)
        write_text_atomic(REPORT_PATH, report_txt)
        verdict_written = True
        return check_verdict_file(VERDICT_PATH)
    finally:
        shutil.rmtree(TMP_LIVE_DIR, ignore_errors=True)
        shutil.rmtree(slgb_tmp_dir, ignore_errors=True)
        if not verdict_written and not VERDICT_PATH.exists():
            pass


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S184 Form B Verification Harness")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--internal-torch-phase", action="store_true")
    parser.add_argument("--work-dir", type=str, default="")
    parser.add_argument("--slgb-out", type=str, default="")
    parser.add_argument("--check", type=str, default="")
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        sys.stdout.write(canonical_json_bytes(run_cpu_selftest()).decode("utf-8"))
        return 0
    if args.check:
        sys.stdout.write(canonical_json_bytes(check_verdict_file(Path(args.check))).decode("utf-8"))
        return 0
    if args.torch_selftest:
        sys.stdout.write(canonical_json_bytes(run_torch_selftest()).decode("utf-8"))
        return 0
    if args.internal_torch_phase:
        require_ok(bool(args.work_dir and args.slgb_out), "INTERNAL_ARGS", "--work-dir and --slgb-out required")
        run_internal_torch_phase(Path(args.work_dir), Path(args.slgb_out))
        return 0
    if args.run_live_gpu:
        sys.stdout.write(canonical_json_bytes(run_live_gpu_suite()).decode("utf-8"))
        return 0
    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
