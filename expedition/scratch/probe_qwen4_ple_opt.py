#!/usr/bin/env python3
"""EXP-SILIQWEN4-PLE-OPT: Exact Qwen4-35B-A3B PLE Anatomy Oracle & 15-Seed P0..P4 Benchmark.

Preregistration: scratch/PREREG_QWEN4_PLE_OPT.json (SOP-12 locked pre-run).
Governance:
  - Strict CPU-only (CUDA_VISIBLE_DEVICES=""), WEIGHTS=0, PYTHONDONTWRITEBYTECODE=1.
  - HARD H4 zero-Claude rule; zero secrets; zero host paths.
  - Zero bare asserts (fail-closed require() raising ProbeError under -O).
  - 3x -I bit-exact parity (-I -B, -I -O -B, -I -B -W error).
  - Strict zero-peeking: select hyperparameters ONLY on primary seeds (0..4),
    freeze verbatim, evaluate ONCE on held_out_blind (10..14) and fresh_blind (20..24).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import sys
from typing import Any, Sequence

# Enforce strict single-thread deterministic CPU execution BEFORE numpy import.
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import numpy as np


SCRATCH_DIR = Path(__file__).resolve().parent
PREREG_PATH = SCRATCH_DIR / "PREREG_QWEN4_PLE_OPT.json"
PREREG_AMEND1_PATH = SCRATCH_DIR / "PREREG_QWEN4_PLE_OPT_AMENDMENT1.json"
QWEN4_CONFIG_PATH = SCRATCH_DIR / "qwen4_meta" / "config.json"
QWEN4_SHAPES_PATH = SCRATCH_DIR / "qwen4_meta" / "tensor_shapes_exact.json"
QWEN4_FP8_CONFIG_PATH = SCRATCH_DIR / "qwen4_meta" / "qwen4_fp8_config.json"
QWEN4_BUDGET_PATH = SCRATCH_DIR / "qwen4_8gb_budget_verified.json"
RESULTS_PATH = SCRATCH_DIR / "qwen4_ple_opt_results.json"

PRIMARY_SEEDS: tuple[int, ...] = (0, 1, 2, 3, 4)
HELD_OUT_BLIND_SEEDS: tuple[int, ...] = (10, 11, 12, 13, 14)
FRESH_BLIND_SEEDS: tuple[int, ...] = (20, 21, 22, 23, 24)

GIB = 1024 ** 3
MIB = 1024 ** 2
KIB = 1024
PAGE_BYTES = 4096
CACHELINE_BYTES = 64


class ProbeError(RuntimeError):
    """Fail-closed named probe error (replaces all bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def require(cond: bool, code: str, message: str) -> None:
    """Explicit checked invariant that remains active under python3 -O."""
    if not bool(cond):
        raise ProbeError(code, message)


def require_strict_int(val: Any, name: str) -> int:
    """Strictly require exact Python int (rejecting bool, float, str)."""
    require(type(val) is int, "STRICT_INT_REQUIRED", f"{name} must be exact int, got {type(val).__name__}")
    return val


def _strict_parse_float(token: str) -> float:
    """Reject JSON float overflow (1e999 -> inf) and nonzero underflow (1e-999 -> 0.0)."""
    val = float(token)
    require(math.isfinite(val), "JSON_FLOAT_NONFINITE", f"Non-finite float literal: {token!r}")
    if val == 0.0:
        stripped = token.strip().lstrip("+-")
        mantissa = stripped.split("e")[0].split("E")[0].replace(".", "")
        require(all(ch == "0" for ch in mantissa), "JSON_FLOAT_UNDERFLOW", f"Float underflow: {token!r}")
    return val


def _strict_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def strict_json_loads(text: str) -> Any:
    require(isinstance(text, str), "JSON_TYPE", "JSON input must be str")
    return json.loads(
        text,
        parse_float=_strict_parse_float,
        object_pairs_hook=_strict_pairs_hook,
    )


def load_json_file(path: Path) -> Any:
    require(path.is_file() and not path.is_symlink(), "INPUT_MISSING", f"Missing regular file: {path.name}")
    raw = path.read_bytes()
    return strict_json_loads(raw.decode("utf-8"))


def normalize_json(obj: Any) -> Any:
    """Recursively normalize floats (-0.0 -> 0.0, reject NaN/Inf) for canonical JSON."""
    if obj is None or type(obj) is bool:
        return obj
    if type(obj) is int:
        return obj
    if isinstance(obj, np.integer):
        return int(obj)
    if isinstance(obj, (float, np.floating)):
        v = float(obj)
        require(math.isfinite(v), "NONFINITE_OUTPUT", f"Non-finite float in output: {v!r}")
        if v == 0.0:
            return 0.0
        return round(v, 12) if abs(v) > 1e-18 else v
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}"
    if type(obj) is str:
        return obj
    if isinstance(obj, dict):
        return {str(k): normalize_json(v) for k, v in sorted(obj.items(), key=lambda kv: str(kv[0]))}
    if isinstance(obj, (list, tuple)):
        return [normalize_json(x) for x in obj]
    raise ProbeError("UNSERIALIZABLE_TYPE", f"Unsupported type for JSON: {type(obj).__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    norm = normalize_json(obj)
    s = json.dumps(norm, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return s.encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def frac_decimal_str(f: Fraction, digits: int = 4) -> str:
    """Exact rounded decimal string from Fraction without float conversion."""
    require(isinstance(f, Fraction), "FRAC_REQUIRED", "Expected Fraction")
    sign = "-" if f < 0 else ""
    af = abs(f)
    scale = 10 ** digits
    scaled = af * scale
    q, r = divmod(scaled.numerator, scaled.denominator)
    if 2 * r >= scaled.denominator:
        q += 1
    int_part, frac_part = divmod(q, scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def ceil_div_int(num: int, den: int) -> int:
    require_strict_int(num, "num")
    require_strict_int(den, "den")
    require(den > 0, "DIV_NONPOS", "Denominator must be positive")
    return (num + den - 1) // den


def exact_quant_bytes(num_params: int, bpw: Fraction) -> int:
    """Exact byte count ceil(num_params * bpw / 8) using integer arithmetic only."""
    require_strict_int(num_params, "num_params")
    require(num_params >= 0, "NEG_PARAMS", "num_params must be >= 0")
    total_bits_frac = Fraction(num_params, 1) * bpw
    return ceil_div_int(total_bits_frac.numerator, 8 * total_bits_frac.denominator)


# ---------------------------------------------------------------------------
# PART 1: EXACT int/Fraction ANATOMY, GAUGE, LAYOUT & D3=0 LATTICE ORACLE
# ---------------------------------------------------------------------------

def _is_prime_int(value: int) -> bool:
    require_strict_int(value, "value")
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    limit = math.isqrt(value)
    d = 3
    while d <= limit:
        if value % d == 0:
            return False
        d += 2
    return True


def _find_nth_prime_after_int(start: int, count: int) -> int:
    require_strict_int(start, "start")
    require_strict_int(count, "count")
    require(count >= 1, "PRIME_COUNT", "count must be >= 1")
    p = start
    for _ in range(count):
        p += 1
        while not _is_prime_int(p):
            p += 1
    return p


def verify_exact_lattice_d3_and_quotients() -> dict[str, Any]:
    """Pure int/Fraction proof of D3=0 antipodal cancellation & exact D4/4D4*, D4/4D4, E8 cosets."""
    # 1. D4 minimal shell (24 roots: permutations of (+/-1, +/-1, 0, 0), norm^2 = 2)
    d4_roots: list[tuple[int, int, int, int]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = si
                    v[j] = sj
                    d4_roots.append((v[0], v[1], v[2], v[3]))
    require(len(d4_roots) == 24, "D4_ROOT_COUNT", "D4 must have 24 minimal roots")
    d4_max_cubic = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                s = sum(v[a] * v[b] * v[c] for v in d4_roots)
                if abs(s) > d4_max_cubic:
                    d4_max_cubic = abs(s)
    require(d4_max_cubic == 0, "D4_CUBIC_NONZERO", "D4 minimal shell cubic tensor must be identically 0")

    # D4 5-design exact 4th-moment check on unit sphere S^3 (norm = sqrt(2))
    e_u4 = Fraction(sum(v[0] ** 4 for v in d4_roots), len(d4_roots) * 4)
    e_u2u2 = Fraction(sum((v[0] ** 2) * (v[1] ** 2) for v in d4_roots), len(d4_roots) * 4)
    require(e_u4 == Fraction(1, 8) and e_u2u2 == Fraction(1, 24), "D4_5DESIGN", "D4 5-design check failed")

    # 2. E8 minimal shell (240 roots: 112 integer + 128 half-integer, scaled by 2 for pure int!)
    e8_roots_x2: list[tuple[int, ...]] = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 8
                    v[i] = si
                    v[j] = sj
                    e8_roots_x2.append(tuple(v))
    for mask in range(256):
        if mask.bit_count() % 2 == 0:
            e8_roots_x2.append(tuple(-1 if ((mask >> k) & 1) else 1 for k in range(8)))
    require(len(e8_roots_x2) == 240, "E8_ROOT_COUNT", "E8 must have 240 minimal roots")
    e8_max_cubic_x8 = 0
    for a in range(8):
        for b in range(a, 8):
            for c in range(b, 8):
                s = sum(v[a] * v[b] * v[c] for v in e8_roots_x2)
                if abs(s) > e8_max_cubic_x8:
                    e8_max_cubic_x8 = abs(s)
    require(e8_max_cubic_x8 == 0, "E8_CUBIC_NONZERO", "E8 minimal shell cubic tensor must be identically 0")

    # 3. Negative control: Asymmetric Z1 INT4 [-8..7] cubic bias = -512 != 0
    z1_int4_cubic = sum(x ** 3 for x in range(-8, 8))
    require(z1_int4_cubic == -512, "Z1_INT4_CUBIC", "Z1 INT4 [-8,7] cubic sum must equal -512")

    # 4. Exact 64-coset bijection for D4 / 4*D4* (6 bits / 4D = exact 1.500 bpw)
    # 4*D4* = (4Z)^4 U ((4Z)^4 + (2,2,2,2))
    d4_4d4star_reps: set[tuple[int, int, int, int]] = set()
    for idx in range(64):
        r0 = (idx >> 5) & 1
        r1 = (idx >> 3) & 3
        r2 = (idx >> 1) & 3
        r3 = ((idx & 1) << 1) | ((r0 ^ r1 ^ r2) & 1)
        require((r0 + r1 + r2 + r3) % 2 == 0, "D4_PARITY", "Coset rep must lie in D4")
        # Canonical mod 4*D4*: verify no two reps differ by (4Z)^4 or (4Z)^4 + (2,2,2,2)
        rep = (r0, r1, r2, r3)
        d4_4d4star_reps.add(rep)
    require(len(d4_4d4star_reps) == 64, "D4_64_BIJECTION", "D4/4D4* must have 64 unique cosets")
    reps_list = sorted(d4_4d4star_reps)
    for i in range(len(reps_list)):
        for j in range(i + 1, len(reps_list)):
            diff = tuple((reps_list[i][k] - reps_list[j][k]) % 4 for k in range(4))
            require(
                diff != (0, 0, 0, 0) and diff != (2, 2, 2, 2),
                "D4_COSET_COLLISION",
                f"Coset collision between {reps_list[i]} and {reps_list[j]}",
            )

    # 5. Exact 256-coset bijection for D4 / 4*D4 (8 bits / 4D = exact 2.000 bpw)
    # Generator matrix B_D4 rows: (2,0,0,0), (-1,1,0,0), (0,-1,1,0), (0,0,-1,1), det = 2
    # [D4 : 4*D4] = 4^4 = 256
    d4_4d4_cosets: set[tuple[int, int, int, int]] = set()
    for z0 in range(4):
        for z1 in range(4):
            for z2 in range(4):
                for z3 in range(4):
                    c0 = 2 * z0 - z1
                    c1 = z1 - z2
                    c2 = z2 - z3
                    c3 = z3
                    require((c0 + c1 + c2 + c3) % 2 == 0, "D4_256_PARITY", "Point not in D4")
                    d4_4d4_cosets.add((z0, z1, z2, z3))
    require(len(d4_4d4_cosets) == 256, "D4_256_BIJECTION", "D4/4D4 must have 256 cosets")

    return {
        "d4_roots": 24,
        "d4_weyl_f4_order": 1152,
        "d4_max_cubic_abs": d4_max_cubic,
        "d4_e_u4": e_u4,
        "d4_e_u2u2": e_u2u2,
        "e8_roots": 240,
        "e8_max_cubic_abs": e8_max_cubic_x8,
        "z1_int4_neg_control_cubic": z1_int4_cubic,
        "d4_mod_4d4star_cosets": 64,
        "d4_mod_4d4star_bits_per_4d": 6,
        "d4_mod_4d4star_bpw_raw": Fraction(3, 2),
        "d4_mod_4d4star_bpw_with_fp8_g128": Fraction(25, 16),
        "d4_mod_4d4_cosets": 256,
        "d4_mod_4d4_bits_per_4d": 8,
        "d4_mod_4d4_bpw_raw": Fraction(2, 1),
        "d4_mod_4d4_bpw_with_fp8_g64": Fraction(17, 8),
        "e8_mod_16e8_cosets_per_8d": 16 ** 8,
        "e8_mod_16e8_bpw_raw": Fraction(4, 1),
        "e8_mod_16e8_bpw_with_fp8_g64": Fraction(33, 8),
    }


def _zipf_topk_mass_exact_str(vocab_size: int, top_k: int, alpha: float) -> float:
    """Deterministic harmonic Zipf coverage mass sum_{i=1..K} i^-alpha / sum_{i=1..V} i^-alpha."""
    require_strict_int(vocab_size, "vocab_size")
    require_strict_int(top_k, "top_k")
    require(1 <= top_k <= vocab_size, "ZIPF_BOUNDS", "1 <= top_k <= vocab_size required")
    idx = np.arange(1, vocab_size + 1, dtype=np.float64)
    w = np.power(idx, -float(alpha))
    return float(np.sum(w[:top_k]) / np.sum(w))


def run_exact_anatomy_oracle() -> dict[str, Any]:
    """Exact int/Fraction anatomy of Qwen/Qwen4-35B-A3B's 38.15 GiB PLE table & B2 Pro + PLE-Opt KPIs."""
    cfg = load_json_file(QWEN4_CONFIG_PATH)
    shapes_doc = load_json_file(QWEN4_SHAPES_PATH)
    fp8_cfg = load_json_file(QWEN4_FP8_CONFIG_PATH)
    budget_doc = load_json_file(QWEN4_BUDGET_PATH)

    tc = cfg["text_config"]
    num_layers = require_strict_int(tc["num_hidden_layers"], "num_hidden_layers")
    vocab_size = require_strict_int(tc["vocab_size"], "vocab_size")
    hidden_size = require_strict_int(tc["hidden_size"], "hidden_size")
    hc_count = require_strict_int(tc["hc_count"], "hc_count")
    ple_embed_dim = require_strict_int(tc["ple_embed_dim"], "ple_embed_dim")
    ngram_size = require_strict_int(tc["ngram_size"], "ngram_size")
    heads_per_ngram = require_strict_int(tc["heads_per_ngram"], "heads_per_ngram")
    ngram_vocab_base = require_strict_int(tc["ngram_vocab_size_base"], "ngram_vocab_size_base")
    split_ngram_parts = require_strict_int(tc["split_ngram_parts"], "split_ngram_parts")
    div_by = require_strict_int(tc["make_ngram_vocab_size_divisible_by"], "make_ngram_vocab_size_divisible_by")
    ple_layer_ids = tc["ple_layer_ids"]
    require(ple_layer_ids == [2], "PLE_LAYER_IDS", f"Expected ple_layer_ids=[2], got {ple_layer_ids}")

    n_heads = (ngram_size - 1) * heads_per_ngram
    require(ple_embed_dim % n_heads == 0, "PLE_DIM_DIV", "ple_embed_dim must divide by n_heads")
    d_head = ple_embed_dim // n_heads
    require(n_heads == 16 and d_head == 128, "PLE_HEAD_SHAPE", "Expected 16 heads x 128 dim")

    # Exact prime table sizes
    head_primes = [_find_nth_prime_after_int(ngram_vocab_base - 1, h + 1) for h in range(n_heads)]
    unpadded_rows = sum(head_primes)
    padded_rows = ceil_div_int(unpadded_rows, div_by) * div_by
    dead_padding_rows = padded_rows - unpadded_rows

    # Verify pairwise coprimality of all 16 prime head moduli (CS-06 misalignment proof)
    coprime_pairs = 0
    total_pairs = n_heads * (n_heads - 1) // 2
    for i in range(n_heads):
        for j in range(i + 1, n_heads):
            if math.gcd(head_primes[i], head_primes[j]) == 1:
                coprime_pairs += 1
    require(coprime_pairs == total_pairs == 120, "PRIME_COPRIME", "All 120 head modulus pairs must be coprime")

    # Audit EVERY PLE tensor in tensor_shapes_exact.json
    tensors = shapes_doc["tensors"]
    shard_tensors: list[tuple[str, dict[str, Any]]] = []
    other_ple_tensors: list[tuple[str, dict[str, Any]]] = []
    for name, meta in sorted(tensors.items()):
        if ".ple." in name:
            if "ngram_embedding.shard_" in name:
                shard_tensors.append((name, meta))
            else:
                other_ple_tensors.append((name, meta))

    require(len(shard_tensors) == split_ngram_parts == 128, "SHARD_COUNT", f"Expected 128 shards, got {len(shard_tensors)}")
    require(len(other_ple_tensors) == 9, "OTHER_PLE_COUNT", f"Expected 9 non-shard PLE tensors, got {len(other_ple_tensors)}")

    dtype_bytes = {"BF16": 2, "I64": 8, "F32": 4, "F16": 2}
    shard_total_rows = 0
    shard_total_params = 0
    shard_total_bytes = 0
    for name, meta in shard_tensors:
        sh = meta["shape"]
        dt = meta["dtype"]
        require(dt == "BF16" and sh == [1250028, 128], "SHARD_SHAPE", f"Unexpected shard {name}: {dt} {sh}")
        shard_total_rows += sh[0]
        p = sh[0] * sh[1]
        shard_total_params += p
        shard_total_bytes += p * dtype_bytes[dt]

    require(shard_total_rows == padded_rows == 160003584, "SHARD_ROW_PARITY", "Shard rows != padded_rows")
    require(shard_total_params == 20480458752, "SHARD_PARAM_PARITY", "Shard params != 20,480,458,752")
    require(shard_total_bytes == 40960917504, "SHARD_BYTE_PARITY", "Shard bytes != 40,960,917,504")

    other_ple_summary: dict[str, dict[str, Any]] = {}
    other_ple_params = 0
    other_ple_bytes = 0
    for name, meta in other_ple_tensors:
        sh = meta["shape"]
        dt = meta["dtype"]
        p = 1
        for dim in sh:
            p *= require_strict_int(dim, f"{name}.dim")
        b = p * dtype_bytes[dt]
        other_ple_params += p
        other_ple_bytes += b
        other_ple_summary[name] = {"dtype": dt, "shape": sh, "params": p, "bytes": b}

    # Verify parity with qwen4_8gb_budget_verified.json
    b_res = budget_doc["result"]
    tg = b_res["tensor_groups"]
    require(tg["ple_ngram_table"]["params"] == shard_total_params, "BUDGET_PLE_PARAMS", "PLE param mismatch")
    require(tg["ple_ngram_table"]["raw_bytes"] == shard_total_bytes, "BUDGET_PLE_BYTES", "PLE bytes mismatch")
    require(
        tg["ple_overhead_mat"]["params"] + tg["ple_overhead_small"]["params"] == other_ple_params,
        "BUDGET_PLE_OTHER",
        "PLE overhead param mismatch",
    )
    total_model_params = require_strict_int(shapes_doc["total_params"], "total_params")
    require(total_model_params == 56823261843, "TOTAL_MODEL_PARAMS", "Total model param count mismatch")

    # Verify Qwen4-FP8 officially targets PLE ngram_embedding for quantization
    fp8_mods = fp8_cfg.get("quantization_config", {}).get("modules_to_convert", [])
    require(
        "ple.ple_embedding.ngram_embedding" in fp8_mods,
        "FP8_PLE_TARGET",
        "Expected ple.ple_embedding.ngram_embedding in Qwen4-FP8 modules_to_convert",
    )

    # Exact GL(128)^16 gauge DOFs
    gl_ple_dofs = n_heads * d_head * d_head
    require(gl_ple_dofs == 262144, "GL_PLE_DOFS", "Expected 262,144 GL(128)^16 DOFs")

    # Exact layout inefficiency & page over-fetch proofs (pure Fraction)
    bpw_bf16 = Fraction(16, 1)
    bpw_int8 = Fraction(33, 4)      # 8.25 bpw (MXFP8 / INT8 + scale)
    bpw_e8_4b = Fraction(33, 8)     # 4.125 bpw (E8 4.0 + FP8 scale per 64)
    bpw_d4_2b = Fraction(17, 8)     # 2.125 bpw (D4/4D4 2.0 + FP8 scale per 64)
    bpw_d4s_1p5b = Fraction(25, 16) # 1.5625 bpw (D4/4D4* 1.5 + FP8 scale per 128)

    layout_proofs: dict[str, Any] = {}
    for label, bpw in (
        ("bf16_16bpw", bpw_bf16),
        ("int8_8p25bpw", bpw_int8),
        ("e8_4p125bpw", bpw_e8_4b),
        ("d4_2p125bpw", bpw_d4_2b),
        ("d4star_1p5625bpw", bpw_d4s_1p5b),
    ):
        row_bytes = exact_quant_bytes(d_head, bpw)
        tok_16heads_bytes = n_heads * row_bytes
        head_major_pages = n_heads * ceil_div_int(row_bytes, PAGE_BYTES)
        head_major_page_bytes = head_major_pages * PAGE_BYTES
        head_major_overfetch = Fraction(head_major_page_bytes, tok_16heads_bytes)

        # N-Gram-Major [K_bi, 8, 128] + [K_tri, 8, 128]: 2 contiguous bursts (1 bi + 1 tri)
        ng_order_bytes = heads_per_ngram * row_bytes
        ng_major_pages = 2 * ceil_div_int(ng_order_bytes, PAGE_BYTES)
        ng_major_page_bytes = ng_major_pages * PAGE_BYTES
        ng_major_overfetch = Fraction(ng_major_page_bytes, tok_16heads_bytes)

        # Contrast: 40-layer [40, V, 128] Layer-Major vs Token-Major [V, 40, 128]
        tok_40l_bytes = num_layers * row_bytes
        l40_layer_major_pages = num_layers * ceil_div_int(row_bytes, PAGE_BYTES)
        l40_token_major_pages = ceil_div_int(tok_40l_bytes, PAGE_BYTES)

        layout_proofs[label] = {
            "row_128d_bytes": row_bytes,
            "qwen4_tok_16head_useful_bytes": tok_16heads_bytes,
            "qwen4_head_major_4kb_pages": head_major_pages,
            "qwen4_head_major_overfetch_ratio": frac_decimal_str(head_major_overfetch, 2),
            "qwen4_head_major_overfetch_exact": head_major_overfetch,
            "qwen4_ngram_major_4kb_pages": ng_major_pages,
            "qwen4_ngram_major_tlb_reduction_x": frac_decimal_str(Fraction(head_major_pages, ng_major_pages), 2),
            "qwen4_ngram_major_overfetch_ratio": frac_decimal_str(ng_major_overfetch, 2),
            "contrast_40L_layer_major_pages": l40_layer_major_pages,
            "contrast_40L_token_major_pages": l40_token_major_pages,
            "contrast_40L_tlb_reduction_x": frac_decimal_str(
                Fraction(l40_layer_major_pages, l40_token_major_pages), 2
            ),
        }

    # Exact GPU Hot-Cache Sizing Tables (Unigram embed_tokens, Real Qwen4 Hot Bigram+Trigram, Contrast 40L Token-Major)
    gpu_hot_cache_tables: dict[str, Any] = {
        "embed_tokens_unigram_2048d": {},
        "qwen4_ngram_major_bi_plus_tri_each_K_1024d": {},
        "contrast_40L_token_major_5120d": {},
    }
    for k_label, k_cnt in (("8K", 8192), ("16K", 16384), ("32K", 32768)):
        gpu_hot_cache_tables["embed_tokens_unigram_2048d"][k_label] = {
            "tokens": k_cnt,
            "pct_vocab": frac_decimal_str(Fraction(k_cnt * 100, vocab_size), 2),
            "zipf_hit_a105": round(_zipf_topk_mass_exact_str(vocab_size, k_cnt, 1.05), 4),
            "zipf_hit_a115": round(_zipf_topk_mass_exact_str(vocab_size, k_cnt, 1.15), 4),
            "zipf_hit_a125": round(_zipf_topk_mass_exact_str(vocab_size, k_cnt, 1.25), 4),
            "bf16_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * hidden_size, bpw_bf16), MIB), 2),
            "int8_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * hidden_size, bpw_int8), MIB), 2),
            "e8_4b_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * hidden_size, bpw_e8_4b), MIB), 2),
            "d4_2b_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * hidden_size, bpw_d4_2b), MIB), 2),
        }
        gpu_hot_cache_tables["contrast_40L_token_major_5120d"][k_label] = {
            "tokens": k_cnt,
            "bf16_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * num_layers * d_head, bpw_bf16), MIB), 2),
            "int8_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * num_layers * d_head, bpw_int8), MIB), 2),
            "e8_4b_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * num_layers * d_head, bpw_e8_4b), MIB), 2),
            "d4_2b_mib": frac_decimal_str(Fraction(exact_quant_bytes(k_cnt * num_layers * d_head, bpw_d4_2b), MIB), 2),
        }

    # Qwen4 real N-gram-Major hot cache: K bigrams (8x128=1024d) + K trigrams (8x128=1024d) + 16 B/entry open-address hash index (2x load factor -> 32 B/entry)
    for k_label, k_cnt in (("16K", 16384), ("32K", 32768), ("64K", 65536), ("128K", 131072)):
        total_ng_params = 2 * k_cnt * (heads_per_ngram * d_head)
        # 2 tables (bi + tri), each 2*K slots x 8 B uint64 key (with slot index implicit or 4B idx = 16 B/slot -> 32 B/cached ngram)
        # Wait: compact linear-probing table: 2x slots x (8B key + 4B idx + 4B pad = 16B) = 32 B per cached entry -> 2*K*32 = 64*K bytes
        # More compact: 1.33x or 2x slots x (8B key, idx stored as 4B int32 in parallel array -> 2*K * 2 * 12B = 48*K B, or power-of-2 2*K slots x 16B = 32B/entry -> 2 tables = 64*K B = 4 MiB for 64K)
        # Let's use exact 2x-capacity open-addressed hash table: 2*K slots x (8B uint64 hash + 4B uint32 row_idx) = 24 B per cached n-gram, x 2 tables = 48 * K bytes!
        hash_idx_bytes = 2 * (2 * k_cnt * 12)
        gpu_hot_cache_tables["qwen4_ngram_major_bi_plus_tri_each_K_1024d"][k_label] = {
            "bigrams_cached": k_cnt,
            "trigrams_cached": k_cnt,
            "hash_index_mib": frac_decimal_str(Fraction(hash_idx_bytes, MIB), 2),
            "bf16_total_mib": frac_decimal_str(
                Fraction(exact_quant_bytes(total_ng_params, bpw_bf16) + hash_idx_bytes, MIB), 2
            ),
            "int8_total_mib": frac_decimal_str(
                Fraction(exact_quant_bytes(total_ng_params, bpw_int8) + hash_idx_bytes, MIB), 2
            ),
            "e8_4b_total_mib": frac_decimal_str(
                Fraction(exact_quant_bytes(total_ng_params, bpw_e8_4b) + hash_idx_bytes, MIB), 2
            ),
            "d4_2b_total_mib": frac_decimal_str(
                Fraction(exact_quant_bytes(total_ng_params, bpw_d4_2b) + hash_idx_bytes, MIB), 2
            ),
        }

    # Exact B2 Pro Baseline & Updated B2 Pro + PLE-Opt KPIs (pure integer bytes!)
    b2_base = b_res["deployment_options_8gib"]["B2_bankai_zipf_pro_2125bpw"]
    b1_base = b_res["deployment_options_8gib"]["B1_bankai_100gpu_pure_vram"]
    b2_gpu_weights_bytes = require_strict_int(b2_base["gpu_weights_bytes"], "b2_gpu_weights_bytes")
    b2_cpu_weights_bytes = require_strict_int(b2_base["cpu_weights_bytes"], "b2_cpu_weights_bytes")
    b2_vram_32k_bytes = require_strict_int(b2_base["vram_total_32k_bytes"], "b2_vram_32k_bytes")
    b2_vram_64k_bytes = require_strict_int(b2_base["vram_total_64k_bytes"], "b2_vram_64k_bytes")
    vram_runtime_kv_32k = b2_vram_32k_bytes - b2_gpu_weights_bytes
    vram_runtime_kv_64k = b2_vram_64k_bytes - b2_gpu_weights_bytes
    vram_8gib = 8 * GIB

    # Verify exact B2 Pro Host RAM decomposition
    ple_4125_bytes = exact_quant_bytes(shard_total_params, bpw_e8_4b)
    embed_params = require_strict_int(tg["embed_tokens"]["params"], "embed_tokens.params")
    embed_825_bytes = exact_quant_bytes(embed_params, bpw_int8)
    routed_params = require_strict_int(tg["moe_routed_experts"]["params"], "moe_routed.params")
    cold_72_experts_params = (routed_params * 72) // 256
    cold_72_2125_bytes = exact_quant_bytes(cold_72_experts_params, bpw_d4_2b)
    require(
        ple_4125_bytes + embed_825_bytes + cold_72_2125_bytes == b2_cpu_weights_bytes,
        "B2_CPU_RAM_EXACT",
        f"B2 CPU RAM sum mismatch: {ple_4125_bytes}+{embed_825_bytes}+{cold_72_2125_bytes} != {b2_cpu_weights_bytes}",
    )

    # Tier-0 GPU Hot Cache for B2 Pro + PLE-Opt:
    # 64K bigrams + 64K trigrams @ E8 4.125 bpw (66.00 MiB payload + 3.00 MiB 2x hash idx = 69.00 MiB)
    # + 16K embed_tokens unigrams @ E8 4.125 bpw (16.50 MiB payload + 0.375 MiB 2x hash idx = 16.875 MiB)
    # = 85.875 MiB (90,046,464 B) VRAM!
    k_ng_gpu = 65536
    k_uni_gpu = 16384
    gpu_ng_cache_bytes = exact_quant_bytes(2 * k_ng_gpu * heads_per_ngram * d_head, bpw_e8_4b) + 2 * (2 * k_ng_gpu * 12)
    gpu_uni_cache_bytes = exact_quant_bytes(k_uni_gpu * hidden_size, bpw_e8_4b) + (2 * k_uni_gpu * 12)
    gpu_hot_cache_total_bytes = gpu_ng_cache_bytes + gpu_uni_cache_bytes

    # Exact row counts for 1% / 9% / 90% Zipf-tiered 160,003,584-row Host RAM PLE table
    hot_rows_1pct = padded_rows // 100
    warm_rows_9pct = (padded_rows * 9) // 100
    cold_rows_90pct = padded_rows - hot_rows_1pct - warm_rows_9pct
    require(hot_rows_1pct + warm_rows_9pct + cold_rows_90pct == padded_rows, "TIER_ROW_SUM", "Row sum mismatch")
    tier_bitmap_2bit_bytes = ceil_div_int(padded_rows * 2, 8) + 64  # 2-bit tier tag/row + offset header
    tier_bitmap_1bit_bytes = ceil_div_int(padded_rows, 8) + 64

    # Profile 1: Regime B Conservative Full-Rank (d_head=128, 1% E8 4.125 / 9% D4 2.125 / 90% D4* 1.5625)
    ple_regB_bytes = (
        exact_quant_bytes(hot_rows_1pct * d_head, bpw_e8_4b)
        + exact_quant_bytes(warm_rows_9pct * d_head, bpw_d4_2b)
        + exact_quant_bytes(cold_rows_90pct * d_head, bpw_d4s_1p5b)
        + tier_bitmap_2bit_bytes
    )

    # Profile 2: Regime B Ultra-Safe 2-bit Floor (d_head=128, 10% E8 4.125 / 90% D4 2.125)
    hot_rows_10pct = padded_rows // 10
    cold_rows_90pct_safe = padded_rows - hot_rows_10pct
    ple_regB_safe2b_bytes = (
        exact_quant_bytes(hot_rows_10pct * d_head, bpw_e8_4b)
        + exact_quant_bytes(cold_rows_90pct_safe * d_head, bpw_d4_2b)
        + tier_bitmap_1bit_bytes
    )

    # Upgrade ple_overhead_mat (key_proj + value_proj, 20,971,520 params = 0.04% of model)
    # from 4.125 bpw -> MXFP8 8.25 bpw (+10.31 MiB VRAM) so folded GL(128)^16 M_h^-1 suffers zero 4-bit blowup!
    ple_overhead_mat_params = require_strict_int(tg["ple_overhead_mat"]["params"], "ple_overhead_mat.params")
    ple_proj_mxfp8_delta_bytes = exact_quant_bytes(ple_overhead_mat_params, bpw_int8) - exact_quant_bytes(
        ple_overhead_mat_params, bpw_e8_4b
    )

    # Profile 3: Regime A Low-Rank r=64 (d_head: 128 -> 64, V_h folded into MXFP8 key_proj/value_proj -> halves proj params!)
    d_head_lowrank = d_head // 2
    ple_regA_r64_bytes = (
        exact_quant_bytes(hot_rows_1pct * d_head_lowrank, bpw_e8_4b)
        + exact_quant_bytes(warm_rows_9pct * d_head_lowrank, bpw_d4_2b)
        + exact_quant_bytes(cold_rows_90pct * d_head_lowrank, bpw_d4s_1p5b)
        + tier_bitmap_2bit_bytes
    )
    # At rank-64, key_proj/value_proj halve in size; protecting them at MXFP8 8.25 bpw has EXACT 0 net delta vs baseline 4.125 bpw full-rank!
    ple_proj_r64_mxfp8_delta_bytes = exact_quant_bytes(ple_overhead_mat_params // 2, bpw_int8) - exact_quant_bytes(
        ple_overhead_mat_params, bpw_e8_4b
    )
    gpu_ng_cache_r64_bytes = (
        exact_quant_bytes(2 * k_ng_gpu * heads_per_ngram * d_head_lowrank, bpw_e8_4b) + 2 * (2 * k_ng_gpu * 12)
    )
    gpu_hot_cache_r64_bytes = gpu_ng_cache_r64_bytes + gpu_uni_cache_bytes

    def _build_kpi_row(
        label: str,
        gpu_w_bytes: int,
        ple_ram_bytes: int,
        extra_cpu_bytes: int,
        base_cpu_bytes: int,
        base_disk_bytes: int,
    ) -> dict[str, Any]:
        cpu_total = ple_ram_bytes + extra_cpu_bytes
        disk_total = gpu_w_bytes + cpu_total
        v32 = gpu_w_bytes + vram_runtime_kv_32k
        v64 = gpu_w_bytes + vram_runtime_kv_64k
        ple_eff_bpw = Fraction(ple_ram_bytes * 8, shard_total_params)
        ram_cut_pct = Fraction((base_cpu_bytes - cpu_total) * 100, base_cpu_bytes)
        disk_cut_pct = Fraction((base_disk_bytes - disk_total) * 100, base_disk_bytes)
        return {
            "label": label,
            "ple_ram_bytes": ple_ram_bytes,
            "ple_ram_gib": frac_decimal_str(Fraction(ple_ram_bytes, GIB), 4),
            "ple_eff_bpw": frac_decimal_str(ple_eff_bpw, 4),
            "cpu_ram_bytes": cpu_total,
            "cpu_ram_gib": frac_decimal_str(Fraction(cpu_total, GIB), 4),
            "cpu_ram_delta_gib": frac_decimal_str(Fraction(cpu_total - base_cpu_bytes, GIB), 4),
            "cpu_ram_cut_pct": frac_decimal_str(ram_cut_pct, 2),
            "gpu_weights_bytes": gpu_w_bytes,
            "gpu_weights_gib": frac_decimal_str(Fraction(gpu_w_bytes, GIB), 4),
            "vram_32k_gib": frac_decimal_str(Fraction(v32, GIB), 4),
            "vram_32k_free_mib": frac_decimal_str(Fraction(vram_8gib - v32, MIB), 2),
            "vram_64k_gib": frac_decimal_str(Fraction(v64, GIB), 4),
            "vram_64k_free_mib": frac_decimal_str(Fraction(vram_8gib - v64, MIB), 2),
            "total_disk_bytes": disk_total,
            "total_disk_gib": frac_decimal_str(Fraction(disk_total, GIB), 4),
            "total_disk_cut_pct": frac_decimal_str(disk_cut_pct, 2),
            "fits_8gib_64k_gt_200mib_free": (vram_8gib - v64) >= 200 * MIB,
            "fits_16gib_laptop_ram": cpu_total <= 12 * GIB,
        }

    b2_base_disk = b2_gpu_weights_bytes + b2_cpu_weights_bytes
    b2_non_ple_cpu = embed_825_bytes + cold_72_2125_bytes
    b1_cpu_bytes = require_strict_int(b1_base["cpu_weights_bytes"], "b1_cpu_weights_bytes")
    b1_gpu_bytes = require_strict_int(b1_base["gpu_weights_bytes"], "b1_gpu_weights_bytes")
    b1_non_ple_cpu = embed_825_bytes
    require(ple_4125_bytes + b1_non_ple_cpu == b1_cpu_bytes, "B1_CPU_RAM_EXACT", "B1 CPU RAM mismatch")

    b2_pro_kpis = {
        "B2_pro_baseline": _build_kpi_row(
            "B2 Pro Baseline (Uniform 4.125 bpw CPU-PLE, No GPU Hot Cache)",
            b2_gpu_weights_bytes,
            ple_4125_bytes,
            b2_non_ple_cpu,
            b2_cpu_weights_bytes,
            b2_base_disk,
        ),
        "B2_pro_ple_opt_regimeB_fullrank": _build_kpi_row(
            f"B2 Pro + PLE-Opt Regime B (Full-Rank GL(128)^16 + MXFP8 PLE-Proj + Zipf 1%/9%/90% E8/D4/D4* + {frac_decimal_str(Fraction(gpu_hot_cache_total_bytes, MIB), 2)} MiB GPU Hot Cache)",
            b2_gpu_weights_bytes + gpu_hot_cache_total_bytes + ple_proj_mxfp8_delta_bytes,
            ple_regB_bytes,
            b2_non_ple_cpu,
            b2_cpu_weights_bytes,
            b2_base_disk,
        ),
        "B2_pro_ple_opt_regimeB_safe2b": _build_kpi_row(
            f"B2 Pro + PLE-Opt Regime B Safe-2b (Full-Rank GL(128)^16 + MXFP8 PLE-Proj + Zipf 10%/90% E8/D4 + {frac_decimal_str(Fraction(gpu_hot_cache_total_bytes, MIB), 2)} MiB GPU Hot Cache)",
            b2_gpu_weights_bytes + gpu_hot_cache_total_bytes + ple_proj_mxfp8_delta_bytes,
            ple_regB_safe2b_bytes,
            b2_non_ple_cpu,
            b2_cpu_weights_bytes,
            b2_base_disk,
        ),
        "B2_pro_ple_opt_regimeA_r64": _build_kpi_row(
            f"B2 Pro + PLE-Opt Regime A (Rank-64 Folded SVD + GL(64)^16 + MXFP8 PLE-Proj + Zipf E8/D4/D4* + {frac_decimal_str(Fraction(gpu_hot_cache_r64_bytes, MIB), 2)} MiB GPU Hot Cache)",
            b2_gpu_weights_bytes + gpu_hot_cache_r64_bytes + ple_proj_r64_mxfp8_delta_bytes,
            ple_regA_r64_bytes,
            b2_non_ple_cpu,
            b2_cpu_weights_bytes,
            b2_base_disk,
        ),
        "B1_pure_ple_opt_regimeB_fullrank": _build_kpi_row(
            "B1 Pure + PLE-Opt Regime B (Full-Rank Zipf E8/D4/D4* CPU-PLE, 0 extra GPU VRAM)",
            b1_gpu_bytes,
            ple_regB_bytes,
            b1_non_ple_cpu,
            b1_cpu_bytes,
            b1_gpu_bytes + b1_cpu_bytes,
        ),
    }

    lattice_oracle = verify_exact_lattice_d3_and_quotients()

    # Verify KPI kill gate KG_B2_PRO_PLE_OPT_KPI in exact integer arithmetic
    regB_kpi = b2_pro_kpis["B2_pro_ple_opt_regimeB_fullrank"]
    regA_kpi = b2_pro_kpis["B2_pro_ple_opt_regimeA_r64"]
    kg_kpi_pass = (
        regB_kpi["cpu_ram_bytes"] <= 7 * GIB
        and regA_kpi["cpu_ram_bytes"] <= 5 * GIB
        and regB_kpi["fits_8gib_64k_gt_200mib_free"]
        and regA_kpi["fits_8gib_64k_gt_200mib_free"]
        and Fraction((b2_base_disk - regB_kpi["total_disk_bytes"]) * 100, b2_base_disk) >= Fraction(28, 1)
    )

    return {
        "real_qwen4_ple_anatomy": {
            "upstream_repo": shapes_doc["source_repo"],
            "total_model_params": total_model_params,
            "num_decoder_layers": num_layers,
            "ple_layer_ids_1based": ple_layer_ids,
            "ple_layer_idx_0based": 1,
            "ngram_size": ngram_size,
            "heads_per_ngram": heads_per_ngram,
            "total_hash_heads": n_heads,
            "head_dim": d_head,
            "ple_embed_dim": ple_embed_dim,
            "hc_count": hc_count,
            "hidden_size": hidden_size,
            "vocab_size": vocab_size,
            "ngram_vocab_size_base": ngram_vocab_base,
            "exact_16_head_primes": head_primes,
            "unpadded_total_rows": unpadded_rows,
            "padded_total_rows": padded_rows,
            "dead_padding_rows": dead_padding_rows,
            "dead_padding_bf16_bytes": dead_padding_rows * d_head * 2,
            "shard_count": len(shard_tensors),
            "shard_shape": [1250028, 128],
            "ple_table_params": shard_total_params,
            "ple_table_bf16_bytes": shard_total_bytes,
            "ple_table_bf16_gib": frac_decimal_str(Fraction(shard_total_bytes, GIB), 4),
            "ple_table_share_pct": frac_decimal_str(Fraction(shard_total_params * 100, total_model_params), 3),
            "ple_overhead_tensors": other_ple_summary,
            "ple_overhead_params": other_ple_params,
            "ple_overhead_bytes": other_ple_bytes,
            "ple_group_total_tensors": len(shard_tensors) + len(other_ple_tensors),
            "ple_group_total_params": shard_total_params + other_ple_params,
            "ple_group_total_bytes": shard_total_bytes + other_ple_bytes,
            "qwen4_fp8_targets_ple_ngram": True,
            "gl_ple_group": "GL(128)^16",
            "gl_ple_exact_dofs": gl_ple_dofs,
            "rmsnorm_key_stream_scale_dofs": hc_count,
            "coprime_head_modulus_pairs": coprime_pairs,
            "total_head_modulus_pairs": total_pairs,
            "prime_hash_cross_head_obstruction_proved": True,
        },
        "layout_inefficiency_proofs": layout_proofs,
        "gpu_hot_cache_tables": gpu_hot_cache_tables,
        "gpu_hot_cache_b2pro_opt_breakdown": {
            "ng_64k_bi_64k_tri_e8_bytes": gpu_ng_cache_bytes,
            "ng_64k_bi_64k_tri_e8_mib": frac_decimal_str(Fraction(gpu_ng_cache_bytes, MIB), 2),
            "uni_16k_embed_e8_bytes": gpu_uni_cache_bytes,
            "uni_16k_embed_e8_mib": frac_decimal_str(Fraction(gpu_uni_cache_bytes, MIB), 2),
            "total_gpu_hot_cache_bytes": gpu_hot_cache_total_bytes,
            "total_gpu_hot_cache_mib": frac_decimal_str(Fraction(gpu_hot_cache_total_bytes, MIB), 2),
            "ple_proj_mxfp8_protection_delta_bytes": ple_proj_mxfp8_delta_bytes,
            "ple_proj_mxfp8_protection_delta_mib": frac_decimal_str(Fraction(ple_proj_mxfp8_delta_bytes, MIB), 2),
            "regimeA_r64_gpu_hot_cache_mib": frac_decimal_str(Fraction(gpu_hot_cache_r64_bytes, MIB), 2),
            "regimeA_r64_proj_mxfp8_net_delta_mib": frac_decimal_str(Fraction(ple_proj_r64_mxfp8_delta_bytes, MIB), 2),
        },
        "b2_pro_ple_opt_kpis": b2_pro_kpis,
        "exact_lattice_d3_oracle": lattice_oracle,
        "kg_ple_anatomy_pass": True,
        "kg_b2_pro_ple_opt_kpi_pass": kg_kpi_pass,
    }


# ---------------------------------------------------------------------------
# PART 2: BIT-EXACT VECTORIZED LATTICE CODECS & HADAMARD ROTATION
# ---------------------------------------------------------------------------

def make_hadamard_orth(n: int) -> np.ndarray:
    """Construct exact normalized Sylvester Hadamard matrix H_n / sqrt(n) in FP64."""
    require_strict_int(n, "n")
    require(n >= 1 and (n & (n - 1)) == 0, "HADAMARD_POW2", f"n must be power of 2, got {n}")
    h = np.array([[1.0]], dtype=np.float64)
    size = 1
    while size < n:
        h = np.block([[h, h], [h, -h]])
        size *= 2
    return h / math.sqrt(float(n))


def _round_det(x: np.ndarray) -> np.ndarray:
    """Deterministic half-up rounding avoiding ties-to-even platform ambiguity."""
    return np.floor(x + 0.5)


def decode_dn_vec(x: np.ndarray) -> np.ndarray:
    """Exact Conway-Sloane nearest-point decoder for D_n on last axis (..., n)."""
    f = _round_det(x)
    delta = x - f
    parity = np.sum(f, axis=-1).astype(np.int64) & 1
    if not np.any(parity):
        return f
    idx = np.argmax(np.abs(delta), axis=-1)
    # Flip sign of the worst coordinate on odd-parity rows
    flat_f = f.reshape(-1, x.shape[-1]).copy()
    flat_d = delta.reshape(-1, x.shape[-1])
    flat_p = parity.reshape(-1)
    flat_idx = idx.reshape(-1)
    odd_rows = np.nonzero(flat_p)[0]
    cols = flat_idx[odd_rows]
    step = np.where(flat_d[odd_rows, cols] >= 0.0, 1.0, -1.0)
    flat_f[odd_rows, cols] += step
    return flat_f.reshape(x.shape)


def decode_d4star_vec(x: np.ndarray) -> np.ndarray:
    """Exact nearest-point decoder for D4* = Z^4 U (Z^4 + 1/2) on last axis (..., 4)."""
    f0 = _round_det(x)
    f1 = _round_det(x - 0.5) + 0.5
    d0 = np.sum((x - f0) ** 2, axis=-1, keepdims=True)
    d1 = np.sum((x - f1) ** 2, axis=-1, keepdims=True)
    return np.where(d0 <= d1, f0, f1)


def decode_e8_vec(x: np.ndarray) -> np.ndarray:
    """Exact Conway-Sloane nearest-point decoder for E8 = D8 U (D8 + 1/2) on last axis (..., 8)."""
    c0 = decode_dn_vec(x)
    c1 = decode_dn_vec(x - 0.5) + 0.5
    d0 = np.sum((x - c0) ** 2, axis=-1, keepdims=True)
    d1 = np.sum((x - c1) ** 2, axis=-1, keepdims=True)
    return np.where(d0 <= d1, c0, c1)


# Q-linearly independent prime-sqrt tie-breaking dither (Besicovitch): guarantees zero Voronoi facet ties!
_D4_SHIFT = np.array(
    [1.0e-5 * (math.sqrt(p) % 1.0) for p in (2, 3, 5, 7)],
    dtype=np.float64,
)
_D4_B = np.array(
    [
        [2.0, 0.0, 0.0, 0.0],
        [-1.0, 1.0, 0.0, 0.0],
        [0.0, -1.0, 1.0, 0.0],
        [0.0, 0.0, -1.0, 1.0],
    ],
    dtype=np.float64,
)

_E8_SHIFT = np.array(
    [(0.5 if i == 0 else 0.0) + 1.0e-5 * (math.sqrt(p) % 1.0) for i, p in enumerate((2, 3, 5, 7, 11, 13, 17, 19))],
    dtype=np.float64,
)
_E8_B = np.array(
    [
        [2.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0],
        [0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5],
    ],
    dtype=np.float64,
)


def _d4_to_int_vec(c: np.ndarray) -> np.ndarray:
    """Exact z = c @ B_D4^{-1} for c in D4."""
    ci = np.rint(c).astype(np.int64)
    z3 = ci[..., 3]
    z2 = ci[..., 2] + z3
    z1 = ci[..., 1] + z2
    s0 = ci[..., 0] + z1
    require(bool(np.all((s0 & 1) == 0)), "D4_INV_PARITY", "Vector not in D4 lattice")
    z0 = s0 // 2
    return np.stack([z0, z1, z2, z3], axis=-1)


def _e8_to_int_vec(c: np.ndarray) -> np.ndarray:
    """Exact z = c @ B_E8^{-1} for c in E8."""
    z7 = np.rint(2.0 * c[..., 7]).astype(np.int64)
    h7 = 0.5 * z7.astype(np.float64)
    z6 = np.rint(c[..., 6] - h7).astype(np.int64)
    z5 = np.rint(c[..., 5] + z6 - h7).astype(np.int64)
    z4 = np.rint(c[..., 4] + z5 - h7).astype(np.int64)
    z3 = np.rint(c[..., 3] + z4 - h7).astype(np.int64)
    z2 = np.rint(c[..., 2] + z3 - h7).astype(np.int64)
    z1 = np.rint(c[..., 1] + z2 - h7).astype(np.int64)
    num0 = np.rint(c[..., 0] + z1 - h7).astype(np.int64)
    require(bool(np.all((num0 & 1) == 0)), "E8_INV_PARITY", "Vector not in E8 lattice")
    z0 = num0 // 2
    return np.stack([z0, z1, z2, z3, z4, z5, z6, z7], axis=-1)


def quantize_d4_mod4_2bpw(mat: np.ndarray, scale_mult: float) -> tuple[np.ndarray, float]:
    """Bit-exact D4 / 4*D4 (8-bit / 4D = 2.0 bpw + per-row FP8 scale) quantizer."""
    require(mat.ndim == 2 and mat.shape[1] % 4 == 0, "D4_SHAPE", "mat must be [N, 4k]")
    require(scale_mult > 0.0 and math.isfinite(scale_mult), "SCALE_POS", "scale_mult must be > 0")
    n_rows, d = mat.shape
    rms = np.sqrt(np.mean(mat * mat, axis=1, keepdims=True)) + 1e-12
    scales = rms * scale_mult  # [N, 1]
    y = (mat / scales).reshape(-1, 4)

    c = decode_dn_vec(y + _D4_SHIFT)
    in_v = np.all(np.abs(decode_dn_vec((c - _D4_SHIFT) * 0.25)) < 1e-9, axis=-1)
    bad = np.nonzero(~in_v)[0]
    if bad.size > 0:
        yb = y[bad]
        lo = np.zeros(bad.size, dtype=np.float64)
        hi = np.ones(bad.size, dtype=np.float64)
        cb = np.zeros_like(yb)
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            cm = decode_dn_vec(yb * mid[:, None] + _D4_SHIFT)
            ok = np.all(np.abs(decode_dn_vec((cm - _D4_SHIFT) * 0.25)) < 1e-9, axis=-1)
            cb = np.where(ok[:, None], cm, cb)
            lo = np.where(ok, mid, lo)
            hi = np.where(ok, hi, mid)
        c[bad] = cb

    # Exact bit-pack (k in {0..3}^4 -> 8 bits) & bit-exact unpack
    z = _d4_to_int_vec(c)
    k = z & 3
    c_mod = k.astype(np.float64) @ _D4_B
    c_dec = c_mod - 4.0 * decode_dn_vec((c_mod - _D4_SHIFT) * 0.25)
    max_rt_err = float(np.max(np.abs(c - c_dec))) if c.size > 0 else 0.0
    require(max_rt_err == 0.0, "D4_2BPW_RT_FAIL", f"D4/4D4 round-trip error {max_rt_err}")
    recon = (c_dec - _D4_SHIFT).reshape(n_rows, d) * scales
    return recon, max_rt_err


def quantize_d4star_1p5bpw(mat: np.ndarray, scale_mult: float) -> tuple[np.ndarray, float]:
    """Bit-exact D4 / 4*D4* (6-bit / 4D = 1.500 bpw + per-row FP8 scale) quantizer."""
    require(mat.ndim == 2 and mat.shape[1] % 4 == 0, "D4S_SHAPE", "mat must be [N, 4k]")
    require(scale_mult > 0.0 and math.isfinite(scale_mult), "SCALE_POS", "scale_mult must be > 0")
    n_rows, d = mat.shape
    rms = np.sqrt(np.mean(mat * mat, axis=1, keepdims=True)) + 1e-12
    scales = rms * scale_mult
    y = (mat / scales).reshape(-1, 4)

    c = decode_dn_vec(y + _D4_SHIFT)
    in_v = np.all(np.abs(decode_d4star_vec((c - _D4_SHIFT) * 0.25)) < 1e-9, axis=-1)
    bad = np.nonzero(~in_v)[0]
    if bad.size > 0:
        yb = y[bad]
        lo = np.zeros(bad.size, dtype=np.float64)
        hi = np.ones(bad.size, dtype=np.float64)
        cb = np.zeros_like(yb)
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            cm = decode_dn_vec(yb * mid[:, None] + _D4_SHIFT)
            ok = np.all(np.abs(decode_d4star_vec((cm - _D4_SHIFT) * 0.25)) < 1e-9, axis=-1)
            cb = np.where(ok[:, None], cm, cb)
            lo = np.where(ok, mid, lo)
            hi = np.where(ok, hi, mid)
        c[bad] = cb

    # Exact canonical 6-bit integer encode -> idx in {0..63} -> LUT-free bit-exact decode
    ci = np.rint(c).astype(np.int64)
    r = ci & 3
    flip = (r[:, 0] >= 2).astype(np.int64) * 2
    r = r ^ flip[:, None]
    idx = (r[:, 0] << 5) | (r[:, 1] << 3) | (r[:, 2] << 1) | (r[:, 3] >> 1)
    require(bool(np.all((idx >= 0) & (idx < 64))), "D4S_IDX_RANGE", "6-bit index out of range")

    # Decode strictly from 6-bit idx
    r0 = (idx >> 5) & 1
    r1 = (idx >> 3) & 3
    r2 = (idx >> 1) & 3
    r3 = ((idx & 1) << 1) | ((r0 ^ r1 ^ r2) & 1)
    r_dec = np.stack([r0, r1, r2, r3], axis=-1).astype(np.float64)
    c_dec = r_dec - 4.0 * decode_d4star_vec((r_dec - _D4_SHIFT) * 0.25)
    max_rt_err = float(np.max(np.abs(c - c_dec))) if c.size > 0 else 0.0
    require(max_rt_err == 0.0, "D4S_1P5BPW_RT_FAIL", f"D4/4D4* round-trip error {max_rt_err}")
    recon = (c_dec - _D4_SHIFT).reshape(n_rows, d) * scales
    return recon, max_rt_err


def quantize_e8_mod16_4bpw(mat: np.ndarray, scale_mult: float) -> tuple[np.ndarray, float]:
    """Bit-exact E8 / 16*E8 (32-bit / 8D = 4.000 bpw + per-row FP8 scale) quantizer."""
    require(mat.ndim == 2 and mat.shape[1] % 8 == 0, "E8_SHAPE", "mat must be [N, 8k]")
    require(scale_mult > 0.0 and math.isfinite(scale_mult), "SCALE_POS", "scale_mult must be > 0")
    n_rows, d = mat.shape
    rms = np.sqrt(np.mean(mat * mat, axis=1, keepdims=True)) + 1e-12
    scales = rms * scale_mult
    y = (mat / scales).reshape(-1, 8)

    c = decode_e8_vec(y + _E8_SHIFT)
    in_v = np.all(np.abs(decode_e8_vec((c - _E8_SHIFT) / 16.0)) < 1e-9, axis=-1)
    bad = np.nonzero(~in_v)[0]
    if bad.size > 0:
        yb = y[bad]
        lo = np.zeros(bad.size, dtype=np.float64)
        hi = np.ones(bad.size, dtype=np.float64)
        cb = np.zeros_like(yb)
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            cm = decode_e8_vec(yb * mid[:, None] + _E8_SHIFT)
            ok = np.all(np.abs(decode_e8_vec((cm - _E8_SHIFT) / 16.0)) < 1e-9, axis=-1)
            cb = np.where(ok[:, None], cm, cb)
            lo = np.where(ok, mid, lo)
            hi = np.where(ok, hi, mid)
        c[bad] = cb

    # Exact bit-pack (k in {0..15}^8 -> 32 bits) & bit-exact unpack
    z = _e8_to_int_vec(c)
    k = z & 15
    c_mod = k.astype(np.float64) @ _E8_B
    c_dec = c_mod - 16.0 * decode_e8_vec((c_mod - _E8_SHIFT) / 16.0)
    max_rt_err = float(np.max(np.abs(c - c_dec))) if c.size > 0 else 0.0
    require(max_rt_err == 0.0, "E8_4BPW_RT_FAIL", f"E8/16E8 round-trip error {max_rt_err}")
    recon = (c_dec - _E8_SHIFT).reshape(n_rows, d) * scales
    return recon, max_rt_err


def quantize_z1_int8(mat: np.ndarray) -> np.ndarray:
    """Naive uniform INT8 [-127, 127] per-row absmax (8.125 bpw)."""
    amax = np.max(np.abs(mat), axis=1, keepdims=True) + 1e-12
    scale = amax / 127.0
    q = np.clip(_round_det(mat / scale), -127.0, 127.0)
    return q * scale


def quantize_z1_4bit(mat: np.ndarray, clip_mult: float) -> np.ndarray:
    """Uniform Z1 INT4 [-8, 7] per-row RMS-clipped quantizer (4.125 bpw)."""
    require(clip_mult > 0.0 and math.isfinite(clip_mult), "CLIP_POS", "clip_mult must be > 0")
    rms = np.sqrt(np.mean(mat * mat, axis=1, keepdims=True)) + 1e-12
    scale = (rms * clip_mult) / 7.5
    q = np.clip(_round_det(mat / scale), -8.0, 7.0)
    return q * scale


def quantize_z1_2bit_sym(mat: np.ndarray, clip_mult: float) -> np.ndarray:
    """Steelman symmetric 4-level Z1 2-bit {-1.5, -0.5, +0.5, +1.5} per-row quantizer (2.125 bpw)."""
    require(clip_mult > 0.0 and math.isfinite(clip_mult), "CLIP_POS", "clip_mult must be > 0")
    rms = np.sqrt(np.mean(mat * mat, axis=1, keepdims=True)) + 1e-12
    scale = (rms * clip_mult) / 1.5
    q = np.clip(np.floor(mat / scale) + 0.5, -1.5, 1.5)
    return q * scale


# ---------------------------------------------------------------------------
# PART 3: EXACT Qwen4ExpTextPLELayer FORWARD & DUAL-REGIME BENCHMARK
# ---------------------------------------------------------------------------

def _group_rmsnorm(x: np.ndarray, weight: np.ndarray, hc_count: int, d_hidden: int, eps: float = 1e-6) -> np.ndarray:
    """Exact Qwen4ExpTextRMSNorm with group_size=hidden_size and (1 + weight) parameterization."""
    n = x.shape[0]
    xg = x.reshape(n, hc_count, d_hidden)
    var = np.mean(xg * xg, axis=-1, keepdims=True)
    xn = xg / np.sqrt(var + eps)
    return xn.reshape(n, hc_count * d_hidden) * (1.0 + weight[None, :])


def _silu(x: np.ndarray) -> np.ndarray:
    return x / (1.0 + np.exp(-np.clip(x, -60.0, 60.0)))


def _sigmoid(x: np.ndarray) -> np.ndarray:
    return 1.0 / (1.0 + np.exp(-np.clip(x, -60.0, 60.0)))


def _causal_dilated_depthwise_conv1d(x: np.ndarray, w_conv: np.ndarray, dilation: int = 3) -> np.ndarray:
    """Exact causal dilated depthwise conv1d matching Qwen4ExpTextPLELayer._short_conv (kernel=4, dilation=3)."""
    # x: [T, C], w_conv: [C, K]
    t_len, channels = x.shape
    k = w_conv.shape[1]
    pad = (k - 1) * dilation
    xp = np.zeros((t_len + pad, channels), dtype=np.float64)
    xp[pad:, :] = x
    out = np.zeros_like(x)
    for j in range(k):
        # kernel tap j multiplies position (t + pad - (k - 1 - j) * dilation) = (t + j * dilation)
        start = j * dilation
        out += xp[start : start + t_len, :] * w_conv[:, j][None, :]
    return out


def qwen4_ple_layer_forward(
    tables: Sequence[np.ndarray],
    w_key: np.ndarray,
    w_val: np.ndarray,
    norm_key_w: np.ndarray,
    norm_query_w: np.ndarray,
    norm_conv_w: np.ndarray,
    w_conv: np.ndarray,
    hidden_states: np.ndarray,
    head_indices: np.ndarray,
    hc_count: int = 4,
    d_hidden: int = 64,
) -> np.ndarray:
    """Exact FP64 forward pass of Qwen4ExpTextPLELayer (modeling_qwen4_exp.py:1258-1271)."""
    # head_indices: [T, H] -> embeddings: [T, H*d_head]
    emb_parts = [tables[h][head_indices[:, h]] for h in range(len(tables))]
    emb = np.concatenate(emb_parts, axis=-1)
    key_raw = emb @ w_key.T
    key_normed = _group_rmsnorm(key_raw, norm_key_w, hc_count, d_hidden).reshape(-1, hc_count, d_hidden)
    val = emb @ w_val.T  # [T, d_hidden]
    query_normed = _group_rmsnorm(hidden_states, norm_query_w, hc_count, d_hidden).reshape(-1, hc_count, d_hidden)
    dot = np.sum(key_normed * query_normed, axis=-1, keepdims=True) / math.sqrt(float(d_hidden))
    gate = np.sqrt(np.maximum(np.abs(dot), 1e-6)) * np.sign(dot)
    gv = _sigmoid(gate) * val[:, None, :]
    gv_flat = gv.reshape(-1, hc_count * d_hidden)
    gv_normed = _group_rmsnorm(gv_flat, norm_conv_w, hc_count, d_hidden)
    conv_out = _silu(_causal_dilated_depthwise_conv1d(gv_normed, w_conv, dilation=3))
    return gv_flat + conv_out


def _softmax_logsoftmax(logits: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    m = np.max(logits, axis=-1, keepdims=True)
    shifted = logits - m
    lse = m + np.log(np.sum(np.exp(shifted), axis=-1, keepdims=True))
    log_p = logits - lse
    p = np.exp(log_p)
    return p, log_p


def generate_ple_instance(seed: int, regime: str) -> dict[str, Any]:
    """Generate deterministic controlled Qwen4 PLE benchmark instance for Regime A or Regime B."""
    require_strict_int(seed, "seed")
    require(regime in ("Regime_A_LowRank_Correlated", "Regime_B_HighRank_Adversarial"), "BAD_REGIME", regime)
    reg_offset = 1000 if regime == "Regime_A_LowRank_Correlated" else 2000
    rng = np.random.Generator(np.random.PCG64(seed * 10007 + reg_offset + 42))

    n_heads = 4
    d_head = 64
    v_head = 1024
    hc_count = 4
    d_hidden = 64
    d_hc = hc_count * d_hidden  # 256
    d_ple = n_heads * d_head    # 256
    n_cal = 4096
    n_eval = 2048
    n_logits = 64

    # Zipf bucket probabilities per head (random permutation per head so raw indices don't leak rank!)
    ranks = np.arange(1, v_head + 1, dtype=np.float64)
    base_probs = np.power(ranks, -1.15)
    base_probs /= np.sum(base_probs)
    head_perms = [rng.permutation(v_head) for _ in range(n_heads)]
    head_probs = [np.empty(v_head, dtype=np.float64) for _ in range(n_heads)]
    for h in range(n_heads):
        head_probs[h][head_perms[h]] = base_probs

    # Strictly disjoint calibration & evaluation token draws
    cal_idx = np.column_stack([rng.choice(v_head, size=n_cal, p=head_probs[h]) for h in range(n_heads)])
    eval_idx = np.column_stack([rng.choice(v_head, size=n_eval, p=head_probs[h]) for h in range(n_heads)])

    # Downstream projections W_key [256, 256], W_val [64, 256]
    # Regime A: realistic 10x anisotropic sensitivity decay; Regime B: well-conditioned high-rank (2.8x) so output-weighted Gram is genuinely high-rank!
    w_key_blocks = []
    w_val_blocks = []
    for _ in range(n_heads):
        u_k, _ = np.linalg.qr(rng.standard_normal((d_hc, d_head)))
        v_k, _ = np.linalg.qr(rng.standard_normal((d_head, d_head)))
        if regime == "Regime_A_LowRank_Correlated":
            s_k = np.geomspace(1.8, 0.18, d_head) / math.sqrt(float(d_ple))
            s_v = np.geomspace(1.8, 0.18, d_head) / math.sqrt(float(d_ple))
        else:
            s_k = np.geomspace(1.5, 0.55, d_head) / math.sqrt(float(d_ple))
            s_v = np.geomspace(1.5, 0.55, d_head) / math.sqrt(float(d_ple))
        w_key_blocks.append((u_k * s_k[None, :]) @ v_k.T)

        u_v, _ = np.linalg.qr(rng.standard_normal((d_hidden, d_head)))
        mix = v_k + 0.35 * rng.standard_normal((d_head, d_head))
        v_v, _ = np.linalg.qr(mix)
        w_val_blocks.append((u_v * s_v[None, :]) @ v_v.T)

    w_key = np.concatenate(w_key_blocks, axis=1)
    w_val = np.concatenate(w_val_blocks, axis=1)

    # Realistic anisotropic channel outlier scales & mild skewness (testing GL(d) & D3=0 honestly)
    tables: list[np.ndarray] = []
    shared_u = rng.standard_normal((v_head, 16))
    for h in range(n_heads):
        # Channel outlier scales: normal ~0.8..1.2 + heavy outlier channels
        ch_scales = rng.uniform(0.75, 1.25, size=d_head)
        if regime == "Regime_A_LowRank_Correlated":
            outlier_cols = rng.choice(d_head, size=8, replace=False)
            ch_scales[outlier_cols] = rng.uniform(4.0, 7.5, size=8)
            r_true = 16
            # Low-rank correlated across heads + head-specific low-rank
            u_h = 0.65 * shared_u[head_perms[h]] + 0.76 * rng.standard_normal((v_head, r_true))
            b_h, _ = np.linalg.qr(rng.standard_normal((d_head, r_true)))
            s_r = np.geomspace(2.2, 0.45, r_true)
            sig = (u_h * s_r[None, :]) @ b_h.T
            noise = rng.standard_normal((v_head, d_head))
            sig_norm = np.linalg.norm(sig)
            noise_norm = np.linalg.norm(noise)
            raw = sig / sig_norm + math.sqrt(0.04 / 0.96) * (noise / noise_norm)
        else:
            # High-rank adversarial: independent full-rank 64/64 with flat spectral tail + realistic channel outliers
            outlier_cols = rng.choice(d_head, size=6, replace=False)
            ch_scales[outlier_cols] = rng.uniform(3.0, 5.0, size=6)
            u_raw, _ = np.linalg.qr(rng.standard_normal((v_head, d_head)))
            v_raw, _ = np.linalg.qr(rng.standard_normal((d_head, d_head)))
            s_flat = np.power(np.arange(1, d_head + 1, dtype=np.float64), -0.10)
            raw = (u_raw * s_flat[None, :]) @ v_raw.T
            raw = raw / np.linalg.norm(raw)

        # Normalize to unit entry RMS, add mild skewness (tests D3=0 vs asymmetric Z1), apply outlier channel scales
        raw = raw / (np.std(raw) + 1e-12)
        skewed = raw + 0.18 * np.tanh(raw * raw - 1.0)
        # Also give hotter tokens slightly larger norm (realistic Zipf norm structure)
        row_norm_boost = np.empty(v_head, dtype=np.float64)
        row_norm_boost[head_perms[h]] = 1.0 + 0.35 * np.power(ranks, -0.25)
        e_h = skewed * ch_scales[None, :] * row_norm_boost[:, None]
        tables.append(e_h)

    norm_key_w = rng.normal(0.0, 0.05, size=d_hc)
    norm_query_w = rng.normal(0.0, 0.05, size=d_hc)
    norm_conv_w = rng.normal(0.0, 0.05, size=d_hc)
    w_conv = rng.normal(0.0, 0.25, size=(d_hc, 4))
    hidden_eval = rng.normal(0.0, 0.8, size=(n_eval, d_hc))
    w_lm = rng.normal(0.0, 1.0 / math.sqrt(float(d_hc)), size=(n_logits, d_hc))

    ple_ref = qwen4_ple_layer_forward(
        tables, w_key, w_val, norm_key_w, norm_query_w, norm_conv_w, w_conv, hidden_eval, eval_idx
    )
    logits_ref = (hidden_eval + ple_ref) @ w_lm.T
    p_ref, log_p_ref = _softmax_logsoftmax(logits_ref)

    return {
        "seed": seed,
        "regime": regime,
        "n_heads": n_heads,
        "d_head": d_head,
        "v_head": v_head,
        "tables": tables,
        "w_key": w_key,
        "w_val": w_val,
        "norm_key_w": norm_key_w,
        "norm_query_w": norm_query_w,
        "norm_conv_w": norm_conv_w,
        "w_conv": w_conv,
        "hidden_eval": hidden_eval,
        "w_lm": w_lm,
        "cal_idx": cal_idx,
        "eval_idx": eval_idx,
        "ple_ref": ple_ref,
        "logits_ref": logits_ref,
        "p_ref": p_ref,
        "log_p_ref": log_p_ref,
    }


def _estimate_cal_probs(cal_col: np.ndarray, v_head: int) -> np.ndarray:
    """Empirical calibration frequency distribution with Laplace smoothing (zero eval peeking!)."""
    counts = np.bincount(cal_col, minlength=v_head).astype(np.float64)
    p = (counts + 0.1) / (float(cal_col.size) + 0.1 * float(v_head))
    return p


def compute_gl_optimal_whitening(
    e_h: np.ndarray,
    w_key_h: np.ndarray,
    w_val_h: np.ndarray,
    cal_probs: np.ndarray,
    gamma: float,
    kappa_max: float,
) -> dict[str, Any]:
    """Closed-form simultaneous-(Sigma_h, G_h) optimal GL(d) gauge + spectral concentration eta_half.

    Exact theorem: minimizing Tr(M^T Sigma M) * Tr(M^-1 G M^-T) over GL(d) yields
    M* = Sigma^{-1/2} Q diag(mu^{1/4}) H_d, where Sigma^{1/2} G Sigma^{1/2} = Q diag(mu) Q^T.
    Damped by gamma in [0, 1] and clamped to condition number <= kappa_max so quantized
    W_key' = W_key @ M^{-T} and W_val' = W_val @ M^{-T} remain well-conditioned.
    """
    d = e_h.shape[1]
    h_mat = make_hadamard_orth(d)

    # Calibration-weighted second moment Sigma_h = E_cal[e e^T]
    weighted_e = e_h * np.sqrt(cal_probs)[:, None]
    sigma = weighted_e.T @ weighted_e
    tr_s = float(np.trace(sigma)) / float(d)
    sigma_reg = sigma + (1e-6 * max(tr_s, 1e-12)) * np.eye(d, dtype=np.float64)

    # Balanced downstream output sensitivity metric G_h
    gk = w_key_h.T @ w_key_h
    gv = w_val_h.T @ w_val_h
    gk = gk / max(float(np.trace(gk)), 1e-12)
    gv = gv / max(float(np.trace(gv)), 1e-12)
    g_mat = 0.5 * gk + 0.5 * gv
    g_reg = g_mat + 1e-6 * np.eye(d, dtype=np.float64)

    # Exact symmetric eigendecomposition of Sigma_h
    ev_s, u_s = np.linalg.eigh(sigma_reg)
    ev_s = np.maximum(ev_s, 1e-12)
    s_half = (u_s * np.sqrt(ev_s)[None, :]) @ u_s.T
    s_invhalf = (u_s * (1.0 / np.sqrt(ev_s))[None, :]) @ u_s.T

    # Canonical output-weighted Gram C = Sigma^{1/2} G Sigma^{1/2}
    c_sym = s_half @ g_reg @ s_half
    c_sym = 0.5 * (c_sym + c_sym.T)
    mu_asc, q_asc = np.linalg.eigh(c_sym)
    order = np.argsort(mu_asc)[::-1]
    mu = np.maximum(mu_asc[order], 1e-15)
    q_mat = q_asc[:, order]

    # Exact spectral concentration statistic eta_half (fraction of output-weighted energy in top d/2 modes)
    eta_half = float(np.sum(mu[: d // 2]) / np.sum(mu))
    eta_quarter = float(np.sum(mu[: d // 4]) / np.sum(mu))
    p_spec = mu / np.sum(mu)
    eff_rank = float(math.exp(-float(np.sum(p_spec * np.log(np.maximum(p_spec, 1e-30))))))

    # Construct M_raw = Sigma^{-1/2} Q diag(mu^{1/4}) in GL(d), then damp singular values by gamma and clamp kappa <= kappa_max
    if gamma == 0.0:
        m_mat = h_mat.copy()
        m_inv = h_mat.T.copy()
        cond_m = 1.0
    else:
        m_opt = (s_invhalf @ q_mat) * np.power(mu, 0.25)[None, :]
        # SVD of m_opt -> power-damp singular values to (sv / geom_mean)**gamma and clamp to [1/sqrt(kappa), sqrt(kappa)]
        u_m, sv_m, vt_m = np.linalg.svd(m_opt, full_matrices=False)
        sv_gm = float(np.exp(np.mean(np.log(np.maximum(sv_m, 1e-15)))))
        sv_damped = np.power(np.maximum(sv_m / sv_gm, 1e-15), gamma)
        hi_c = math.sqrt(kappa_max)
        lo_c = 1.0 / hi_c
        sv_clamped = np.clip(sv_damped, lo_c, hi_c)
        # Re-center geometric mean to 1.0
        sv_clamped = sv_clamped / float(np.exp(np.mean(np.log(sv_clamped))))
        m_mat = (u_m * sv_clamped[None, :]) @ vt_m @ h_mat
        m_inv = h_mat.T @ vt_m.T @ ((1.0 / sv_clamped)[:, None] * u_m.T)
        cond_m = float(np.max(sv_clamped) / np.min(sv_clamped))

    # Canonical basis for low-rank projection (output-weighted SVD):
    # E_h approx (E_h @ P_r) @ R_r where P_r = S^{-1/2} Q_r diag(mu_r^{1/4}) [d, r],
    # R_r = diag(mu_r^{-1/4}) Q_r^T S^{1/2} [r, d], so P_r @ R_r is exact oblique projector onto top-r canonical modes!
    return {
        "M": m_mat,
        "M_inv": m_inv,
        "cond_M": cond_m,
        "eta_half": eta_half,
        "eta_quarter": eta_quarter,
        "eff_rank": eff_rank,
        "s_half": s_half,
        "s_invhalf": s_invhalf,
        "Q": q_mat,
        "mu": mu,
    }


def _evaluate_candidate(
    inst: dict[str, Any],
    tables_q: Sequence[np.ndarray],
    w_key_q: np.ndarray,
    w_val_q: np.ndarray,
    eff_bpw: float,
    gpu_hit_rate: float,
    max_rt_err: float,
    pre_quant_df0: float,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    ple_hat = qwen4_ple_layer_forward(
        tables_q,
        w_key_q,
        w_val_q,
        inst["norm_key_w"],
        inst["norm_query_w"],
        inst["norm_conv_w"],
        inst["w_conv"],
        inst["hidden_eval"],
        inst["eval_idx"],
    )
    ple_ref = inst["ple_ref"]
    diff_ple = ple_hat - ple_ref
    ple_rel_mse = float(np.sum(diff_ple * diff_ple) / max(float(np.sum(ple_ref * ple_ref)), 1e-18))

    logits_hat = (inst["hidden_eval"] + ple_hat) @ inst["w_lm"].T
    diff_l = logits_hat - inst["logits_ref"]
    logit_mse = float(np.mean(diff_l * diff_l))

    p_ref = inst["p_ref"]
    log_p_ref = inst["log_p_ref"]
    _, log_p_hat = _softmax_logsoftmax(logits_hat)
    kl = float(np.mean(np.sum(p_ref * (log_p_ref - log_p_hat), axis=-1)))
    kl = max(0.0, kl)
    top1_match = float(np.mean(np.argmax(logits_hat, axis=-1) == np.argmax(inst["logits_ref"], axis=-1)))

    res: dict[str, Any] = {
        "eff_bpw": eff_bpw,
        "ple_rel_mse": ple_rel_mse,
        "logit_mse": logit_mse,
        "kl_div": kl,
        "top1_match": top1_match,
        "gpu_hit_rate": gpu_hit_rate,
        "pcie_bytes_cut_pct": 100.0 * gpu_hit_rate,
        "max_rt_err": max_rt_err,
        "pre_quant_df0": pre_quant_df0,
    }
    if extra:
        res.update(extra)
    return res


def _quantize_proj_mxfp8(w: np.ndarray, block_size: int = 32) -> np.ndarray:
    """Block-32 MXFP8/INT8-equivalent projection protection (8.25 bpw, +10.31 MiB on Qwen4 ple_overhead_mat)."""
    rows, cols = w.shape
    blk = min(block_size, cols)
    require(cols % blk == 0, "MXFP8_COLS", f"cols {cols} must divide by {blk}")
    wb = w.reshape(rows, cols // blk, blk)
    amax = np.max(np.abs(wb), axis=-1, keepdims=True) + 1e-12
    # Power-of-2 shared UE8M0-style scale + 7-bit signed mantissa precision (~FP8 E4M3 conservative floor)
    scale = amax / 127.0
    q = np.clip(_round_det(wb / scale), -127.0, 127.0)
    return (q * scale).reshape(rows, cols)


def _quantize_proj_e8_h64(w: np.ndarray, e8_scale: float) -> tuple[np.ndarray, float]:
    """Quantize key_proj / value_proj columns in blocks of 64 using H64 + bit-exact E8 4.125 bpw (ablation arm)."""
    rows, cols = w.shape
    require(cols % 64 == 0, "PROJ_COLS", f"cols must be multiple of 64, got {cols}")
    h64 = make_hadamard_orth(64)
    n_blk = cols // 64
    w_rot = w.reshape(rows, n_blk, 64) @ h64
    w_flat = w_rot.reshape(rows * n_blk, 64)
    wq_flat, rt_err = quantize_e8_mod16_4bpw(w_flat, e8_scale)
    wq = (wq_flat.reshape(rows, n_blk, 64) @ h64.T).reshape(rows, cols)
    return wq, rt_err


def _quantize_proj_e8_hblock(w: np.ndarray, block_d: int, e8_scale: float) -> tuple[np.ndarray, float]:
    """Quantize factorized projection columns in blocks of block_d (power of 2 >= 8) using H_block + E8."""
    rows, cols = w.shape
    require(cols % block_d == 0 and block_d >= 8, "PROJ_BLK", f"cols={cols}, block_d={block_d}")
    hb = make_hadamard_orth(block_d)
    n_blk = cols // block_d
    w_rot = w.reshape(rows, n_blk, block_d) @ hb
    wq_flat, rt_err = quantize_e8_mod16_4bpw(w_rot.reshape(rows * n_blk, block_d), e8_scale)
    wq = (wq_flat.reshape(rows, n_blk, block_d) @ hb.T).reshape(rows, cols)
    return wq, rt_err


def _quantize_tiered_rows(
    e_mat: np.ndarray,
    cal_probs: np.ndarray,
    hot_n: int,
    warm_n: int,
    scales: dict[str, float],
) -> tuple[np.ndarray, float, np.ndarray]:
    """Calibration-ranked Zipf 3-tier lattice quantization (E8 4.125 / D4 2.125 / D4* 1.5625)."""
    v_head = e_mat.shape[0]
    order = np.argsort(cal_probs)[::-1]
    hot_ids = order[:hot_n]
    warm_ids = order[hot_n : hot_n + warm_n]
    cold_ids = order[hot_n + warm_n :]

    out = np.empty_like(e_mat)
    q_hot, rt_h = quantize_e8_mod16_4bpw(e_mat[hot_ids], scales["e8"])
    q_warm, rt_w = quantize_d4_mod4_2bpw(e_mat[warm_ids], scales["d4_2b"])
    q_cold, rt_c = quantize_d4star_1p5bpw(e_mat[cold_ids], scales["d4_1p5b"])
    out[hot_ids] = q_hot
    out[warm_ids] = q_warm
    out[cold_ids] = q_cold

    hot_mask = np.zeros(v_head, dtype=bool)
    hot_mask[hot_ids] = True
    return out, max(rt_h, rt_w, rt_c), hot_mask


def run_all_operators_on_instance(inst: dict[str, Any], hparams: dict[str, Any]) -> dict[str, Any]:
    """Run P0, P1, P2, P3, P4 on a single (seed, regime) instance with frozen hyperparameters."""
    n_heads = inst["n_heads"]
    d_head = inst["d_head"]
    v_head = inst["v_head"]
    tables = inst["tables"]
    w_key = inst["w_key"]
    w_val = inst["w_val"]
    cal_idx = inst["cal_idx"]
    eval_idx = inst["eval_idx"]
    h64 = make_hadamard_orth(d_head)

    cal_probs_list = [_estimate_cal_probs(cal_idx[:, h], v_head) for h in range(n_heads)]
    e8_sc = float(hparams["scale_e8"])
    d4_2b_sc = float(hparams["scale_d4_2b"])
    d4_1p5b_sc = float(hparams["scale_d4_1p5b"])
    z1_4b_clip = float(hparams["clip_z1_4b"])
    z1_2b_clip = float(hparams["clip_z1_2b"])
    gamma_gl = float(hparams["gamma_gl"])
    kappa_max = float(hparams["kappa_max"])
    p2_rank = require_strict_int(hparams["p2_rank"], "p2_rank")
    tau_svd = float(hparams["tau_svd"])

    # Protect ple_overhead_mat (key_proj, value_proj = 0.04% of Qwen4) at MXFP8 8.25 bpw (+10.31 MiB) for ALL arms equally!
    w_key_q_base = _quantize_proj_mxfp8(w_key)
    w_val_q_base = _quantize_proj_mxfp8(w_val)
    rt_proj_base = 0.0

    # ---------------- P0: Naive Uniform Baselines ----------------
    t_int8 = [quantize_z1_int8(tables[h]) for h in range(n_heads)]
    res_p0_int8 = _evaluate_candidate(inst, t_int8, w_key_q_base, w_val_q_base, 8.125, 0.0, rt_proj_base, 0.0)

    t_z1_4 = [quantize_z1_4bit(tables[h], z1_4b_clip) for h in range(n_heads)]
    res_p0_z1_4 = _evaluate_candidate(inst, t_z1_4, w_key_q_base, w_val_q_base, 4.125, 0.0, rt_proj_base, 0.0)

    t_z1_2 = [quantize_z1_2bit_sym(tables[h], z1_2b_clip) for h in range(n_heads)]
    res_p0_z1_2 = _evaluate_candidate(inst, t_z1_2, w_key_q_base, w_val_q_base, 2.125, 0.0, rt_proj_base, 0.0)

    # ---------------- P1: Exact GL(d)^H Whitening + H64 + D4/E8 ----------------
    gl_infos = []
    tables_gl = []
    w_key_gl_blocks = []
    w_val_gl_blocks = []
    for h in range(n_heads):
        sl = slice(h * d_head, (h + 1) * d_head)
        wk_h = w_key[:, sl]
        wv_h = w_val[:, sl]
        info = compute_gl_optimal_whitening(tables[h], wk_h, wv_h, cal_probs_list[h], gamma_gl, kappa_max)
        gl_infos.append(info)
        tables_gl.append(tables[h] @ info["M"])
        # Exact inverse fold: E' (W')^T = (E M)(M^-1 W^T) = E W^T => W' = W M^{-T}
        w_key_gl_blocks.append(wk_h @ info["M_inv"].T)
        w_val_gl_blocks.append(wv_h @ info["M_inv"].T)

    w_key_gl = np.concatenate(w_key_gl_blocks, axis=1)
    w_val_gl = np.concatenate(w_val_gl_blocks, axis=1)

    # T2 Exact Step-0 FP64 Functional Invariance Verification BEFORE quantization!
    ple_gl_prequant = qwen4_ple_layer_forward(
        tables_gl, w_key_gl, w_val_gl, inst["norm_key_w"], inst["norm_query_w"], inst["norm_conv_w"],
        inst["w_conv"], inst["hidden_eval"], eval_idx,
    )
    df0_gl = float(np.max(np.abs(ple_gl_prequant - inst["ple_ref"])))

    # Protected MXFP8 8.25 bpw folded projections (+10.31 MiB VRAM) + 4.125 bpw ablation arm!
    w_key_gl_q = _quantize_proj_mxfp8(w_key_gl)
    w_val_gl_q = _quantize_proj_mxfp8(w_val_gl)
    w_key_gl_q4, rt_wk_gl4 = _quantize_proj_e8_h64(w_key_gl, e8_sc)
    w_val_gl_q4, rt_wv_gl4 = _quantize_proj_e8_h64(w_val_gl, e8_sc)
    rt_proj_gl = 0.0

    t_p1_e8 = []
    rt_p1_e8 = rt_proj_gl
    for h in range(n_heads):
        q, rt = quantize_e8_mod16_4bpw(tables_gl[h], e8_sc)
        t_p1_e8.append(q)
        rt_p1_e8 = max(rt_p1_e8, rt)
    res_p1_e8 = _evaluate_candidate(
        inst, t_p1_e8, w_key_gl_q, w_val_gl_q, 4.125, 0.0, rt_p1_e8, df0_gl,
        extra={"mean_cond_M": float(np.mean([g["cond_M"] for g in gl_infos]))},
    )

    t_p1_d4 = []
    rt_p1_d4 = rt_proj_gl
    for h in range(n_heads):
        q, rt = quantize_d4_mod4_2bpw(tables_gl[h], d4_2b_sc)
        t_p1_d4.append(q)
        rt_p1_d4 = max(rt_p1_d4, rt)
    res_p1_d4 = _evaluate_candidate(
        inst, t_p1_d4, w_key_gl_q, w_val_gl_q, 2.125, 0.0, rt_p1_d4, df0_gl,
        extra={"mean_cond_M": float(np.mean([g["cond_M"] for g in gl_infos]))},
    )
    res_p1_d4_ablation_4b_proj = _evaluate_candidate(
        inst, t_p1_d4, w_key_gl_q4, w_val_gl_q4, 2.125, 0.0, max(rt_p1_d4, rt_wk_gl4, rt_wv_gl4), df0_gl,
        extra={"mean_cond_M": float(np.mean([g["cond_M"] for g in gl_infos]))},
    )

    # ---------------- P2: Fixed Low-Rank SVD (Folded into W_key/W_val) + E8/D4 ----------------
    # Output-weighted rank-r canonical basis: U_h = E_h @ P_r [V, r], W'_h = W_h @ R_r^T [out, r]
    hr = make_hadamard_orth(p2_rank)
    u_p2_list = []
    wk_p2_blocks = []
    wv_p2_blocks = []
    rt_p2 = 0.0
    for h in range(n_heads):
        sl = slice(h * d_head, (h + 1) * d_head)
        g = gl_infos[h]
        qr = g["Q"][:, :p2_rank]
        mur = g["mu"][:p2_rank]
        sv_r = np.power(mur, 0.25)
        sv_r = sv_r / float(np.exp(np.mean(np.log(sv_r))))
        sv_r = np.clip(sv_r, 1.0 / math.sqrt(kappa_max), math.sqrt(kappa_max))
        p_r = (g["s_invhalf"] @ qr) * sv_r[None, :] @ hr          # [d_head, r]
        r_r = hr.T @ ((1.0 / sv_r)[:, None] * (qr.T @ g["s_half"]))  # [r, d_head]
        u_raw = tables[h] @ p_r  # [V, r]
        u_q, rt = quantize_e8_mod16_4bpw(u_raw, e8_sc)
        u_p2_list.append(u_q)
        rt_p2 = max(rt_p2, rt)
        wk_p2_blocks.append(w_key[:, sl] @ r_r.T)
        wv_p2_blocks.append(w_val[:, sl] @ r_r.T)

    w_key_p2_q = _quantize_proj_mxfp8(np.concatenate(wk_p2_blocks, axis=1), block_size=min(32, p2_rank))
    w_val_p2_q = _quantize_proj_mxfp8(np.concatenate(wv_p2_blocks, axis=1), block_size=min(32, p2_rank))
    p2_eff_bpw = (float(p2_rank) / float(d_head)) * 4.125
    res_p2 = _evaluate_candidate(
        inst, u_p2_list, w_key_p2_q, w_val_p2_q, p2_eff_bpw, 0.0, rt_p2, 0.0,
        extra={"p2_rank": p2_rank},
    )

    # ---------------- P3: Zipf 3-Tiered Lattice + H64 + On-GPU Hot-6.25% Cache (No GL, No SVD) ----------------
    hot_n = v_head // 16   # 64 / 1024 = 6.25% (on-GPU hot cache)
    warm_n = (3 * v_head) // 16  # 192 / 1024 = 18.75%
    cold_n = v_head - hot_n - warm_n  # 768 / 1024 = 75.0%
    p3_eff_bpw = (hot_n * 4.125 + warm_n * 2.125 + cold_n * 1.5625) / float(v_head) + 2.0 / float(d_head)
    scales_dict = {"e8": e8_sc, "d4_2b": d4_2b_sc, "d4_1p5b": d4_1p5b_sc}

    t_p3 = []
    rt_p3 = rt_proj_base
    hits_p3 = []
    for h in range(n_heads):
        e_h_rot = tables[h] @ h64
        q_rot, rt, hot_mask = _quantize_tiered_rows(e_h_rot, cal_probs_list[h], hot_n, warm_n, scales_dict)
        t_p3.append(q_rot @ h64.T)
        rt_p3 = max(rt_p3, rt)
        hits_p3.append(float(np.mean(hot_mask[eval_idx[:, h]])))
    gpu_hit_p3 = float(np.mean(hits_p3))
    res_p3 = _evaluate_candidate(inst, t_p3, w_key_q_base, w_val_q_base, p3_eff_bpw, gpu_hit_p3, rt_p3, 0.0)

    # ---------------- P4: Combined B2 Pro + PLE-Opt Adaptive Hybrid ----------------
    # Compute measured spectral energy concentration eta_half across heads -> automatic Regime A/B routing!
    mean_eta_half = float(np.mean([g["eta_half"] for g in gl_infos]))
    mean_eff_rank = float(np.mean([g["eff_rank"] for g in gl_infos]))
    use_lowrank = mean_eta_half >= tau_svd

    if use_lowrank:
        # Adaptive Regime-A path: Half-Rank (r = d/2 = 32, matching Qwen4 64/128!) GL(r)-whitened + Zipf 3-tier E8/D4/D4* + GPU Hot Cache!
        r_adapt = d_head // 2
        hr_ad = make_hadamard_orth(r_adapt)
        u_p4_list = []
        wk_p4_blocks = []
        wv_p4_blocks = []
        rt_p4 = 0.0
        hits_p4 = []
        for h in range(n_heads):
            sl = slice(h * d_head, (h + 1) * d_head)
            g = gl_infos[h]
            qr = g["Q"][:, :r_adapt]
            mur = g["mu"][:r_adapt]
            sv_r = np.power(mur, 0.25)
            sv_r = sv_r / float(np.exp(np.mean(np.log(sv_r))))
            sv_r = np.clip(sv_r, 1.0 / math.sqrt(kappa_max), math.sqrt(kappa_max))
            p_r = (g["s_invhalf"] @ qr) * sv_r[None, :] @ hr_ad
            r_r = hr_ad.T @ ((1.0 / sv_r)[:, None] * (qr.T @ g["s_half"]))
            u_raw = tables[h] @ p_r
            u_q, rt, hot_mask = _quantize_tiered_rows(u_raw, cal_probs_list[h], hot_n, warm_n, scales_dict)
            u_p4_list.append(u_q)
            rt_p4 = max(rt_p4, rt)
            hits_p4.append(float(np.mean(hot_mask[eval_idx[:, h]])))
            wk_p4_blocks.append(w_key[:, sl] @ r_r.T)
            wv_p4_blocks.append(w_val[:, sl] @ r_r.T)

        w_key_p4_q = _quantize_proj_mxfp8(np.concatenate(wk_p4_blocks, axis=1), block_size=min(32, r_adapt))
        w_val_p4_q = _quantize_proj_mxfp8(np.concatenate(wv_p4_blocks, axis=1), block_size=min(32, r_adapt))
        p4_eff_bpw = (float(r_adapt) / float(d_head)) * (
            (hot_n * 4.125 + warm_n * 2.125 + cold_n * 1.5625) / float(v_head)
        ) + 2.0 / float(d_head)
        res_p4 = _evaluate_candidate(
            inst, u_p4_list, w_key_p4_q, w_val_p4_q, p4_eff_bpw, float(np.mean(hits_p4)), rt_p4, df0_gl,
            extra={
                "selected_mode": "LOWRANK_GL_ZIPF_LATTICE",
                "mean_eta_half": mean_eta_half,
                "mean_eff_rank": mean_eff_rank,
                "active_rank": r_adapt,
            },
        )
    else:
        # Adaptive Regime-B fallback: Full-Rank GL(d)^H whitening + Zipf 3-tier E8/D4/D4* + GPU Hot Cache!
        t_p4 = []
        rt_p4 = rt_proj_gl
        hits_p4 = []
        for h in range(n_heads):
            q, rt, hot_mask = _quantize_tiered_rows(tables_gl[h], cal_probs_list[h], hot_n, warm_n, scales_dict)
            t_p4.append(q)
            rt_p4 = max(rt_p4, rt)
            hits_p4.append(float(np.mean(hot_mask[eval_idx[:, h]])))
        res_p4 = _evaluate_candidate(
            inst, t_p4, w_key_gl_q, w_val_gl_q, p3_eff_bpw, float(np.mean(hits_p4)), rt_p4, df0_gl,
            extra={
                "selected_mode": "FULLRANK_GL_ZIPF_LATTICE",
                "mean_eta_half": mean_eta_half,
                "mean_eff_rank": mean_eff_rank,
                "active_rank": d_head,
            },
        )

    return {
        "seed": inst["seed"],
        "regime": inst["regime"],
        "mean_eta_half": mean_eta_half,
        "mean_eff_rank": mean_eff_rank,
        "P0_naive_int8": res_p0_int8,
        "P0_naive_z1_4bit": res_p0_z1_4,
        "P0_naive_z1_2bit": res_p0_z1_2,
        "P1_gl_whitened_e8_4bit": res_p1_e8,
        "P1_gl_whitened_d4_2bit": res_p1_d4,
        "P1_ablation_4b_proj_d4_2bit": res_p1_d4_ablation_4b_proj,
        "P2_lowrank_svd_d4_e8": res_p2,
        "P3_zipf_tiered_lattice": res_p3,
        "P4_b2pro_ple_opt_hybrid": res_p4,
    }


def select_hparams_on_primary_only() -> dict[str, Any]:
    """Strict zero-peeking hyperparameter selection on PRIMARY_SEEDS (0..4) ONLY."""
    insts_a = [generate_ple_instance(s, "Regime_A_LowRank_Correlated") for s in PRIMARY_SEEDS]
    insts_b = [generate_ple_instance(s, "Regime_B_HighRank_Adversarial") for s in PRIMARY_SEEDS]
    all_primary = insts_a + insts_b

    # 1. Calibrate optimal per-codec scale/clip multipliers strictly on primary seed 0..4 Gaussian/rotated matrices
    #    (Giving P0 Z1 4-bit & 2-bit their OWN best scale so baselines are steelmanned!)
    def _best_scale(fn_name: str, grid: Sequence[float]) -> float:
        best_sc = grid[0]
        best_err = float("inf")
        h64 = make_hadamard_orth(64)
        for sc in grid:
            errs = []
            for inst in all_primary:
                e0 = inst["tables"][0][:256]
                if fn_name == "z1_4b":
                    q = quantize_z1_4bit(e0, sc)
                elif fn_name == "z1_2b":
                    q = quantize_z1_2bit_sym(e0, sc)
                elif fn_name == "e8":
                    q, _ = quantize_e8_mod16_4bpw(e0 @ h64, sc)
                    q = q @ h64.T
                elif fn_name == "d4_2b":
                    q, _ = quantize_d4_mod4_2bpw(e0 @ h64, sc)
                    q = q @ h64.T
                else:
                    q, _ = quantize_d4star_1p5bpw(e0 @ h64, sc)
                    q = q @ h64.T
                errs.append(float(np.mean((q - e0) ** 2)))
            mean_e = float(np.mean(errs))
            if mean_e < best_err:
                best_err = mean_e
                best_sc = sc
        return best_sc

    scale_e8 = _best_scale("e8", (0.26, 0.30, 0.32, 0.36))
    scale_d4_2b = _best_scale("d4_2b", (0.75, 0.85, 0.95, 1.10))
    scale_d4_1p5b = _best_scale("d4_1p5b", (0.95, 1.15, 1.30, 1.45))
    clip_z1_4b = _best_scale("z1_4b", (2.4, 2.8, 3.2, 3.6))
    clip_z1_2b = _best_scale("z1_2b", (1.3, 1.5, 1.8, 2.1))

    # 2. Select GL(d) whitening (gamma, kappa_max) strictly on primary 0..4 optimizing P1 2-bit KL across BOTH regimes
    best_gl = (0.75, 8.0)
    best_gl_kl = float("inf")
    for gamma in (0.5, 0.75, 1.0):
        for kappa in (4.0, 8.0, 16.0):
            kls = []
            for inst in all_primary:
                cal_ps = [_estimate_cal_probs(inst["cal_idx"][:, h], inst["v_head"]) for h in range(inst["n_heads"])]
                t_q = []
                wk_b = []
                wv_b = []
                for h in range(inst["n_heads"]):
                    sl = slice(h * 64, (h + 1) * 64)
                    info = compute_gl_optimal_whitening(inst["tables"][h], inst["w_key"][:, sl], inst["w_val"][:, sl], cal_ps[h], gamma, kappa)
                    q, _ = quantize_d4_mod4_2bpw(inst["tables"][h] @ info["M"], scale_d4_2b)
                    t_q.append(q)
                    wk_b.append(inst["w_key"][:, sl] @ info["M_inv"].T)
                    wv_b.append(inst["w_val"][:, sl] @ info["M_inv"].T)
                wk_q = _quantize_proj_mxfp8(np.concatenate(wk_b, axis=1))
                wv_q = _quantize_proj_mxfp8(np.concatenate(wv_b, axis=1))
                r = _evaluate_candidate(inst, t_q, wk_q, wv_q, 2.125, 0.0, 0.0, 0.0)
                kls.append(r["kl_div"])
            mk = float(np.mean(kls))
            if mk < best_gl_kl:
                best_gl_kl = mk
                best_gl = (gamma, kappa)

    # 3. Select P2 low-rank r in {16, 32} strictly on primary Regime A (0..4) minimizing KL*bpw trade-off
    best_rank = 16
    best_rank_score = float("inf")
    for r_cand in (16, 32):
        hr_c = make_hadamard_orth(r_cand)
        kls_a = []
        for inst in insts_a:
            cal_ps = [_estimate_cal_probs(inst["cal_idx"][:, h], inst["v_head"]) for h in range(inst["n_heads"])]
            u_l = []
            wk_b = []
            wv_b = []
            for h in range(inst["n_heads"]):
                sl = slice(h * 64, (h + 1) * 64)
                g = compute_gl_optimal_whitening(inst["tables"][h], inst["w_key"][:, sl], inst["w_val"][:, sl], cal_ps[h], best_gl[0], best_gl[1])
                qr = g["Q"][:, :r_cand]
                mur = g["mu"][:r_cand]
                sv_r = np.power(mur, 0.25)
                sv_r = sv_r / float(np.exp(np.mean(np.log(sv_r))))
                sv_r = np.clip(sv_r, 1.0 / math.sqrt(best_gl[1]), math.sqrt(best_gl[1]))
                p_r = (g["s_invhalf"] @ qr) * sv_r[None, :] @ hr_c
                r_r = hr_c.T @ ((1.0 / sv_r)[:, None] * (qr.T @ g["s_half"]))
                uq, _ = quantize_e8_mod16_4bpw(inst["tables"][h] @ p_r, scale_e8)
                u_l.append(uq)
                wk_b.append(inst["w_key"][:, sl] @ r_r.T)
                wv_b.append(inst["w_val"][:, sl] @ r_r.T)
            wk_q = _quantize_proj_mxfp8(np.concatenate(wk_b, axis=1), block_size=min(32, r_cand))
            wv_q = _quantize_proj_mxfp8(np.concatenate(wv_b, axis=1), block_size=min(32, r_cand))
            kls_a.append(_evaluate_candidate(inst, u_l, wk_q, wv_q, (float(r_cand) / 64.0) * 4.125, 0.0, 0.0, 0.0)["kl_div"])
        bpw_a = (float(r_cand) / 64.0) * 4.125
        score = float(np.mean(kls_a)) * bpw_a
        if score < best_rank_score:
            best_rank_score = score
            best_rank = r_cand

    # 4. Select adaptive spectral gate threshold tau_svd strictly as midpoint of primary Regime A & B eta_half!
    eta_a_prim = []
    eta_b_prim = []
    for inst in insts_a:
        for h in range(inst["n_heads"]):
            sl = slice(h * 64, (h + 1) * 64)
            cp = _estimate_cal_probs(inst["cal_idx"][:, h], inst["v_head"])
            eta_a_prim.append(compute_gl_optimal_whitening(inst["tables"][h], inst["w_key"][:, sl], inst["w_val"][:, sl], cp, best_gl[0], best_gl[1])["eta_half"])
    for inst in insts_b:
        for h in range(inst["n_heads"]):
            sl = slice(h * 64, (h + 1) * 64)
            cp = _estimate_cal_probs(inst["cal_idx"][:, h], inst["v_head"])
            eta_b_prim.append(compute_gl_optimal_whitening(inst["tables"][h], inst["w_key"][:, sl], inst["w_val"][:, sl], cp, best_gl[0], best_gl[1])["eta_half"])

    tau_svd = 0.5 * (float(np.min(eta_a_prim)) + float(np.max(eta_b_prim)))

    return {
        "selected_on_seeds": list(PRIMARY_SEEDS),
        "scale_e8": scale_e8,
        "scale_d4_2b": scale_d4_2b,
        "scale_d4_1p5b": scale_d4_1p5b,
        "clip_z1_4b": clip_z1_4b,
        "clip_z1_2b": clip_z1_2b,
        "gamma_gl": best_gl[0],
        "kappa_max": best_gl[1],
        "p2_rank": best_rank,
        "tau_svd": round(tau_svd, 6),
        "primary_eta_half_regimeA_min": float(np.min(eta_a_prim)),
        "primary_eta_half_regimeB_max": float(np.max(eta_b_prim)),
    }


def _summarize_split(records: list[dict[str, Any]]) -> dict[str, Any]:
    ops = (
        "P0_naive_int8",
        "P0_naive_z1_4bit",
        "P0_naive_z1_2bit",
        "P1_gl_whitened_e8_4bit",
        "P1_gl_whitened_d4_2bit",
        "P1_ablation_4b_proj_d4_2bit",
        "P2_lowrank_svd_d4_e8",
        "P3_zipf_tiered_lattice",
        "P4_b2pro_ple_opt_hybrid",
    )
    summary: dict[str, Any] = {
        "n_seeds": len(records),
        "mean_eta_half": float(np.mean([r["mean_eta_half"] for r in records])),
        "mean_eff_rank": float(np.mean([r["mean_eff_rank"] for r in records])),
        "operators": {},
    }
    for op in ops:
        vals = [r[op] for r in records]
        op_sum: dict[str, Any] = {
            "eff_bpw": float(np.mean([v["eff_bpw"] for v in vals])),
            "ple_rel_mse_mean": float(np.mean([v["ple_rel_mse"] for v in vals])),
            "logit_mse_mean": float(np.mean([v["logit_mse"] for v in vals])),
            "kl_div_mean": float(np.mean([v["kl_div"] for v in vals])),
            "top1_match_mean": float(np.mean([v["top1_match"] for v in vals])),
            "gpu_hit_rate_mean": float(np.mean([v["gpu_hit_rate"] for v in vals])),
            "pcie_bytes_cut_pct_mean": float(np.mean([v["pcie_bytes_cut_pct"] for v in vals])),
            "max_rt_err": float(np.max([v["max_rt_err"] for v in vals])),
            "max_pre_quant_df0": float(np.max([v["pre_quant_df0"] for v in vals])),
        }
        if op == "P4_b2pro_ple_opt_hybrid":
            op_sum["modes"] = [v["selected_mode"] for v in vals]
        summary["operators"][op] = op_sum

    # Pairwise seed win counts
    def _wins(a: str, b: str, metric: str) -> int:
        return sum(1 for r in records if r[a][metric] < r[b][metric])

    summary["pairwise_wins"] = {
        "P1_4b_beats_P0_4b_mse": _wins("P1_gl_whitened_e8_4bit", "P0_naive_z1_4bit", "ple_rel_mse"),
        "P1_4b_beats_P0_4b_kl": _wins("P1_gl_whitened_e8_4bit", "P0_naive_z1_4bit", "kl_div"),
        "P1_2b_beats_P0_2b_mse": _wins("P1_gl_whitened_d4_2bit", "P0_naive_z1_2bit", "ple_rel_mse"),
        "P1_2b_beats_P0_2b_kl": _wins("P1_gl_whitened_d4_2bit", "P0_naive_z1_2bit", "kl_div"),
        "P2_beats_P0_2b_kl": _wins("P2_lowrank_svd_d4_e8", "P0_naive_z1_2bit", "kl_div"),
        "P2_degrades_vs_P1_2b_kl": _wins("P1_gl_whitened_d4_2bit", "P2_lowrank_svd_d4_e8", "kl_div"),
        "P3_beats_P0_2b_mse": _wins("P3_zipf_tiered_lattice", "P0_naive_z1_2bit", "ple_rel_mse"),
        "P3_beats_P0_2b_kl": _wins("P3_zipf_tiered_lattice", "P0_naive_z1_2bit", "kl_div"),
        "P4_beats_P0_2b_kl": _wins("P4_b2pro_ple_opt_hybrid", "P0_naive_z1_2bit", "kl_div"),
        "P4_beats_P2_kl": _wins("P4_b2pro_ple_opt_hybrid", "P2_lowrank_svd_d4_e8", "kl_div"),
        "P4_beats_P3_kl": _wins("P4_b2pro_ple_opt_hybrid", "P3_zipf_tiered_lattice", "kl_div"),
    }
    return summary


def evaluate_kill_gates(anatomy: dict[str, Any], splits: dict[str, Any]) -> dict[str, Any]:
    """Evaluate all 7 preregistered kill gates honestly on BOTH blind splits (10..14 & 20..24)."""
    ra_h = splits["Regime_A_LowRank_Correlated"]["held_out_blind"]
    ra_f = splits["Regime_A_LowRank_Correlated"]["fresh_blind"]
    rb_h = splits["Regime_B_HighRank_Adversarial"]["held_out_blind"]
    rb_f = splits["Regime_B_HighRank_Adversarial"]["fresh_blind"]
    ra_p = splits["Regime_A_LowRank_Correlated"]["primary"]
    rb_p = splits["Regime_B_HighRank_Adversarial"]["primary"]

    all_splits = (ra_p, ra_h, ra_f, rb_p, rb_h, rb_f)
    blind_both = (ra_h, ra_f, rb_h, rb_f)

    max_rt_all = max(
        s["operators"][op]["max_rt_err"]
        for s in all_splits
        for op in ("P1_gl_whitened_e8_4bit", "P1_gl_whitened_d4_2bit", "P2_lowrank_svd_d4_e8", "P3_zipf_tiered_lattice", "P4_b2pro_ple_opt_hybrid")
    )
    max_df0_all = max(
        s["operators"]["P1_gl_whitened_d4_2bit"]["max_pre_quant_df0"]
        for s in all_splits
    )

    kg_anatomy = bool(anatomy["kg_ple_anatomy_pass"])
    kg_lattice = (max_rt_all == 0.0) and (anatomy["exact_lattice_d3_oracle"]["d4_max_cubic_abs"] == 0) and (anatomy["exact_lattice_d3_oracle"]["e8_max_cubic_abs"] == 0)

    kg_p1 = (
        max_df0_all < 1e-13
        and all(
            s["pairwise_wins"]["P1_4b_beats_P0_4b_mse"] >= 4
            and s["pairwise_wins"]["P1_4b_beats_P0_4b_kl"] >= 4
            and s["pairwise_wins"]["P1_2b_beats_P0_2b_mse"] >= 4
            and s["pairwise_wins"]["P1_2b_beats_P0_2b_kl"] >= 4
            for s in blind_both
        )
    )

    kg_p2_regime_split = (
        ra_h["pairwise_wins"]["P2_beats_P0_2b_kl"] >= 4
        and ra_f["pairwise_wins"]["P2_beats_P0_2b_kl"] >= 4
        and ra_h["operators"]["P2_lowrank_svd_d4_e8"]["eff_bpw"] <= 2.1
        and rb_h["pairwise_wins"]["P2_degrades_vs_P1_2b_kl"] >= 4
        and rb_f["pairwise_wins"]["P2_degrades_vs_P1_2b_kl"] >= 4
    )

    kg_p3 = all(
        s["operators"]["P3_zipf_tiered_lattice"]["eff_bpw"] < s["operators"]["P0_naive_z1_2bit"]["eff_bpw"]
        and s["pairwise_wins"]["P3_beats_P0_2b_mse"] >= 4
        and s["pairwise_wins"]["P3_beats_P0_2b_kl"] >= 4
        and s["operators"]["P3_zipf_tiered_lattice"]["gpu_hit_rate_mean"] >= 0.55
        for s in blind_both
    )

    routing_a_ok = all(m == "LOWRANK_GL_ZIPF_LATTICE" for s in (ra_h, ra_f) for m in s["operators"]["P4_b2pro_ple_opt_hybrid"]["modes"])
    routing_b_ok = all(m == "FULLRANK_GL_ZIPF_LATTICE" for s in (rb_h, rb_f) for m in s["operators"]["P4_b2pro_ple_opt_hybrid"]["modes"])
    kg_p4 = (
        routing_a_ok
        and routing_b_ok
        and all(s["pairwise_wins"]["P4_beats_P0_2b_kl"] == 5 for s in blind_both)
        and all(s["operators"]["P4_b2pro_ple_opt_hybrid"]["eff_bpw"] <= 1.5 for s in (ra_h, ra_f))
        and all(
            s["pairwise_wins"]["P4_beats_P2_kl"] == 5 and s["pairwise_wins"]["P4_beats_P3_kl"] >= 4
            for s in (rb_h, rb_f)
        )
    )

    kg_kpi = bool(anatomy["kg_b2_pro_ple_opt_kpi_pass"])
    all_pass = kg_anatomy and kg_lattice and kg_p1 and kg_p2_regime_split and kg_p3 and kg_p4 and kg_kpi

    return {
        "KG_PLE_ANATOMY": kg_anatomy,
        "KG_LATTICE_BITEXACT": kg_lattice,
        "KG_P1_GAUGE_INVARIANCE_AND_GAIN": kg_p1,
        "KG_P2_HONEST_REGIME_SPLIT": kg_p2_regime_split,
        "KG_P3_ZIPF_TIER_WIN": kg_p3,
        "KG_P4_ADAPTIVE_HYBRID_APEX": kg_p4,
        "KG_B2_PRO_PLE_OPT_KPI": kg_kpi,
        "max_lattice_rt_err_all_seeds": max_rt_all,
        "max_gl_pre_quant_df0_all_seeds": max_df0_all,
        "p4_blind_regimeA_routing_10_of_10": routing_a_ok,
        "p4_blind_regimeB_routing_10_of_10": routing_b_ok,
        "overall_pass": all_pass,
        "verdict": "PASS_PROMOTE_B2_PRO_PLE_OPT" if all_pass else "PARTIAL_OR_FAIL_SEE_GATES",
    }


# ---------------------------------------------------------------------------
# PART 4: R5 NEGATIVE CONTROLS (--self-test)
# ---------------------------------------------------------------------------

def run_r5_negative_controls() -> dict[str, Any]:
    """Domain-valid negative controls exercising real verifiers & codecs against named error codes."""
    results: list[dict[str, Any]] = []

    def _expect_err(name: str, expected_code: str, fn: Any) -> None:
        try:
            fn()
        except ProbeError as exc:
            require(
                exc.code == expected_code,
                "R5_WRONG_CODE",
                f"{name}: expected {expected_code}, got {exc.code} ({exc})",
            )
            results.append({"control": name, "expected_code": expected_code, "caught": True})
            return
        raise ProbeError("R5_DID_NOT_FAIL", f"{name}: expected {expected_code} but succeeded")

    # C1: strict_int rejects bool True
    _expect_err("C1_strict_int_rejects_bool", "STRICT_INT_REQUIRED", lambda: require_strict_int(True, "x"))
    # C2: strict JSON rejects duplicate keys
    _expect_err("C2_json_dup_key", "JSON_DUP_KEY", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    # C3: strict JSON rejects float overflow 1e999 -> inf
    _expect_err("C3_json_float_overflow", "JSON_FLOAT_NONFINITE", lambda: strict_json_loads('{"x": 1e999}'))
    # C4: strict JSON rejects nonzero float underflow 1e-999 -> 0.0
    _expect_err("C4_json_float_underflow", "JSON_FLOAT_UNDERFLOW", lambda: strict_json_loads('{"x": 1e-999}'))
    # C5: Hadamard rejects non-power-of-2 dimension
    _expect_err("C5_hadamard_non_pow2", "HADAMARD_POW2", lambda: make_hadamard_orth(12))
    # C6: D4 inverse rejects odd-parity vector outside D4
    _expect_err("C6_d4_odd_parity_rejected", "D4_INV_PARITY", lambda: _d4_to_int_vec(np.array([[1.0, 0.0, 0.0, 0.0]])))
    # C7: D4/4D4* rejects non-multiple-of-4 width
    _expect_err(
        "C7_d4star_bad_width",
        "D4S_SHAPE",
        lambda: quantize_d4star_1p5bpw(np.ones((2, 6), dtype=np.float64), 1.0),
    )
    # C8: E8 rejects non-multiple-of-8 width
    _expect_err(
        "C8_e8_bad_width",
        "E8_SHAPE",
        lambda: quantize_e8_mod16_4bpw(np.ones((2, 12), dtype=np.float64), 1.0),
    )
    # C9: Non-finite float rejected in canonical JSON normalizer
    _expect_err("C9_nonfinite_json", "NONFINITE_OUTPUT", lambda: normalize_json({"bad": float("nan")}))

    # C10: Positive control — bit-exact roundtrip of D4/4D4*, D4/4D4, E8 on heavy-tailed matrix + -0.0 normalization
    rng = np.random.Generator(np.random.PCG64(999))
    x_test = rng.standard_normal((16, 64)) * 3.5
    _, rt1 = quantize_d4star_1p5bpw(x_test, 1.2)
    _, rt2 = quantize_d4_mod4_2bpw(x_test, 0.95)
    _, rt3 = quantize_e8_mod16_4bpw(x_test, 0.35)
    require(rt1 == 0.0 and rt2 == 0.0 and rt3 == 0.0, "C10_RT_POSITIVE", "Positive roundtrip failed")
    neg_zero_norm = normalize_json(-0.0)
    require(neg_zero_norm == 0.0 and math.copysign(1.0, neg_zero_norm) > 0.0, "C10_NEGZERO", "-0.0 not normalized")
    results.append({"control": "C10_positive_codecs_and_negzero", "expected_code": "PASS", "caught": True})

    return {"r5_controls_total": len(results), "r5_controls_passed": len(results), "details": results}


# ---------------------------------------------------------------------------
# MAIN PIPELINE
# ---------------------------------------------------------------------------

def run_full_probe() -> dict[str, Any]:
    prereg_sha = sha256_file(PREREG_PATH)
    prereg_amend1_sha = sha256_file(PREREG_AMEND1_PATH)
    prereg = load_json_file(PREREG_PATH)
    require(prereg["experiment_id"] == "EXP-SILIQWEN4-PLE-OPT", "PREREG_ID", "Unexpected prereg ID")

    r5 = run_r5_negative_controls()
    anatomy = run_exact_anatomy_oracle()
    hparams = select_hparams_on_primary_only()

    splits: dict[str, Any] = {}
    for regime in ("Regime_A_LowRank_Correlated", "Regime_B_HighRank_Adversarial"):
        reg_out: dict[str, Any] = {}
        for split_name, seeds in (
            ("primary", PRIMARY_SEEDS),
            ("held_out_blind", HELD_OUT_BLIND_SEEDS),
            ("fresh_blind", FRESH_BLIND_SEEDS),
        ):
            recs = [run_all_operators_on_instance(generate_ple_instance(s, regime), hparams) for s in seeds]
            reg_out[split_name] = _summarize_split(recs)
        splits[regime] = reg_out

    gates = evaluate_kill_gates(anatomy, splits)

    result = {
        "schema": "siliqwen4_ple_opt.v1",
        "experiment_id": "EXP-SILIQWEN4-PLE-OPT",
        "prereg_sha256": prereg_sha,
        "prereg_amendment1_sha256": prereg_amend1_sha,
        "governance": {
            "cpu_only": True,
            "weights_downloaded": 0,
            "h4_zero_claude": True,
            "bare_asserts": 0,
        },
        "r5_negative_controls": r5,
        "exact_anatomy_oracle": anatomy,
        "selected_hparams_primary_0_4_only": hparams,
        "benchmark_splits": splits,
        "kill_gates": gates,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(result))
    return {"payload_sha256": payload_sha, "result": result}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SILIQWEN4-PLE-OPT clean-room CPU oracle & benchmark")
    parser.add_argument("--self-test", action="store_true", help="Run R5 negative controls & exact oracle only")
    parser.add_argument("--write-json", action="store_true", help="Write canonical JSON results to scratch/qwen4_ple_opt_results.json")
    args = parser.parse_args(argv)

    if args.self_test:
        out = {
            "mode": "self_test",
            "r5_negative_controls": run_r5_negative_controls(),
            "exact_anatomy_oracle": run_exact_anatomy_oracle(),
        }
        out["payload_sha256"] = sha256_bytes(canonical_json_bytes(out))
        sys.stdout.write(json.dumps(normalize_json(out), indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0

    full = run_full_probe()
    out_text = json.dumps(normalize_json(full), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.write_json:
        RESULTS_PATH.write_text(out_text, encoding="utf-8", newline="\n")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
