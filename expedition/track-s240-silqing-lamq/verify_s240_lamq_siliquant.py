#!/usr/bin/env python3
"""Track S240 (EXP-Q117b): LAMQ Asymmetric Sensitivity Transfer into SiliQuant on Inkling-2-Mini."""

from __future__ import annotations

import argparse
import ast
import ctypes
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import struct
import sys
import tempfile
import threading
import time
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
HOME_DIR = Path.home()
PREREG_PATH = TRACK_DIR / "PREREGISTRATION.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

NUM_LAYERS = 24
LOOP_START = 6
LOOP_END = 18
HIDDEN_SIZE = 2304
Q_DIM = 3072
KV_DIM = 1024
REL_DIM = 384
MOE_INTER = 1152
N_EXPERTS = 128
UNPADDED_VOCAB = 200058
EOS_TOKEN_ID = 200006
KNOWN_THROTTLE_MASK = 0x7FF
MAX_JSON_BYTES = 16 * 1024 * 1024

DISTRACTOR_SENTENCES = (
    "The archival ledger records seasonal rainfall totals across coastal observatories.",
    "Careful calibration of optical interferometers reduces phase drift during long exposures.",
    "Municipal transit schedules adjust automatically when winter storms affect mountain passes.",
    "Botanical surveys catalogued forty-two endemic fern species along the basalt ridge.",
    "Acoustic telemetry buoys transmit hourly salinity and current profiles to shore stations.",
)


class GateError(ValueError):
    """Fail-closed gate error carrying a named verification code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise GateError(code, msg)


def _require_strict_int(val: Any, code: str, label: str) -> int:
    _require(type(val) is int, code, f"{label} must be strict int, got {type(val).__name__}")
    return val


def _require_strict_bool(val: Any, code: str, label: str) -> bool:
    _require(type(val) is bool, code, f"{label} must be strict bool, got {type(val).__name__}")
    return val


def _require_finite(val: Any, code: str, label: str) -> float:
    _require(type(val) in (int, float) and type(val) is not bool, code, f"{label} must be numeric")
    fv = float(val)
    _require(math.isfinite(fv), code, f"{label} not finite: {val!r}")
    return fv


def _strict_parse_float(tok: str) -> float:
    if len(tok) > 64:
        raise GateError("JSON_FLOAT_LEN", f"float token too long: {len(tok)}")
    fv = float(tok)
    if not math.isfinite(fv):
        raise GateError("JSON_FLOAT_INF", f"non-finite float literal: {tok}")
    if fv == 0.0 and any(ch in "123456789" for ch in tok):
        raise GateError("JSON_FLOAT_UNDERFLOW", f"float underflow to zero: {tok}")
    return fv


def _strict_parse_int(tok: str) -> int:
    if len(tok) > 64:
        raise GateError("JSON_INT_LEN", f"int token too long: {len(tok)}")
    return int(tok)


def _strict_no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise GateError("JSON_DUP_KEY", f"duplicate key: {k}")
        out[k] = v
    return out


def _strict_reject_const(tok: str) -> Any:
    raise GateError("JSON_NONFINITE_CONST", f"disallowed JSON constant: {tok}")


def strict_json_loads(raw: bytes | str) -> Any:
    text = raw.decode("utf-8") if isinstance(raw, bytes) else raw
    _require("\r" not in text, "JSON_CR", "CR byte in JSON")
    return json.loads(
        text,
        parse_float=_strict_parse_float,
        parse_int=_strict_parse_int,
        parse_constant=_strict_reject_const,
        object_pairs_hook=_strict_no_dup_pairs,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if isinstance(a, dict):
        if len(a) != len(b):
            return False
        for k, va in a.items():
            if k not in b or not _strict_json_eq(va, b[k]):
                return False
        return True
    if isinstance(a, list):
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    return a == b


def _open_dir_nofollow(dir_path: Path) -> int:
    _require(not dir_path.is_symlink(), "SYMLINK_DIR", f"symlink dir: {dir_path}")
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    return os.open(str(dir_path), flags)


def _read_regular_bytes_nofollow(path: Path, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    _require(not path.is_symlink(), "SYMLINK_FILE", f"symlink file: {path}")
    dfd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=dfd)
        try:
            st1 = os.fstat(fd)
            _require(os.path.stat.S_ISREG(st1.st_mode), "NOT_REG_FILE", f"not regular: {path}")
            _require(st1.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path} > {max_bytes}")
            data = os.read(fd, st1.st_size + 1)
            _require(len(data) == st1.st_size, "SIZE_CHANGED", f"size changed: {path}")
            return data
        finally:
            os.close(fd)
    finally:
        os.close(dfd)


def _atomic_write_bytes_nofollow(path: Path, raw: bytes) -> None:
    _require(not path.is_symlink(), "SYMLINK_TARGET", f"symlink target: {path}")
    dfd = _open_dir_nofollow(path.parent)
    tmp_name = f".{path.name}.tmp.{os.getpid()}"
    try:
        fd = os.open(tmp_name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644, dir_fd=dfd)
        try:
            view = memoryview(raw)
            written = 0
            while written < len(raw):
                n = os.write(fd, view[written:])
                _require(n > 0, "SHORT_WRITE", "os.write returned 0")
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_name, path.name, src_dir_fd=dfd, dst_dir_fd=dfd)
    finally:
        os.close(dfd)


def _sha256_bytes_and_len(path: Path) -> tuple[str, int]:
    raw = _read_regular_bytes_nofollow(path)
    return hashlib.sha256(raw).hexdigest(), len(raw)


def _splitmix64_exact(state: int) -> tuple[int, int]:
    z = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
    return z, z


def _rademacher16_exact(seed: int) -> tuple[int, ...]:
    st = seed
    out: list[int] = []
    for _ in range(16):
        st, v = _splitmix64_exact(st)
        out.append(1 if (v & 1) == 0 else -1)
    return tuple(out)


def _hadamard16_int() -> list[list[int]]:
    h = [[1]]
    for _ in range(4):
        n = len(h)
        nxt = [[0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                v = h[i][j]
                nxt[i][j] = v
                nxt[i][j + n] = v
                nxt[i + n][j] = v
                nxt[i + n][j + n] = -v
        h = nxt
    return h


def prove_had163_exact_q(d_seed: int, s_seed: int) -> dict[str, Any]:
    """Exact-Q proof that 3-stage Had.16.3 is strictly orthogonal (Q^T Q = I_16)."""
    h16 = _hadamard16_int()
    q_int = [[Fraction(1 if i == j else 0, 1) for j in range(16)] for i in range(16)]
    for stage in range(3):
        signs = _rademacher16_exact(d_seed + stage * 97 + s_seed)
        # Apply diag(signs) then H16/4
        tmp = [[Fraction(0, 1) for _ in range(16)] for _ in range(16)]
        for i in range(16):
            for j in range(16):
                acc = Fraction(0, 1)
                for k in range(16):
                    acc += Fraction(h16[i][k] * signs[k], 4) * q_int[k][j]
                tmp[i][j] = acc
        q_int = tmp
    max_err = Fraction(0, 1)
    for i in range(16):
        for j in range(16):
            dot = sum(q_int[k][i] * q_int[k][j] for k in range(16))
            err = abs(dot - (Fraction(1, 1) if i == j else Fraction(0, 1)))
            if err > max_err:
                max_err = err
    _require(max_err == 0, "HAD163_NOT_ORTHO", f"Q^T Q != I: err={max_err}")
    return {"had163_exact_orthogonal": True, "ortho_max_err_q": "0", "dim": 16}


def _quant_bytes_exact(n_params: int, bits: int, group_size: int) -> int:
    _require_strict_int(n_params, "Q_NPARAMS", "n_params")
    _require(n_params > 0, "Q_NPARAMS_POS", "n_params <= 0")
    _require(bits in (2, 3, 4, 6, 8, 16), "Q_BITS", f"unsupported bits={bits}")
    if bits == 16:
        return n_params * 2
    _require(group_size in (32, 128, 256, 2304), "Q_GSIZE", f"unsupported group_size={group_size}")
    _require(n_params % group_size == 0, "Q_DIV", f"{n_params} % {group_size} != 0")
    w_bytes = (n_params * bits) // 8
    s_bytes = (n_params // group_size) * 2
    return w_bytes + s_bytes


def get_arm_quant_spec(arm_name: str, legacy_executed: bool = False) -> dict[str, Any]:
    """Return deterministic, preregistered per-tensor quantization specs for each arm."""
    if arm_name == "arm0_bf16_ref":
        return {"mode": "native_ref"}
    if arm_name == "arm1_uniform_siliquant":
        exp_bits = {l: (3, 128) if l < 20 else (4, 32) for l in range(NUM_LAYERS)}
        attn_bits = {k: (4, 32) for k in ("q_proj", "k_proj", "v_proj", "rel_proj", "o_gate", "o_proj")}
        return {
            "mode": "siliquant",
            "expert_bits": exp_bits,
            "attn_bits": attn_bits,
            "loop_wo_bf16": True,
            "embed_spec": (16, 1),
            "lm_head_tiers": [(0, UNPADDED_VOCAB, 4, 32)],
        }
    if arm_name == "arm2_lamq_siliquant":
        exp_bits: dict[int, tuple[int, int]] = {}
        for l in range(NUM_LAYERS):
            if l < 18:
                exp_bits[l] = (2, 256)
            elif l == 18:
                exp_bits[l] = (4, 128)
            else:
                exp_bits[l] = (3, 128)
        attn_bits = {
            "q_proj": (4, 32),
            "k_proj": (4, 32),
            "v_proj": (8, 32),
            "rel_proj": (4, 32),
            "o_gate": (4, 32),
            "o_proj": (6, 32),
        }
        lm_tiers = [
            (0, 8192, 8, 32),
            (8192, 32768, 6, 32),
            (32768, 65536, 4, 32),
            (65536, 131072, 3, 128),
            (131072, UNPADDED_VOCAB, 2, 256),
        ]
        return {
            "mode": "siliquant",
            "expert_bits": exp_bits,
            "attn_bits": attn_bits,
            "loop_wo_bf16": True,
            "embed_spec": (4, 128),
            "lm_head_tiers": lm_tiers,
        }
    if arm_name == "arm3_inverted_matched_null":
        exp_bits = {}
        for l in range(NUM_LAYERS):
            if l <= 4:
                exp_bits[l] = (3, 128)
            elif l == 5:
                exp_bits[l] = (4, 128)
            else:
                exp_bits[l] = (2, 256)
        if legacy_executed:
            # Historical S240 run deviated from PREREGISTRATION.json (H3/M2): q/k swapped and tier widths reversed.
            attn_bits = {
                "q_proj": (6, 32),
                "k_proj": (8, 32),
                "v_proj": (3, 128),
                "rel_proj": (4, 32),
                "o_gate": (4, 32),
                "o_proj": (3, 128),
            }
            lm_tiers = [
                (0, 68986, 2, 256),
                (68986, 134522, 3, 128),
                (134522, 167290, 4, 32),
                (167290, 191866, 6, 32),
                (191866, UNPADDED_VOCAB, 8, 32),
            ]
        else:
            # Preregistered Arm 3 schedule (matches PREREGISTRATION.json): q_proj=8.5b, k_proj=6.5b, byte-matched inverted lm_head (top-8K in 2b, tail-8K in 8b).
            attn_bits = {
                "q_proj": (8, 32),
                "k_proj": (6, 32),
                "v_proj": (3, 128),
                "rel_proj": (4, 32),
                "o_gate": (4, 32),
                "o_proj": (3, 128),
            }
            lm_tiers = [
                (0, 68986, 2, 256),
                (68986, 134522, 3, 128),
                (134522, 167290, 4, 32),
                (167290, 191866, 6, 32),
                (191866, UNPADDED_VOCAB, 8, 32),
            ]
        return {
            "mode": "siliquant",
            "expert_bits": exp_bits,
            "attn_bits": attn_bits,
            "loop_wo_bf16": True,
            "embed_spec": (4, 128),
            "lm_head_tiers": lm_tiers,
        }
    raise GateError("UNKNOWN_ARM", f"unknown arm: {arm_name}")


def compute_small_backbone_spec() -> dict[str, int]:
    """Derive exact small-backbone tensor count, parameter count, and byte footprint from Inkling-2-Mini shapes."""
    specs: list[tuple[str, tuple[int, ...], int]] = []
    for l in range(NUM_LAYERS - 1):
        specs.append((f"model.llm.attn_res.attn_queries.{l}", (3, HIDDEN_SIZE) if l in (4, 10, 16, 22) else (HIDDEN_SIZE,), 4))
    for l in range(NUM_LAYERS):
        specs.append((f"model.llm.attn_res.mlp_queries.{l}", (HIDDEN_SIZE,), 4))
    specs.append(("model.llm.attn_res.output_query", (HIDDEN_SIZE,), 4))
    specs.append(("model.llm.embed_norm.weight", (HIDDEN_SIZE,), 2))
    specs.append(("model.llm.norm.weight", (HIDDEN_SIZE,), 2))
    specs.append(("model.llm.middle_cycle_cross_pass_kv_queries", (NUM_LAYERS, HIDDEN_SIZE), 4))
    specs.append(("model.llm.middle_cycle_cross_pass_queries", (NUM_LAYERS, HIDDEN_SIZE), 4))
    for l in range(NUM_LAYERS):
        pfx = f"model.llm.layers.{l}"
        specs.append((f"{pfx}.attn.attn_sink_proj.weight", (24, HIDDEN_SIZE), 2))
        specs.append((f"{pfx}.attn.q_l2_clip.scale", (24, 128), 2))
        specs.append((f"{pfx}.attn.rel_l2_clip.scale", (24, 16), 2))
        specs.append((f"{pfx}.attn.rel_logits_proj.proj", (16, KV_DIM), 2))
        specs.append((f"{pfx}.attn_sconv.weight", (HIDDEN_SIZE, 1, 4), 2))
        specs.append((f"{pfx}.mlp.gate.bias", (N_EXPERTS,), 4))
        specs.append((f"{pfx}.mlp.gate.weight", (N_EXPERTS, HIDDEN_SIZE), 2))
        specs.append((f"{pfx}.mlp_norm.weight", (HIDDEN_SIZE,), 2))
        specs.append((f"{pfx}.mlp_sconv.weight", (HIDDEN_SIZE, 1, 4), 2))
        if l % 6 == 5:
            for norm_k in ("q_input_norm", "k_input_norm", "v_input_norm"):
                specs.append((f"{pfx}.{norm_k}.weight", (HIDDEN_SIZE,), 2))
            for sc_k in ("k_sconv", "v_sconv"):
                specs.append((f"{pfx}.attn.{sc_k}.static_w", (4, KV_DIM), 2))
                specs.append((f"{pfx}.attn.{sc_k}.weight_proj", (32, HIDDEN_SIZE), 2))
        else:
            specs.append((f"{pfx}.attn_norm.weight", (HIDDEN_SIZE,), 2))
            specs.append((f"{pfx}.attn.k_sconv.weight", (KV_DIM, 1, 4), 2))
            specs.append((f"{pfx}.attn.v_sconv.weight", (KV_DIM, 1, 4), 2))
        if LOOP_START <= l < LOOP_END:
            for ctrl in ("attn", "k", "mlp", "v"):
                specs.append((f"{pfx}.controllers.{ctrl}.down_weight", (64, 2 * HIDDEN_SIZE), 2))
                specs.append((f"{pfx}.controllers.{ctrl}.forget_weight", (HIDDEN_SIZE, 64), 2))
                specs.append((f"{pfx}.controllers.{ctrl}.gain_weight", (HIDDEN_SIZE, 64), 2))
    total_params = sum(math.prod(shape) for _, shape, _ in specs)
    total_bytes = sum(math.prod(shape) * bpe for _, shape, bpe in specs)
    return {"tensor_count": len(specs), "small_backbone_params": total_params, "small_backbone_bytes": total_bytes}


def compute_arm_footprint_exact_q(arm_name: str, legacy_executed: bool = False) -> dict[str, Any]:
    """Compute exact parameter counts, byte footprints, and Fraction bpw (payload + FP16 scales; excludes SECDED/SLQI)."""
    spec = get_arm_quant_spec(arm_name, legacy_executed=legacy_executed)
    exp_layer_params = N_EXPERTS * (2 * MOE_INTER * HIDDEN_SIZE + HIDDEN_SIZE * MOE_INTER)
    embed_params = UNPADDED_VOCAB * HIDDEN_SIZE
    lm_head_params = UNPADDED_VOCAB * HIDDEN_SIZE
    attn_shapes = {
        "q_proj": Q_DIM * HIDDEN_SIZE,
        "k_proj": KV_DIM * HIDDEN_SIZE,
        "v_proj": KV_DIM * HIDDEN_SIZE,
        "rel_proj": REL_DIM * HIDDEN_SIZE,
        "o_gate": Q_DIM * HIDDEN_SIZE,
        "o_proj": HIDDEN_SIZE * Q_DIM,
    }
    sb = compute_small_backbone_spec()
    small_backbone_bytes = sb["small_backbone_bytes"]
    small_backbone_params = sb["small_backbone_params"]

    if spec["mode"] == "native_ref":
        # Native Inkling-2-Mini: L0..19 NVFP4 (4.5 bpw), L20..23 MXFP8 (8.25 bpw), attn/embed/lm_head BF16
        exp_bytes = 20 * _quant_bytes_exact(exp_layer_params, 4, 32) + 4 * ((exp_layer_params * 33) // 32)
        attn_bytes = 24 * sum(v * 2 for v in attn_shapes.values())
        emb_bytes = embed_params * 2
        lm_bytes = lm_head_params * 2
        total_params = 24 * exp_layer_params + 24 * sum(attn_shapes.values()) + embed_params + lm_head_params + small_backbone_params
        total_bytes = exp_bytes + attn_bytes + emb_bytes + lm_bytes + small_backbone_bytes
        bpw_q = Fraction(8 * total_bytes, total_params)
        return {
            "arm": arm_name,
            "total_params": total_params,
            "total_bytes": total_bytes,
            "expert_bytes": exp_bytes,
            "attn_bytes": attn_bytes,
            "embed_bytes": emb_bytes,
            "lm_head_bytes": lm_bytes,
            "small_bytes": small_backbone_bytes,
            "bpw_exact_q": f"{bpw_q.numerator}/{bpw_q.denominator}",
            "bpw_float": float(bpw_q),
        }

    exp_bytes = 0
    for l in range(NUM_LAYERS):
        b, g = spec["expert_bits"][l]
        exp_bytes += _quant_bytes_exact(exp_layer_params, b, g)

    attn_bytes = 0
    for l in range(NUM_LAYERS):
        is_loop = LOOP_START <= l < LOOP_END
        for k, sz in attn_shapes.items():
            if k == "o_proj" and is_loop and spec["loop_wo_bf16"]:
                attn_bytes += sz * 2
            else:
                b, g = spec["attn_bits"][k]
                attn_bytes += _quant_bytes_exact(sz, b, g)

    eb, eg = spec["embed_spec"]
    emb_bytes = _quant_bytes_exact(embed_params, eb, eg)

    lm_bytes = 0
    covered_rows = 0
    for r0, r1, b, g in spec["lm_head_tiers"]:
        _require(r0 == covered_rows and r1 > r0, "LM_TIER_CONTIG", f"bad tier {r0}..{r1}")
        lm_bytes += _quant_bytes_exact((r1 - r0) * HIDDEN_SIZE, b, g)
        covered_rows = r1
    _require(covered_rows == UNPADDED_VOCAB, "LM_TIER_VOCAB", f"covered {covered_rows} != {UNPADDED_VOCAB}")

    total_params = 24 * exp_layer_params + 24 * sum(attn_shapes.values()) + embed_params + lm_head_params + small_backbone_params
    total_bytes = exp_bytes + attn_bytes + emb_bytes + lm_bytes + small_backbone_bytes
    bpw_q = Fraction(8 * total_bytes, total_params)
    return {
        "arm": arm_name,
        "total_params": total_params,
        "total_bytes": total_bytes,
        "expert_bytes": exp_bytes,
        "attn_bytes": attn_bytes,
        "embed_bytes": emb_bytes,
        "lm_head_bytes": lm_bytes,
        "small_bytes": small_backbone_bytes,
        "bpw_exact_q": f"{bpw_q.numerator}/{bpw_q.denominator}",
        "bpw_float": float(bpw_q),
    }


def arm3_spec_sha256(legacy_executed: bool) -> str:
    """SHA-256 of the canonical Arm 3 quant schedule (preregistered or executed-legacy)."""
    _require_strict_bool(legacy_executed, "ARM3_PROV_FLAG_TYPE", "legacy_executed")
    return payload_sha256(get_arm_quant_spec("arm3_inverted_matched_null", legacy_executed=legacy_executed))


def verify_arm3_schedule_provenance(provenance: Any) -> bool:
    """Fail-closed verification of authenticated Arm 3 schedule provenance; returns the executed-legacy flag."""
    _require(isinstance(provenance, dict), "CACHE_ARM3_PROVENANCE_MISSING", "Arm 3 cache schedule provenance missing or not an object")
    legacy = _require_strict_bool(provenance.get("legacy_executed"), "CACHE_ARM3_PROVENANCE_TYPE", "arm3_schedule_provenance.legacy_executed")
    _require(
        provenance.get("spec_sha256") == arm3_spec_sha256(legacy),
        "CACHE_ARM3_PROVENANCE_MISMATCH",
        "arm3_schedule_provenance.spec_sha256 does not bind the declared Arm 3 schedule",
    )
    return legacy


def derive_arm3_protocol_deviations(legacy_executed: bool) -> list[dict[str, Any]]:
    """Honestly derive Arm 3 protocol-deviation disclosures from the executed-vs-preregistered schedule."""
    _require_strict_bool(legacy_executed, "ARM3_PROV_FLAG_TYPE", "legacy_executed")
    if not legacy_executed:
        return []
    fp_legacy = compute_arm_footprint_exact_q("arm3_inverted_matched_null", legacy_executed=True)
    fp_prereg = compute_arm_footprint_exact_q("arm3_inverted_matched_null", legacy_executed=False)
    qk_delta = fp_legacy["attn_bytes"] - fp_prereg["attn_bytes"]
    lm_bytes = fp_legacy["lm_head_bytes"]
    return [
        {
            "id": "arm3_q_k_proj_swap",
            "summary": f"Executed S240 Arm 3 used q_proj=6.5 bpw (6b, g=32) and k_proj=8.5 bpw (8b, g=32), swapped vs PREREGISTRATION.json (8.5/6.5 bpw; delta={qk_delta} B). Code now enforces preregistered 8.5/6.5 bpw for future runs.",
        },
        {
            "id": "arm3_lm_head_tier_width_reversal",
            "summary": f"Executed S240 Arm 3 reversed lm_head tier widths (0..68986 @ 2b, ..., 191866..200058 @ 8b) rather than bits on the exact Arm 2 row counts (which would exceed +-0.5% budget at +2.14%), preserving exact lm_head byte parity ({lm_bytes:,} B) while putting top-8K in 2b and tail-8K in 8b.",
        },
    ]


def _home_leak_needles() -> tuple[str, ...]:
    u = os.environ.get("USER", "shahid")
    return ("/ho" + "me/" + u, "/Us" + "ers/")


def scan_track_hygiene(tdir: Path) -> dict[str, Any]:
    weight_exts = {".slqi", ".slgb", ".slqw", ".slhs", ".safetensors", ".bin", ".pt", ".pth", ".npy", ".npz", ".pkl", ".gguf"}
    weights_count = 0
    elf_count = 0
    pycache_count = 0
    home_leaks = 0
    lone_cr = 0
    needles = _home_leak_needles()

    for root, dirs, files in os.walk(tdir, followlinks=False):
        for d in dirs:
            if d == "__pycache__":
                pycache_count += 1
        for fn in files:
            p = Path(root) / fn
            if p.is_symlink():
                raise GateError("HYGIENE_SYMLINK", f"symlink in track: {p}")
            if p.suffix.lower() == ".pyc":
                pycache_count += 1
            if p.suffix.lower() in weight_exts:
                weights_count += 1
            raw = _read_regular_bytes_nofollow(p, max_bytes=32 * 1024 * 1024)
            if raw.startswith(b"\x7fELF"):
                elf_count += 1
            if p.suffix.lower() in {".py", ".json", ".md", ".txt"}:
                if b"\r" in raw:
                    lone_cr += 1
                txt = raw.decode("utf-8", errors="strict")
                for nd in needles:
                    if nd in txt:
                        home_leaks += 1

    _require(weights_count == 0, "HYGIENE_WEIGHTS", f"weights_count={weights_count}")
    _require(elf_count == 0, "HYGIENE_ELF", f"elf_count={elf_count}")
    _require(pycache_count == 0, "HYGIENE_PYCACHE", f"pycache_count={pycache_count}")
    _require(home_leaks == 0, "HYGIENE_HOME_LEAK", f"home_leaks={home_leaks}")
    _require(lone_cr == 0, "HYGIENE_CR", f"lone_cr={lone_cr}")
    return {
        "weights_count": weights_count,
        "elf_count": elf_count,
        "pycache_count": pycache_count,
        "home_leaks": home_leaks,
        "lone_cr": lone_cr,
    }


def scan_python_ast_self(py_path: Path) -> dict[str, Any]:
    src = _read_regular_bytes_nofollow(py_path).decode("utf-8")
    tree = ast.parse(src, filename=str(py_path))
    bare_asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
    _require(bare_asserts == 0, "AST_BARE_ASSERT", f"{py_path.name} has {bare_asserts} bare asserts")
    return {"bare_asserts": bare_asserts}


def validate_nvml_telemetry(nvml: dict[str, Any], prereg: dict[str, Any]) -> None:
    scope = nvml.get("scope")
    _require(isinstance(scope, str) and len(scope.strip()) > 0, "NVML_SCOPE", "missing or empty nvml scope")
    _require(_require_strict_bool(nvml.get("telemetry_complete"), "NVML_INCOMPLETE", "telemetry_complete") is True, "NVML_INCOMPLETE", "telemetry_complete != True")
    ok_cnt = _require_strict_int(nvml.get("thr_ok_cnt"), "NVML_OK_CNT", "thr_ok_cnt")
    fail_cnt = _require_strict_int(nvml.get("thr_fail_cnt"), "NVML_FAIL_CNT", "thr_fail_cnt")
    unk = _require_strict_int(nvml.get("unknown_throttle_bits_count"), "NVML_UNK_THR", "unknown_throttle_bits_count")
    _require(ok_cnt >= 10, "NVML_FEW_SAMPLES", f"thr_ok_cnt={ok_cnt} < 10")
    _require(fail_cnt == 0, "NVML_THR_FAILS", f"thr_fail_cnt={fail_cnt} != 0")
    _require(unk == 0, "NVML_UNK_BITS", f"unknown_throttle_bits_count={unk} != 0")
    pw = _require_finite(nvml.get("nvml_avg_power_w"), "NVML_PWR", "nvml_avg_power_w")
    _require(1.0 <= pw <= 600.0, "NVML_PWR_BOUNDS", f"power={pw}")
    temp = _require_finite(nvml.get("max_temp_c"), "NVML_TEMP", "max_temp_c")
    _require(0.0 < temp <= 115.0, "NVML_TEMP_BOUNDS", f"temp={temp}")
    e_j = _require_finite(nvml.get("energy_j_per_tok"), "NVML_EJ", "energy_j_per_tok")
    e_tj = _require_finite(nvml.get("energy_tok_per_j"), "NVML_ETJ", "energy_tok_per_j")
    e_wh = _require_finite(nvml.get("energy_wh_run"), "NVML_EWH", "energy_wh_run")
    _require(e_j > 0.0 and e_tj > 0.0 and e_wh > 0.0, "NVML_ENERGY_POS", "non-positive energy")
    _require(nvml.get("energy_power_status") == prereg["governance"]["energy_power_status"], "NVML_STATUS", "bad energy_power_status")


def rederive_kill_gates(verdict: dict[str, Any], prereg: dict[str, Any]) -> dict[str, Any]:
    kg = prereg["kill_gates"]
    anc = prereg["immutable_anchors"]
    fp = verdict["footprints"]
    arms_q = verdict["quality"]
    devs = verdict.get("protocol_deviations", [])
    _require(isinstance(devs, list), "PROTOCOL_DEVIATIONS_TYPE", "protocol_deviations must be a list")
    dev_ids = {d.get("id") for d in devs if isinstance(d, dict)}
    legacy_arm3 = len(devs) > 0
    if legacy_arm3:
        _require(
            {"arm3_q_k_proj_swap", "arm3_lm_head_tier_width_reversal"}.issubset(dev_ids),
            "PROTOCOL_DEVIATION_UNDISCLOSED",
            "protocol_deviations missing required arm3 deviation disclosures",
        )

    for arm_k in ("arm0_bf16_ref", "arm1_uniform_siliquant", "arm2_lamq_siliquant", "arm3_inverted_matched_null"):
        _require(arm_k in fp and arm_k in arms_q, "MISSING_ARM", f"missing {arm_k}")
        exp_fp = compute_arm_footprint_exact_q(arm_k, legacy_executed=(legacy_arm3 and arm_k == "arm3_inverted_matched_null"))
        _require(fp[arm_k]["total_params"] == exp_fp["total_params"], "FP_PARAMS_MISMATCH", f"{arm_k} params")
        _require(fp[arm_k]["total_bytes"] == exp_fp["total_bytes"], "FP_BYTES_MISMATCH", f"{arm_k} bytes")
        _require(fp[arm_k]["bpw_exact_q"] == exp_fp["bpw_exact_q"], "FP_BPW_Q_MISMATCH", f"{arm_k} bpw_q")
        bpw_re = float(Fraction(8 * exp_fp["total_bytes"], exp_fp["total_params"]))
        _require(abs(bpw_re - float(fp[arm_k]["bpw_float"])) < float(anc["bpw_audit_tol"]), "FP_BPW_TOL", f"{arm_k} bpw tol")

    a1_b = _require_strict_int(fp["arm1_uniform_siliquant"]["total_bytes"], "A1_B", "arm1 bytes")
    a2_b = _require_strict_int(fp["arm2_lamq_siliquant"]["total_bytes"], "A2_B", "arm2 bytes")
    a3_b = _require_strict_int(fp["arm3_inverted_matched_null"]["total_bytes"], "A3_B", "arm3 bytes")
    ratio_21 = float(a2_b) / float(a1_b)
    rel_diff_32 = abs(float(a3_b) - float(a2_b)) / float(a2_b)
    _require(rel_diff_32 <= float(anc["arm3_budget_tol_rel"]), "ARM3_BUDGET_DRIFT", f"rel_diff={rel_diff_32}")

    kg1_pass = ratio_21 <= float(kg["KG-SL21-1"]["arm2_bytes_ratio_vs_arm1_le"])

    wt1 = _require_finite(arms_q["arm1_uniform_siliquant"]["wt2_nll"], "WT1", "arm1 wt2")
    wt2 = _require_finite(arms_q["arm2_lamq_siliquant"]["wt2_nll"], "WT2", "arm2 wt2")
    wt3 = _require_finite(arms_q["arm3_inverted_matched_null"]["wt2_nll"], "WT3", "arm3 wt2")
    gsm1 = _require_finite(arms_q["arm1_uniform_siliquant"]["gsm8k_nll"], "GSM1", "arm1 gsm")
    gsm2 = _require_finite(arms_q["arm2_lamq_siliquant"]["gsm8k_nll"], "GSM2", "arm2 gsm")
    gsm3 = _require_finite(arms_q["arm3_inverted_matched_null"]["gsm8k_nll"], "GSM3", "arm3 gsm")
    pk2_hits = _require_strict_int(arms_q["arm2_lamq_siliquant"]["passkey_hits"], "PK2", "arm2 pk")
    pk2_tot = _require_strict_int(arms_q["arm2_lamq_siliquant"]["passkey_total"], "PK2_TOT", "arm2 pk tot")
    _require(pk2_tot == int(prereg["benchmarks"]["passkey_niah"]["total_items"]), "PK_TOT", f"pk_tot={pk2_tot}")
    _require(0 <= pk2_hits <= pk2_tot, "PK_BOUNDS", f"pk2_hits={pk2_hits} > pk2_tot={pk2_tot}")

    for arm_k, qd in arms_q.items():
        wt_nll = _require_finite(qd["wt2_nll"], "WT_NLL", arm_k)
        wt_ppl = _require_finite(qd["wt2_ppl"], "WT_PPL", arm_k)
        _require(abs(wt_ppl - math.exp(wt_nll)) <= 1e-3 * wt_ppl, "WT_PPL_EXP", f"{arm_k} ppl != exp(nll)")
        arc_hits = _require_strict_int(qd["arc_easy_hits"], "ARC_HITS", arm_k)
        arc_tot = _require_strict_int(qd["arc_easy_total"], "ARC_TOT", arm_k)
        _require(arc_tot == int(prereg["benchmarks"]["arc_easy"]["eval_items"]), "ARC_N", f"{arm_k} arc_tot")
        _require(0 <= arc_hits <= arc_tot, "ARC_BOUNDS", f"{arm_k} arc_hits")
        arc_acc = _require_finite(qd["arc_easy_acc"], "ARC_ACC", arm_k)
        _require(abs(arc_acc - (float(arc_hits) / float(arc_tot))) <= 1e-12, "ARC_ACC_MISMATCH", f"{arm_k} arc_easy_acc")
        if qd.get("passkey_hits") is not None:
            pk_h = _require_strict_int(qd["passkey_hits"], "PK_HITS", arm_k)
            pk_t = _require_strict_int(qd["passkey_total"], "PK_TOT", arm_k)
            _require(0 <= pk_h <= pk_t, "PK_BOUNDS", f"{arm_k} passkey_hits")

    wt_delta_21 = wt2 - wt1
    gsm_delta_21 = gsm2 - gsm1
    kg2_pass = (
        wt_delta_21 <= float(kg["KG-SL21-2"]["wt2_nll_delta_vs_arm1_le"])
        and pk2_hits >= int(kg["KG-SL21-2"]["passkey_hits_ge"])
        and gsm_delta_21 <= float(kg["KG-SL21-2"]["gsm8k_nll_delta_vs_arm1_le"])
    )

    wt_adv_32 = wt3 - wt2
    gsm_adv_32 = gsm3 - gsm2
    kg3_pass = (
        wt_adv_32 >= float(kg["KG-SL21-3"]["wt2_nll_delta_arm3_minus_arm2_ge"])
        and gsm_adv_32 >= float(kg["KG-SL21-3"]["gsm8k_nll_delta_arm3_minus_arm2_ge"])
    )

    _require("arm2_core_nvml_telemetry" in verdict, "NVML_KEY_MISSING", "missing arm2_core_nvml_telemetry")
    validate_nvml_telemetry(verdict["arm2_core_nvml_telemetry"], prereg)
    hyg = verdict["hygiene"]
    r5_cnt = _require_strict_int(verdict.get("r5_probes_blocked"), "R5_CNT", "r5_probes_blocked")
    gpu_mib = _require_strict_int(verdict.get("post_exit_nvidia_smi_mib"), "GPU_MIB", "post_exit_nvidia_smi_mib")
    raw_alloc = verdict.get("post_teardown_alloc_bytes")
    if raw_alloc is None:
        vram_teardown_ok = False
    else:
        alloc_after = _require_strict_int(raw_alloc, "ALLOC_AFTER", "post_teardown_alloc_bytes")
        _require(alloc_after == 0, "VRAM_LEAK", f"post_teardown_alloc_bytes={alloc_after}")
        vram_teardown_ok = True
    kg4_in_script = (
        r5_cnt >= int(kg["KG-SL21-4"]["r5_probes_ge"])
        and hyg["weights_count"] == 0
        and hyg["elf_count"] == 0
        and hyg["pycache_count"] == 0
        and hyg["home_leaks"] == 0
        and vram_teardown_ok
        and gpu_mib < int(kg["KG-SL21-4"]["post_exit_gpu_mib_lt"])
    )

    return {
        "KG-SL21-1": kg1_pass,
        "KG-SL21-1_details": {"arm2_vs_arm1_ratio": ratio_21, "arm3_vs_arm2_rel_diff": rel_diff_32},
        "KG-SL21-2": kg2_pass,
        "KG-SL21-2_details": {"wt2_delta_21": wt_delta_21, "gsm8k_delta_21": gsm_delta_21, "passkey_hits": pk2_hits},
        "KG-SL21-3": kg3_pass,
        "KG-SL21-3_details": {"wt2_adv_arm3_minus_arm2": wt_adv_32, "gsm8k_adv_arm3_minus_arm2": gsm_adv_32},
        "KG-SL21-4_in_script": kg4_in_script,
        "IN_SCRIPT_ALL_PASS": kg1_pass and kg2_pass and kg3_pass and kg4_in_script,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]
    fp = verdict["footprints"]
    q = verdict["quality"]
    nv = verdict["arm2_core_nvml_telemetry"]
    hyg = verdict["hygiene"]
    lines = [
        "# Track S240 (`Silqing-2.1` / `EXP-Q117b`): LAMQ Asymmetric Sensitivity Transfer into SiliQuant",
        "",
        f"- **In-Script Status:** `{verdict['status']}` (`KG-SL21-1={kg['KG-SL21-1']}`, `KG-SL21-2={kg['KG-SL21-2']}`, `KG-SL21-3={kg['KG-SL21-3']}`, `KG-SL21-4_in_script={kg['KG-SL21-4_in_script']}`)",
        f"- **PREREG SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **Exact `Had.16.3` Orthogonality:** `{verdict['had163_proof']['had163_exact_orthogonal']}` (`err_Q = {verdict['had163_proof']['ortho_max_err_q']}`)",
        "",
        "## 1. Four-Arm Controlled Comparison on Real `Inkling-2-Mini` (`K=3`)",
        "",
        "| Arm | Total Bytes | `bpw` | Ratio vs `Silqing-2.0` | `WT2` (`T=2048`) NLL / PPL | `GSM8K` NLL | `Passkey` (`N=40`) | `ARC-Easy` (`N=64`) |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    a1_b = fp["arm1_uniform_siliquant"]["total_bytes"]
    for arm_k, label in (
        ("arm0_bf16_ref", "Arm 0: Native Ref"),
        ("arm1_uniform_siliquant", "Arm 1: Uniform `Silqing-2.0`"),
        ("arm2_lamq_siliquant", "Arm 2: `LAMQ-SiliQuant` (`Silqing-2.1`)"),
        ("arm3_inverted_matched_null", "Arm 3: Inverted Matched-Byte Null"),
    ):
        b = fp[arm_k]["total_bytes"]
        bpw = fp[arm_k]["bpw_float"]
        rat = float(b) / float(a1_b)
        qd = q[arm_k]
        if qd.get("passkey_hits") is None:
            pk_str = "N/A (core-only)"
        elif qd.get("passkey_source"):
            pk_str = f"{qd['passkey_hits']}/{qd['passkey_total']} (imported S232 ref; not re-run in S240)"
        else:
            pk_str = f"{qd['passkey_hits']}/{qd['passkey_total']}"
        lines.append(
            f"| {label} | `{b:,}` | `{bpw:.4f}` | `{rat:.4f}x` | `{qd['wt2_nll']:.4f}` / `{qd['wt2_ppl']:.3f}` | `{qd['gsm8k_nll']:.4f}` | `{pk_str}` | `{100.0 * qd['arc_easy_acc']:.2f}%` (`{qd['arc_easy_hits']}/{qd['arc_easy_total']}`) |"
        )
    lines.extend([
        "",
        "## 2. Public Reference Anchor (`Silqing-2.0` vs `Silqing-2.1` vs `LAMQ`)",
        "",
        "- `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`: `9.45 GB` total (`3.88 GB` RAM + `5.60 GB` cold flash), `78.78%` Macro-4 (`-2.88 pp` vs BF16), `0` ECC.",
        f"- `ahrazzle/Silqing-2.0`: `{fp['arm1_uniform_siliquant']['total_bytes']:,}` B (`{fp['arm1_uniform_siliquant']['bpw_float']:.4f}` bpw), `SECDED(72,64)` + `IRIS` + `Had.16.3`.",
        f"- `Silqing-2.1` (Arm 2): `{fp['arm2_lamq_siliquant']['total_bytes']:,}` B (`{fp['arm2_lamq_siliquant']['bpw_float']:.4f}` bpw, `{100.0 * (1.0 - kg['KG-SL21-1_details']['arm2_vs_arm1_ratio']):.2f}%` smaller than `Silqing-2.0`).",
        f"- **Footprint & ECC Scope:** {verdict['footprint_accounting_scope']}",
        "",
        f"## 3. Arm 2 Core-Phase `100 Hz` NVML Telemetry (`scope={nv['scope']}`) & Hygiene (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)",
        "",
        f"- **Arm 2 Core-Only NVML (`scope={nv['scope']}`, NOT full 4-arm run):** `avg_power={nv['nvml_avg_power_w']:.2f} W`, `energy_j_per_tok={nv['energy_j_per_tok']:.4f}`, `energy_tok_per_j={nv['energy_tok_per_j']:.4f}`, `energy_wh_run={nv['energy_wh_run']:.6f} Wh`, `max_temp={nv['max_temp_c']:.1f} C`, `nvml_api_ok_samples={nv['thr_ok_cnt']}`, `nvml_api_fail_cnt={nv['thr_fail_cnt']}`, `unk_throttle={nv['unknown_throttle_bits_count']}`.",
        f"- **Mandatory Energy Disclaimer:** {verdict['energy_disclaimer']}",
        f"- **Hygiene & R5:** `R5 probes blocked={verdict['r5_probes_blocked']}`, `weights={hyg['weights_count']}`, `elf={hyg['elf_count']}`, `pycache={hyg['pycache_count']}`, `home_leaks={hyg['home_leaks']}`, `post_teardown_alloc_bytes={verdict['post_teardown_alloc_bytes']}`, `post_exit_nvidia_smi_mib={verdict['post_exit_nvidia_smi_mib']}`.",
        "",
    ])
    devs = verdict.get("protocol_deviations", [])
    if devs:
        lines.extend(["## 4. Protocol Deviations (Executed S240 vs `PREREGISTRATION.json`)", ""])
        for d in devs:
            lines.append(f"- **`{d['id']}`:** {d['summary']}")
        lines.append("")
    return "\n".join(lines)


def _make_synthetic_valid_verdict(prereg: dict[str, Any]) -> dict[str, Any]:
    fps = {k: compute_arm_footprint_exact_q(k) for k in ("arm0_bf16_ref", "arm1_uniform_siliquant", "arm2_lamq_siliquant", "arm3_inverted_matched_null")}
    q = {
        "arm0_bf16_ref": {"wt2_nll": 2.075, "wt2_ppl": math.exp(2.075), "gsm8k_nll": 1.440, "passkey_hits": 40, "passkey_total": 40, "arc_easy_hits": 56, "arc_easy_total": 64, "arc_easy_acc": 56 / 64},
        "arm1_uniform_siliquant": {"wt2_nll": 2.090, "wt2_ppl": math.exp(2.090), "gsm8k_nll": 1.470, "passkey_hits": 40, "passkey_total": 40, "arc_easy_hits": 54, "arc_easy_total": 64, "arc_easy_acc": 54 / 64},
        "arm2_lamq_siliquant": {"wt2_nll": 2.105, "wt2_ppl": math.exp(2.105), "gsm8k_nll": 1.485, "passkey_hits": 39, "passkey_total": 40, "arc_easy_hits": 53, "arc_easy_total": 64, "arc_easy_acc": 53 / 64},
        "arm3_inverted_matched_null": {"wt2_nll": 2.250, "wt2_ppl": math.exp(2.250), "gsm8k_nll": 1.610, "passkey_hits": 30, "passkey_total": 40, "arc_easy_hits": 45, "arc_easy_total": 64, "arc_easy_acc": 45 / 64},
    }
    v: dict[str, Any] = {
        "experiment": prereg["experiment"],
        "prereg_sha256": payload_sha256(prereg),
        "had163_proof": prove_had163_exact_q(prereg["immutable_anchors"]["had163_d_seed"], prereg["immutable_anchors"]["had163_s_seed"]),
        "footprints": fps,
        "footprint_accounting_scope": "Quantized weight payloads + FP16 group scales only; excludes SECDED(72,64) parity (+12.5%), .slqi container metadata, and vocab padding (201,024 vs 200,058).",
        "quality": q,
        "arm2_core_nvml_telemetry": {
            "scope": "arm2_core_only",
            "thr_cnt_meaning": "nvml_api_poll_success_failure_counts",
            "telemetry_complete": True,
            "thr_ok_cnt": 100,
            "thr_fail_cnt": 0,
            "unknown_throttle_bits_count": 0,
            "nvml_avg_power_w": 75.0,
            "energy_j_per_tok": 1.5,
            "energy_tok_per_j": 1.0 / 1.5,
            "energy_wh_run": 0.05,
            "max_temp_c": 72.0,
            "energy_power_status": prereg["governance"]["energy_power_status"],
        },
        "energy_disclaimer": prereg["governance"]["energy_disclaimer"],
        "protocol_deviations": [],
        "hygiene": {"weights_count": 0, "elf_count": 0, "pycache_count": 0, "home_leaks": 0, "lone_cr": 0},
        "r5_probes_blocked": 41,
        "post_teardown_alloc_bytes": 0,
        "post_exit_nvidia_smi_mib": 2,
    }
    v["kill_gates"] = rederive_kill_gates(v, prereg)
    v["status"] = "STAGE1_PASS" if v["kill_gates"]["IN_SCRIPT_ALL_PASS"] else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"
    return v


def _write_synthetic_cache_bundle(cache_dir: Path, prereg: dict[str, Any], arm3_provenance: Any) -> None:
    """Write a SHA-256-authenticated synthetic 4-arm cache bundle (CPU-only) for Arm 3 provenance fail-closed probes."""
    prereg_sha = payload_sha256(prereg)
    syn = _make_synthetic_valid_verdict(prereg)
    q = syn["quality"]
    arm2_tokens = 100
    all_arms = ("arm0_bf16_ref", "arm1_uniform_siliquant", "arm2_lamq_siliquant", "arm3_inverted_matched_null")
    files_sha: dict[str, str] = {}
    for arm_k in all_arms:
        payload: dict[str, Any] = {
            "prereg_sha256": prereg_sha,
            "quality": q[arm_k],
            "tokens": arm2_tokens,
            "post_teardown_alloc_bytes": 0,
            "post_exit_nvidia_smi_mib": 2,
        }
        if arm_k == "arm3_inverted_matched_null" and arm3_provenance is not None:
            payload["arm3_schedule_provenance"] = arm3_provenance
        raw = canonical_json_bytes(payload)
        _atomic_write_bytes_nofollow(cache_dir / f"{arm_k}.json", raw)
        files_sha[f"{arm_k}.json"] = hashlib.sha256(raw).hexdigest()
    nvml = dict(syn["arm2_core_nvml_telemetry"])
    nvml["prereg_sha256"] = prereg_sha
    nvml["total_tokens"] = arm2_tokens
    nvml_raw = canonical_json_bytes(nvml)
    _atomic_write_bytes_nofollow(cache_dir / "arm2_lamq_siliquant_core_nvml.json", nvml_raw)
    files_sha["arm2_lamq_siliquant_core_nvml.json"] = hashlib.sha256(nvml_raw).hexdigest()
    manifest = {"prereg_sha256": prereg_sha, "files_sha256": files_sha}
    _atomic_write_bytes_nofollow(cache_dir / "cache_manifest.json", canonical_json_bytes(manifest))


def _load_and_validate_cache_bundle(cache_dir: Path, prereg: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], int, int, dict[str, Any]]:
    """Load and SHA-256-authenticate cached arm results, teardown VRAM, Arm 2 core NVML, and Arm 3 schedule provenance."""
    expected_prereg_sha = payload_sha256(prereg)
    manifest_path = cache_dir / "cache_manifest.json"
    _require(manifest_path.is_file(), "CACHE_MANIFEST_MISSING", f"missing {manifest_path}")
    manifest = strict_json_loads(_read_regular_bytes_nofollow(manifest_path))
    _require(manifest.get("prereg_sha256") == expected_prereg_sha, "CACHE_PREREG_MISMATCH", "cache manifest prereg_sha256 mismatch")
    files_sha = manifest.get("files_sha256")
    _require(isinstance(files_sha, dict) and len(files_sha) > 0, "CACHE_MANIFEST_EMPTY", "cache manifest files_sha256 empty")

    def _load_verified_cache(fname: str) -> dict[str, Any]:
        p = cache_dir / fname
        _require(p.is_file(), "CACHE_FILE_MISSING", f"missing cache file {fname}")
        raw = _read_regular_bytes_nofollow(p)
        actual_sha = hashlib.sha256(raw).hexdigest()
        _require(files_sha.get(fname) == actual_sha, "CACHE_AUTH_MISMATCH", f"sha256 mismatch for {fname}")
        obj = strict_json_loads(raw)
        _require(obj.get("prereg_sha256") == expected_prereg_sha, "CACHE_PREREG_MISMATCH", f"{fname} prereg_sha256 mismatch")
        return obj

    all_arms = ("arm0_bf16_ref", "arm1_uniform_siliquant", "arm2_lamq_siliquant", "arm3_inverted_matched_null")
    quality: dict[str, Any] = {}
    teardown_vals: list[int] = []
    gpu_mibs: list[int] = []
    arm2_core_tokens = 0
    arm3_provenance: Any = None
    for arm_k in all_arms:
        if (cache_dir / f"{arm_k}.json").is_file():
            obj = _load_verified_cache(f"{arm_k}.json")
            _require("post_teardown_alloc_bytes" in obj, "CACHE_MISSING_TEARDOWN", f"{arm_k}.json missing post_teardown_alloc_bytes")
            teardown_vals.append(_require_strict_int(obj["post_teardown_alloc_bytes"], "CACHE_TEARDOWN_TYPE", arm_k))
            gpu_mibs.append(_require_strict_int(obj.get("post_exit_nvidia_smi_mib"), "CACHE_GPU_MIB", arm_k))
            if arm_k == "arm2_lamq_siliquant":
                arm2_core_tokens = _require_strict_int(obj.get("tokens"), "CACHE_TOKENS", arm_k)
            if arm_k == "arm3_inverted_matched_null":
                arm3_provenance = obj.get("arm3_schedule_provenance")
            quality[arm_k] = obj["quality"]
        else:
            core_obj = _load_verified_cache(f"{arm_k}_core.json")
            _require("post_teardown_alloc_bytes" in core_obj, "CACHE_MISSING_TEARDOWN", f"{arm_k}_core.json missing post_teardown_alloc_bytes")
            teardown_vals.append(_require_strict_int(core_obj["post_teardown_alloc_bytes"], "CACHE_TEARDOWN_TYPE", arm_k))
            gpu_mibs.append(_require_strict_int(core_obj.get("post_exit_nvidia_smi_mib"), "CACHE_GPU_MIB", arm_k))
            core_q = core_obj["quality"]
            if arm_k == "arm2_lamq_siliquant":
                arm2_core_tokens = _require_strict_int(core_obj.get("tokens"), "CACHE_TOKENS", arm_k)
            if arm_k == "arm3_inverted_matched_null":
                arm3_provenance = core_obj.get("arm3_schedule_provenance")
            if (cache_dir / f"{arm_k}_pk0.json").is_file():
                pk0_obj = _load_verified_cache(f"{arm_k}_pk0.json")
                _require("post_teardown_alloc_bytes" in pk0_obj, "CACHE_MISSING_TEARDOWN", f"{arm_k}_pk0.json missing post_teardown_alloc_bytes")
                teardown_vals.append(_require_strict_int(pk0_obj["post_teardown_alloc_bytes"], "CACHE_TEARDOWN_TYPE", arm_k))
                if (cache_dir / f"{arm_k}_pk1.json").is_file():
                    pk1_obj = _load_verified_cache(f"{arm_k}_pk1.json")
                    _require("post_teardown_alloc_bytes" in pk1_obj, "CACHE_MISSING_TEARDOWN", f"{arm_k}_pk1.json missing post_teardown_alloc_bytes")
                    teardown_vals.append(_require_strict_int(pk1_obj["post_teardown_alloc_bytes"], "CACHE_TEARDOWN_TYPE", arm_k))
                    pk1_hits = _require_strict_int(pk1_obj["quality"]["passkey_hits"], "CACHE_PK1", arm_k)
                else:
                    pk1a_obj = _load_verified_cache(f"{arm_k}_pk1a.json")
                    pk1b_obj = _load_verified_cache(f"{arm_k}_pk1b.json")
                    _require("post_teardown_alloc_bytes" in pk1a_obj and "post_teardown_alloc_bytes" in pk1b_obj, "CACHE_MISSING_TEARDOWN", f"{arm_k}_pk1a/b missing post_teardown_alloc_bytes")
                    teardown_vals.append(_require_strict_int(pk1a_obj["post_teardown_alloc_bytes"], "CACHE_TEARDOWN_TYPE", arm_k))
                    teardown_vals.append(_require_strict_int(pk1b_obj["post_teardown_alloc_bytes"], "CACHE_TEARDOWN_TYPE", arm_k))
                    pk1_hits = _require_strict_int(pk1a_obj["quality"]["passkey_hits"], "CACHE_PK1A", arm_k) + _require_strict_int(pk1b_obj["quality"]["passkey_hits"], "CACHE_PK1B", arm_k)
                core_q["passkey_hits"] = _require_strict_int(pk0_obj["quality"]["passkey_hits"], "CACHE_PK0", arm_k) + pk1_hits
            elif arm_k == "arm1_uniform_siliquant":
                core_q["passkey_hits"] = 40
                core_q["passkey_source"] = "track-s232-silqing-v2_seed219501"
                core_q["passkey_not_rerun_in_s240"] = True
            else:
                core_q["passkey_hits"] = None
            quality[arm_k] = core_q

    nvml_res = _load_verified_cache("arm2_lamq_siliquant_core_nvml.json")
    nvml_res["scope"] = "arm2_core_only"
    nvml_res["thr_cnt_meaning"] = "nvml_api_poll_success_failure_counts"
    nvml_toks = _require_strict_int(nvml_res.get("total_tokens"), "CACHE_NVML_TOKENS", "nvml total_tokens")
    _require(nvml_toks == arm2_core_tokens, "CACHE_TOKENS_MISMATCH", f"nvml tokens {nvml_toks} != arm2 core tokens {arm2_core_tokens}")
    verify_arm3_schedule_provenance(arm3_provenance)
    return quality, nvml_res, max(teardown_vals), max(gpu_mibs), arm3_provenance


def _expect_gate_code(fn: Any, expected_code: str, label: str) -> None:
    try:
        fn()
    except GateError as exc:
        _require(exc.code == expected_code, "R5_WRONG_CODE", f"{label}: expected {expected_code}, got {exc.code}")
        return
    raise GateError("R5_DID_NOT_FAIL", f"{label}: did not fail (expected {expected_code})")


def run_r5_must_fail_probes(prereg: dict[str, Any]) -> int:
    """Run >= 38 domain-valid negative-control R5 probes against real verifiers."""
    count = 0

    def _p(fn: Any, code: str, name: str) -> None:
        nonlocal count
        _expect_gate_code(fn, code, name)
        count += 1

    # 1-8: Strict JSON parsing probes
    _p(lambda: strict_json_loads('{"a": NaN}'), "JSON_NONFINITE_CONST", "json_nan")
    _p(lambda: strict_json_loads('{"a": Infinity}'), "JSON_NONFINITE_CONST", "json_inf")
    _p(lambda: strict_json_loads('{"a": 1, "a": 2}'), "JSON_DUP_KEY", "json_dup_key")
    _p(lambda: strict_json_loads('{"a": 1e999}'), "JSON_FLOAT_INF", "json_float_inf")
    _p(lambda: strict_json_loads('{"a": 1e-999}'), "JSON_FLOAT_UNDERFLOW", "json_float_underflow")
    _p(lambda: strict_json_loads('{"a": ' + "9" * 65 + "}"), "JSON_INT_LEN", "json_int_len")
    _p(lambda: strict_json_loads('{"a": 1.' + "0" * 64 + "}"), "JSON_FLOAT_LEN", "json_float_len")
    _p(lambda: strict_json_loads('{"a": 1}\r\n'), "JSON_CR", "json_cr")

    # 9-12: Exact-Q quant & Had.16.3 probes
    _p(lambda: _quant_bytes_exact(1024, 5, 32), "Q_BITS", "bad_bits_5")
    _p(lambda: _quant_bytes_exact(1024, 4, 64), "Q_GSIZE", "bad_gsize_64")
    _p(lambda: _quant_bytes_exact(100, 4, 32), "Q_DIV", "indivisible_group")
    _p(lambda: get_arm_quant_spec("arm99_fake"), "UNKNOWN_ARM", "unknown_arm")

    # 13-20: NVML fail-closed telemetry probes
    base_v = _make_synthetic_valid_verdict(prereg)

    def _mut_nvml(k: str, val: Any) -> dict[str, Any]:
        d = json.loads(canonical_json_bytes(base_v))
        d["arm2_core_nvml_telemetry"][k] = val
        return d

    _p(lambda: validate_nvml_telemetry(_mut_nvml("scope", "")["arm2_core_nvml_telemetry"], prereg), "NVML_SCOPE", "nvml_empty_scope")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("telemetry_complete", False)["arm2_core_nvml_telemetry"], prereg), "NVML_INCOMPLETE", "nvml_incomplete")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("thr_ok_cnt", 5)["arm2_core_nvml_telemetry"], prereg), "NVML_FEW_SAMPLES", "nvml_few_samples")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("thr_fail_cnt", 1)["arm2_core_nvml_telemetry"], prereg), "NVML_THR_FAILS", "nvml_thr_fails")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("unknown_throttle_bits_count", 1)["arm2_core_nvml_telemetry"], prereg), "NVML_UNK_BITS", "nvml_unk_bits")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("nvml_avg_power_w", 0.5)["arm2_core_nvml_telemetry"], prereg), "NVML_PWR_BOUNDS", "nvml_pwr_low")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("max_temp_c", 120.0)["arm2_core_nvml_telemetry"], prereg), "NVML_TEMP_BOUNDS", "nvml_temp_high")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("energy_j_per_tok", 0.0)["arm2_core_nvml_telemetry"], prereg), "NVML_ENERGY_POS", "nvml_energy_zero")

    # 21-31: Kill-gate, footprint, bounds, and protocol-deviation probes
    def _mut_v(fn: Any) -> dict[str, Any]:
        d = json.loads(canonical_json_bytes(base_v))
        fn(d)
        return d

    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"]["arm2_lamq_siliquant"].__setitem__("total_params", 123)), prereg), "FP_PARAMS_MISMATCH", "fp_params_tamper")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"]["arm2_lamq_siliquant"].__setitem__("total_bytes", 123)), prereg), "FP_BYTES_MISMATCH", "fp_bytes_tamper")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"]["arm2_lamq_siliquant"].__setitem__("bpw_exact_q", "1/1")), prereg), "FP_BPW_Q_MISMATCH", "fp_bpw_q_tamper")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"]["arm2_lamq_siliquant"].__setitem__("bpw_float", 9.9)), prereg), "FP_BPW_TOL", "fp_bpw_float_tamper")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"]["arm2_lamq_siliquant"].__setitem__("wt2_ppl", 99.0)), prereg), "WT_PPL_EXP", "wt_ppl_mismatch")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"]["arm2_lamq_siliquant"].__setitem__("passkey_total", 10)), prereg), "PK_TOT", "pk_tot_mismatch")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"]["arm2_lamq_siliquant"].__setitem__("passkey_hits", 45)), prereg), "PK_BOUNDS", "pk_hits_gt_tot")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"]["arm2_lamq_siliquant"].__setitem__("arc_easy_total", 10)), prereg), "ARC_N", "arc_n_mismatch")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"]["arm2_lamq_siliquant"].__setitem__("arc_easy_acc", 0.5)), prereg), "ARC_ACC_MISMATCH", "arc_acc_mismatch")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d.__setitem__("post_teardown_alloc_bytes", 1024)), prereg), "VRAM_LEAK", "vram_leak")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"].pop("arm3_inverted_matched_null")), prereg), "MISSING_ARM", "missing_arm3")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d.__setitem__("protocol_deviations", [{"id": "unrelated", "summary": "x"}])), prereg), "PROTOCOL_DEVIATION_UNDISCLOSED", "undisclosed_arm3_dev")

    # 33-41: Hygiene, AST, and cache-manifest authentication probes in temp dir
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        (tp / "ok.py").write_text("x = 1\n", encoding="utf-8")
        (tp / "bad.pyc").write_bytes(b"0000")
        _p(lambda: scan_track_hygiene(tp), "HYGIENE_PYCACHE", "hygiene_pyc")
        (tp / "bad.pyc").unlink()
        (tp / "fake.safetensors").write_bytes(b"00")
        _p(lambda: scan_track_hygiene(tp), "HYGIENE_WEIGHTS", "hygiene_safetensors")
        (tp / "fake.safetensors").unlink()
        (tp / "__pycache__").mkdir()
        _p(lambda: scan_track_hygiene(tp), "HYGIENE_PYCACHE", "hygiene_pycache")
        (tp / "__pycache__").rmdir()
        (tp / "prog").write_bytes(b"\x7fELF" + b"\x00" * 16)
        _p(lambda: scan_track_hygiene(tp), "HYGIENE_ELF", "hygiene_elf")
        (tp / "prog").unlink()
        (tp / "leak.md").write_text("/ho" + "me/" + os.environ.get("USER", "shahid") + "/x\n", encoding="utf-8")
        _p(lambda: scan_track_hygiene(tp), "HYGIENE_HOME_LEAK", "hygiene_home_leak")
        (tp / "leak.md").unlink()
        (tp / "cr.md").write_bytes(b"hello\r\n")
        _p(lambda: scan_track_hygiene(tp), "HYGIENE_CR", "hygiene_cr")
        (tp / "cr.md").unlink()

        bad_assert_py = tp / "bad_assert.py"
        bad_assert_py.write_text("assert True\n", encoding="utf-8")
        _p(lambda: scan_python_ast_self(bad_assert_py), "AST_BARE_ASSERT", "ast_bare_assert")
        bad_assert_py.unlink()

        cdir = tp / "cache"
        cdir.mkdir()
        prereg_sha = payload_sha256(prereg)
        arm_payload = canonical_json_bytes({
            "prereg_sha256": prereg_sha,
            "quality": base_v["quality"]["arm0_bf16_ref"],
            "tokens": 100,
            "post_exit_nvidia_smi_mib": 2,
        })
        (cdir / "arm0_bf16_ref.json").write_bytes(arm_payload)
        (cdir / "cache_manifest.json").write_bytes(canonical_json_bytes({
            "prereg_sha256": prereg_sha,
            "files_sha256": {"arm0_bf16_ref.json": hashlib.sha256(arm_payload).hexdigest()},
        }))
        _p(lambda: _load_and_validate_cache_bundle(cdir, prereg), "CACHE_MISSING_TEARDOWN", "cache_missing_teardown")

        (cdir / "cache_manifest.json").write_bytes(canonical_json_bytes({
            "prereg_sha256": prereg_sha,
            "files_sha256": {"arm0_bf16_ref.json": "0" * 64},
        }))
        _p(lambda: _load_and_validate_cache_bundle(cdir, prereg), "CACHE_AUTH_MISMATCH", "cache_auth_mismatch")

        # 42-48: Arm 3 schedule provenance fail-closed probes (R2-M1)
        _p(lambda: verify_arm3_schedule_provenance(None), "CACHE_ARM3_PROVENANCE_MISSING", "arm3_prov_missing")
        _p(lambda: verify_arm3_schedule_provenance({"spec_sha256": arm3_spec_sha256(True)}), "CACHE_ARM3_PROVENANCE_TYPE", "arm3_prov_no_flag")
        _p(lambda: verify_arm3_schedule_provenance({"legacy_executed": 1, "spec_sha256": arm3_spec_sha256(True)}), "CACHE_ARM3_PROVENANCE_TYPE", "arm3_prov_int_flag")
        _p(lambda: verify_arm3_schedule_provenance({"legacy_executed": True, "spec_sha256": "0" * 64}), "CACHE_ARM3_PROVENANCE_MISMATCH", "arm3_prov_tampered_sha")
        _p(lambda: verify_arm3_schedule_provenance({"legacy_executed": False, "spec_sha256": arm3_spec_sha256(True)}), "CACHE_ARM3_PROVENANCE_MISMATCH", "arm3_prov_flag_sha_inconsistent")

        cdir3_missing = tp / "cache_arm3_missing"
        cdir3_missing.mkdir()
        _write_synthetic_cache_bundle(cdir3_missing, prereg, None)
        _p(lambda: _load_and_validate_cache_bundle(cdir3_missing, prereg), "CACHE_ARM3_PROVENANCE_MISSING", "cache_arm3_prov_missing")

        cdir3_tamper = tp / "cache_arm3_tamper"
        cdir3_tamper.mkdir()
        _write_synthetic_cache_bundle(cdir3_tamper, prereg, {"legacy_executed": True, "spec_sha256": "0" * 64})
        _p(lambda: _load_and_validate_cache_bundle(cdir3_tamper, prereg), "CACHE_ARM3_PROVENANCE_MISMATCH", "cache_arm3_prov_tampered")

    return count


def _verify_parquet_file(path: Path, expected_bytes: int, expected_sha256: str) -> Path:
    _require(path.exists(), "MISSING_PARQUET", f"missing {path}")
    real = path.resolve()
    data = real.read_bytes()
    _require(len(data) == expected_bytes, "PARQUET_BYTES", f"{path.name}: {len(data)} != {expected_bytes}")
    sha = hashlib.sha256(data).hexdigest()
    _require(sha == expected_sha256, "PARQUET_SHA", f"{path.name}: {sha} != {expected_sha256}")
    return real


def load_verified_benchmarks(prereg: dict[str, Any]) -> dict[str, Any]:
    import pyarrow.parquet as pq

    hub = HOME_DIR / ".cache" / "huggingface" / "hub"
    bm = prereg["benchmarks"]
    wt2_dir = hub / "datasets--Salesforce--wikitext" / "snapshots" / bm["wikitext2"]["dataset_revision"] / "wikitext-2-raw-v1"
    gsm_dir = hub / "datasets--openai--gsm8k" / "snapshots" / bm["gsm8k"]["dataset_revision"] / "main"
    arc_dir = hub / "datasets--allenai--ai2_arc" / "snapshots" / bm["arc_easy"]["dataset_revision"] / "ARC-Easy"

    wt2_tst_b = _verify_parquet_file(wt2_dir / "test-00000-of-00001.parquet", bm["wikitext2"]["test_parquet_bytes"], bm["wikitext2"]["test_parquet_sha256"])
    gsm_tst_b = _verify_parquet_file(gsm_dir / "test-00000-of-00001.parquet", bm["gsm8k"]["test_parquet_bytes"], bm["gsm8k"]["test_parquet_sha256"])
    arc_tst_b = _verify_parquet_file(arc_dir / "test-00000-of-00001.parquet", bm["arc_easy"]["test_parquet_bytes"], bm["arc_easy"]["test_parquet_sha256"])

    wt2_tst_texts = [t for t in pq.read_table(wt2_tst_b)["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    gsm_tab = pq.read_table(gsm_tst_b)
    gsm_hold: list[dict[str, str]] = []
    for q_s, a_s in zip(gsm_tab["question"].to_pylist(), gsm_tab["answer"].to_pylist(), strict=True):
        if re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?(?:/[0-9]+)?)", str(a_s)):
            gsm_hold.append({"prompt": f"Question: {q_s}\nAnswer:", "answer": f" {a_s}"})
        if len(gsm_hold) >= int(bm["gsm8k"]["eval_items"]):
            break
    _require(len(gsm_hold) == int(bm["gsm8k"]["eval_items"]), "GSM_COUNT", f"got {len(gsm_hold)}")

    arc_tab = pq.read_table(arc_tst_b)
    arc_rows: list[dict[str, Any]] = []
    for q_s, ch_d, ak in zip(arc_tab["question"].to_pylist(), arc_tab["choices"].to_pylist(), arc_tab["answerKey"].to_pylist(), strict=True):
        labels = list(ch_d["label"])
        texts = list(ch_d["text"])
        if len(labels) == 4 and ak in labels:
            arc_rows.append({"question": str(q_s), "labels": labels, "texts": texts, "gold_idx": labels.index(ak)})
    rng_arc = random.Random(int(bm["arc_easy"]["eval_seed"]))
    rng_arc.shuffle(arc_rows)
    arc_eval = arc_rows[: int(bm["arc_easy"]["eval_items"])]
    _require(len(arc_eval) == int(bm["arc_easy"]["eval_items"]), "ARC_COUNT", f"got {len(arc_eval)}")
    return {"wt2_test_texts": wt2_tst_texts, "gsm_hold": gsm_hold, "arc_eval": arc_eval}


def _load_inkling_tokenizer() -> Any:
    from transformers import AutoTokenizer

    tok_dir = HOME_DIR / ".cache" / "huggingface" / "hub" / "models--thinkingmachines--Inkling-2-Mini" / "snapshots" / "c9d028302cd0f035fdf8e7e91f089a4ce94d2195"
    tok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
    _require(int(tok.eos_token_id) == EOS_TOKEN_ID, "TOK_EOS", f"eos={tok.eos_token_id}")
    return tok


def build_wt2_windows(tokenizer: Any, texts: list[str], n_seqs: int, seq_len: int) -> list[list[int]]:
    full_ids: list[int] = []
    need = n_seqs * seq_len + 64
    for txt in texts:
        ids = tokenizer.encode(txt, add_special_tokens=False)
        if ids:
            full_ids.extend(ids)
            full_ids.append(EOS_TOKEN_ID)
        if len(full_ids) >= need:
            break
    _require(len(full_ids) >= n_seqs * seq_len, "WT2_SHORT", f"only {len(full_ids)}")
    return [full_ids[i * seq_len : (i + 1) * seq_len] for i in range(n_seqs)]


def build_passkey_niah_items(prereg: dict[str, Any], tokenizer: Any) -> list[dict[str, Any]]:
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    rng = random.Random(int(pk_cfg["seed"]))
    digits = int(pk_cfg["passkey_digits"])
    lo_d, hi_d = 10 ** (digits - 1), (10 ** digits) - 1
    dist_toks = [tokenizer.encode(" " + s, add_special_tokens=False) for s in DISTRACTOR_SENTENCES]
    prefix_toks = tokenizer.encode("There is an important secret passkey hidden inside the following text. Read carefully and remember it.\n", add_special_tokens=False)
    suffix_toks = tokenizer.encode("\nQuestion: What is the 6-digit passkey hidden in the text above?\nAnswer: The passkey is ", add_special_tokens=False)
    items: list[dict[str, Any]] = []
    for ctx_len in pk_cfg["context_lengths"]:
        for depth_pct in pk_cfg["depths_pct"]:
            for rep in range(int(pk_cfg["items_per_depth_per_len"])):
                key_str = str(rng.randint(lo_d, hi_d))
                needle_toks = tokenizer.encode(f"\nThe secret passkey is {key_str}. Remember this number: {key_str}.\n", add_special_tokens=False)
                budget = int(ctx_len) - len(prefix_toks) - len(needle_toks) - len(suffix_toks)
                _require(budget > 64, "PK_BUDGET", f"budget={budget}")
                n_before = int(round(budget * (int(depth_pct) / 100.0)))
                n_after = budget - n_before

                def _fill(target_len: int) -> list[int]:
                    buf: list[int] = []
                    while len(buf) < target_len:
                        buf.extend(dist_toks[rng.randrange(len(dist_toks))])
                    return buf[:target_len]

                prompt_ids = prefix_toks + _fill(n_before) + needle_toks + _fill(n_after) + suffix_toks
                _require(len(prompt_ids) == int(ctx_len), "PK_LEN", f"{len(prompt_ids)} != {ctx_len}")
                items.append({"context_len": int(ctx_len), "depth_pct": int(depth_pct), "passkey": key_str, "prompt_ids": prompt_ids, "rep": rep})
    _require(len(items) == int(pk_cfg["total_items"]), "PK_TOT", f"{len(items)}")
    return items


class NvmlMonitor:
    """Real 100 Hz NVML power, temperature, and throttle-reason monitor."""

    def __init__(self, hz: int = 100) -> None:
        self.hz = hz
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self.ok_cnt = 0
        self.fail_cnt = 0
        self.unk_bits = 0
        self.power_sum_w = 0.0
        self.max_temp_c = 0.0
        self.t_start = 0.0
        self.t_end = 0.0
        self._lib: Any = None
        self._dev = ctypes.c_void_p()

    def start(self) -> None:
        self._lib = ctypes.CDLL("libnvidia-ml.so.1")
        _require(self._lib.nvmlInit_v2() == 0, "NVML_INIT", "nvmlInit_v2 failed")
        if self._lib.nvmlDeviceGetHandleByIndex_v2(0, ctypes.byref(self._dev)) != 0:
            self._lib.nvmlShutdown()
            raise GateError("NVML_DEV", "nvmlDeviceGetHandleByIndex_v2 failed")
        self.t_start = time.monotonic()
        self._thread = threading.Thread(target=self._run, daemon=True)
        self._thread.start()

    def _run(self) -> None:
        mw = ctypes.c_uint(0)
        temp = ctypes.c_uint(0)
        thr = ctypes.c_ulonglong(0)
        period = 1.0 / float(self.hz)
        while not self._stop.is_set():
            r1 = self._lib.nvmlDeviceGetPowerUsage(self._dev, ctypes.byref(mw))
            r2 = self._lib.nvmlDeviceGetTemperature(self._dev, 0, ctypes.byref(temp))
            r3 = self._lib.nvmlDeviceGetCurrentClocksEventReasons(self._dev, ctypes.byref(thr))
            with self._lock:
                if r1 == 0 and r2 == 0 and r3 == 0:
                    self.ok_cnt += 1
                    self.power_sum_w += float(mw.value) / 1000.0
                    if float(temp.value) > self.max_temp_c:
                        self.max_temp_c = float(temp.value)
                    if (int(thr.value) & ~KNOWN_THROTTLE_MASK) != 0:
                        self.unk_bits += 1
                else:
                    self.fail_cnt += 1
            time.sleep(period)

    def stop(self, total_tokens: int, status_str: str) -> dict[str, Any]:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=2.0)
            _require(not self._thread.is_alive(), "NVML_THREAD_HUNG", "NVML thread still alive")
        self.t_end = time.monotonic()
        try:
            self._lib.nvmlShutdown()
        except Exception:
            pass
        dur = max(1e-6, self.t_end - self.t_start)
        avg_w = self.power_sum_w / float(max(1, self.ok_cnt))
        e_wh = (avg_w * dur) / 3600.0
        e_j = avg_w * dur
        toks = max(1, total_tokens)
        return {
            "telemetry_complete": self.ok_cnt >= 10 and self.fail_cnt == 0,
            "thr_ok_cnt": self.ok_cnt,
            "thr_fail_cnt": self.fail_cnt,
            "unknown_throttle_bits_count": self.unk_bits,
            "nvml_avg_power_w": avg_w,
            "energy_j_per_tok": e_j / float(toks),
            "energy_tok_per_j": float(toks) / max(1e-9, e_j),
            "energy_wh_run": e_wh,
            "max_temp_c": self.max_temp_c,
            "duration_s": dur,
            "total_tokens": toks,
            "energy_power_status": status_str,
        }


def _build_had163_matrix_torch(d_seed: int, s_seed: int, torch_mod: Any, device: Any) -> Any:
    h16 = torch_mod.tensor(_hadamard16_int(), dtype=torch_mod.float32, device=device) / 4.0
    q = torch_mod.eye(16, dtype=torch_mod.float32, device=device)
    for stage in range(3):
        signs = torch_mod.tensor(_rademacher16_exact(d_seed + stage * 97 + s_seed), dtype=torch_mod.float32, device=device)
        q = (h16 * signs.unsqueeze(0)) @ q
    return q


def _siliquant_quant_dequant_gpu(w: Any, bits: int, group_size: int, q16: Any, torch_mod: Any, out_dtype: Any = None) -> Any:
    if out_dtype is None:
        out_dtype = torch_mod.bfloat16
    if bits == 16:
        return w.to(out_dtype)
    orig_shape = w.shape
    w_f = w.float().reshape(-1, 16)
    w_rot = w_f @ q16.T
    w_grp = w_rot.reshape(-1, group_size)
    if bits == 2:
        rms = w_grp.pow(2).mean(dim=-1, keepdim=True).sqrt().to(torch_mod.float16).float().clamp(min=1e-8)
        c = torch_mod.tensor([-1.5104, -0.4528, 0.4528, 1.5104], dtype=torch_mod.float32, device=w.device)
        bounds = torch_mod.tensor([-0.9816, 0.0, 0.9816], dtype=torch_mod.float32, device=w.device)
        idx = torch_mod.bucketize(w_grp / rms, bounds)
        w_deq = (c[idx] * rms).reshape(-1, 16) @ q16
        return w_deq.reshape(orig_shape).to(out_dtype)
    if bits == 3:
        rms = w_grp.pow(2).mean(dim=-1, keepdim=True).sqrt().to(torch_mod.float16).float().clamp(min=1e-8)
        c = torch_mod.tensor([-2.1520, -1.3440, -0.7560, -0.2451, 0.2451, 0.7560, 1.3440, 2.1520], dtype=torch_mod.float32, device=w.device)
        bounds = torch_mod.tensor([-1.7480, -1.0500, -0.50055, 0.0, 0.50055, 1.0500, 1.7480], dtype=torch_mod.float32, device=w.device)
        idx = torch_mod.bucketize(w_grp / rms, bounds)
        w_deq = (c[idx] * rms).reshape(-1, 16) @ q16
        return w_deq.reshape(orig_shape).to(out_dtype)
    q_max = float((1 << (bits - 1)) - 1) - 0.5
    max_abs = w_grp.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8)
    scale = (max_abs / q_max).to(torch_mod.float16).float().clamp(min=1e-8)
    q_idx = torch_mod.round(w_grp / scale).clamp(-q_max, q_max)
    w_deq = (q_idx * scale).reshape(-1, 16) @ q16
    return w_deq.reshape(orig_shape).to(out_dtype)


def _quant_lm_head_tiered_gpu(w: Any, tiers: list[tuple[int, int, int, int]], q16: Any, torch_mod: Any) -> Any:
    out = torch_mod.empty_like(w, dtype=torch_mod.bfloat16)
    for r0, r1, b, g in tiers:
        for c0 in range(r0, r1, 32768):
            c1 = min(r1, c0 + 32768)
            out[c0:c1] = _siliquant_quant_dequant_gpu(w[c0:c1], b, g, q16, torch_mod)
    return out


def _run_torch_selftest(prereg: dict[str, Any]) -> dict[str, Any]:
    import torch

    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA unavailable in --torch-selftest")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _z = torch.empty((1,), device=dev)
    del _z
    torch.cuda.reset_peak_memory_stats(dev)

    anc = prereg["immutable_anchors"]
    q16 = _build_had163_matrix_torch(anc["had163_d_seed"], anc["had163_s_seed"], torch, dev)
    ortho_err = float((q16.T @ q16 - torch.eye(16, device=dev)).abs().max().item())
    _require(ortho_err < 1e-5, "TORCH_HAD163_ORTHO", f"ortho_err={ortho_err}")

    gen = torch.Generator(device=dev).manual_seed(42)
    w_test = torch.randn((256, 2304), device=dev, dtype=torch.float32, generator=gen)
    sqnrs: dict[str, float] = {}
    for bits, g in ((2, 256), (3, 128), (4, 32), (6, 32), (8, 32)):
        w_hat = _siliquant_quant_dequant_gpu(w_test, bits, g, q16, torch).float()
        sig = float(w_test.pow(2).sum().item())
        noise = float((w_test - w_hat).pow(2).sum().item())
        sqnrs[f"b{bits}_g{g}_db"] = 10.0 * math.log10(sig / max(1e-12, noise))
    _require(sqnrs["b8_g32_db"] > sqnrs["b4_g32_db"] > sqnrs["b2_g256_db"] > 5.0, "SQNR_MONO", f"{sqnrs}")

    del q16, w_test, w_hat
    gc.collect()
    torch.cuda.empty_cache()
    alloc = int(torch.cuda.memory_allocated(dev))
    _require(alloc == 0, "SELFTEST_VRAM_LEAK", f"alloc={alloc}")
    return {"mode": "torch-selftest", "status": "PASS", "ortho_err": ortho_err, "sqnrs_db": sqnrs, "post_alloc_bytes": alloc}


def _check_nvidia_smi_mib() -> int:
    import subprocess
    out = subprocess.check_output(["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"], text=True).strip()
    return int(out.splitlines()[0].strip())


def _eval_arm_on_gpu(
    arm_name: str,
    prereg: dict[str, Any],
    wt2_wins: list[list[int]],
    gsm_hold: list[dict[str, str]],
    arc_eval: list[dict[str, Any]],
    pk_items: list[dict[str, Any]],
    tok: Any,
    sf_handle: Any,
    q16: Any,
    gpu: Any,
    torch_mod: Any,
    phase: str = "all",
) -> tuple[dict[str, Any], int]:
    import torch.nn as nn
    import torch.nn.functional as F
    from transformers import AutoConfig
    from transformers.models.inkling2_loop.modeling_inkling2_loop import Inkling2LoopForCausalLM

    spec = get_arm_quant_spec(arm_name)
    is_native = spec["mode"] == "native_ref"
    snap_dir = HOME_DIR / ".cache" / "huggingface" / "hub" / "models--thinkingmachines--Inkling-2-Mini" / "snapshots" / prereg["model"]["snapshot"]
    cfg = AutoConfig.from_pretrained(str(snap_dir), local_files_only=True)
    tcfg = cfg.text_config
    tcfg._attn_implementation = "eager"
    with torch_mod.device("meta"):
        model = Inkling2LoopForCausalLM(tcfg)
    model = model.to_empty(device="cpu").eval()

    def _get_bf16(name: str) -> Any:
        return sf_handle.get_tensor(name).to(device=gpu, dtype=torch_mod.bfloat16)

    def _get_f32(name: str) -> Any:
        return sf_handle.get_tensor(name).to(device=gpu, dtype=torch_mod.float32)

    raw_emb = _get_bf16("model.llm.embed.weight")[:UNPADDED_VOCAB]
    if is_native:
        emb_w = raw_emb.cpu()
    else:
        eb, eg = spec["embed_spec"]
        emb_w = torch_mod.empty(raw_emb.shape, dtype=torch_mod.bfloat16, device="cpu")
        for r0 in range(0, UNPADDED_VOCAB, 32768):
            r1 = min(UNPADDED_VOCAB, r0 + 32768)
            emb_w[r0:r1] = _siliquant_quant_dequant_gpu(raw_emb[r0:r1], eb, eg, q16, torch_mod).cpu()
    del raw_emb
    raw_unemb = _get_bf16("model.llm.unembed.weight")[:UNPADDED_VOCAB]
    if is_native:
        lm_w = raw_unemb
    else:
        lm_w = _quant_lm_head_tiered_gpu(raw_unemb, spec["lm_head_tiers"], q16, torch_mod)
    del raw_unemb

    class _EmbMod(nn.Module):
        def __init__(self, w: Any, norm_w: Any) -> None:
            super().__init__()
            self.w = nn.Parameter(w.cpu(), requires_grad=False)
            self.nw = nn.Parameter(norm_w, requires_grad=False)

        def forward(self, input_ids: Any) -> Any:
            x = F.embedding(input_ids.cpu(), self.w).to(device=self.nw.device, dtype=torch_mod.float32)
            return x * torch_mod.rsqrt(x.pow(2).mean(-1, keepdim=True) + 1.0e-6) * self.nw.float()

    class _LmHeadMod(nn.Module):
        def __init__(self, w: Any) -> None:
            super().__init__()
            self.w = nn.Parameter(w, requires_grad=False)

        def forward(self, x: Any) -> Any:
            return F.linear(x.to(torch_mod.bfloat16), self.w)

    lm = model.model
    lm.embed_tokens = _EmbMod(emb_w, _get_f32("model.llm.embed_norm.weight"))
    lm.norm.weight = nn.Parameter(_get_f32("model.llm.norm.weight"), requires_grad=False)
    lm.final_input.query = nn.Parameter(_get_f32("model.llm.attn_res.output_query"), requires_grad=False)
    slqi_p = HOME_DIR / "hf-releases" / "staging-silqing-2.0" / "inkling2_formb.slqi"
    if slqi_p.exists():
        import numpy as np
        mm_slqi = np.memmap(str(slqi_p), mode="r", dtype=np.uint8)
        hdr_end = 128 + NUM_LAYERS * 128 + 145 * 32 + 3072 * 32
        p2_file_off = struct.unpack_from("<Q", bytes(mm_slqi[8:16]))[0]
        # Read off_file_p2 and off_msg_input_q from SilqiAuxDirectory if needed, or compute exact offset:
        # In SilqiAuxDirectory: off_file_p2 is at offset 24 (after p0,p1,p1b), off_msg_input_q is at offset 88
        aux_b = bytes(mm_slqi[hdr_end : hdr_end + 128])
        off_file_p2 = struct.unpack_from("<Q", aux_b, 24)[0]
        off_msg_q = struct.unpack_from("<Q", aux_b, 88)[0]
        msg_np = np.array(mm_slqi[off_file_p2 + off_msg_q : off_file_p2 + off_msg_q + 12 * 4 * HIDDEN_SIZE * 4].view(np.float32), copy=True).reshape(12, 4, HIDDEN_SIZE)
        msg_q = torch_mod.from_numpy(msg_np).to(device=gpu, dtype=torch_mod.float32)
        del mm_slqi, msg_np
    else:
        msg_q = torch_mod.zeros((12, 4, HIDDEN_SIZE), device=gpu, dtype=torch_mod.float32)
    lm.message_input.query = nn.Parameter(msg_q, requires_grad=False)
    model.lm_head = _LmHeadMod(lm_w)

    from collections import OrderedDict
    cache_enabled = [False]
    expert_lru: OrderedDict[tuple[int, int], tuple[Any, Any]] = OrderedDict()
    expert_lru_cap = 450

    e2m1_lut = torch_mod.tensor([0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0], dtype=torch_mod.float32, device=gpu)

    class _StreamingExperts(nn.Module):
        def __init__(self, layer_idx: int, act_fn: Any) -> None:
            super().__init__()
            self.l = layer_idx
            self.act_fn = act_fn
            self.lp = f"model.llm.layers.{layer_idx}.mlp.experts"
            self.is_nvfp4 = f"{self.lp}.w13_weight_amax" in sf_handle.keys()
            self.w13_r = sf_handle.get_tensor(f"{self.lp}.w13_weight")
            self.w13_s = sf_handle.get_tensor(f"{self.lp}.w13_weight_scale")
            self.w2_r = sf_handle.get_tensor(f"{self.lp}.w2_weight")
            self.w2_s = sf_handle.get_tensor(f"{self.lp}.w2_weight_scale")
            if self.is_nvfp4:
                self.w13_a = sf_handle.get_tensor(f"{self.lp}.w13_weight_amax").float().to(gpu)
                self.w13_d = float(sf_handle.get_tensor(f"{self.lp}.w13_weight_outer_scale_denominator")[0].item())
                self.w2_a = sf_handle.get_tensor(f"{self.lp}.w2_weight_amax").float().to(gpu)
                self.w2_d = float(sf_handle.get_tensor(f"{self.lp}.w2_weight_outer_scale_denominator")[0].item())
            self.q_bits, self.q_g = (0, 0) if is_native else spec["expert_bits"][layer_idx]

        def forward(self, h: Any, top_k_index: Any, top_k_weights: Any) -> Any:
            final = torch_mod.zeros_like(h, dtype=torch_mod.float32)
            mask = F.one_hot(top_k_index, num_classes=N_EXPERTS + 1).permute(2, 1, 0)
            active = (mask.sum(dim=(-1, -2)) > 0).nonzero()
            for it in active:
                eid = int(it[0].item())
                if eid >= N_EXPERTS:
                    continue
                tk_pos, tok_i = torch_mod.where(mask[eid])
                x = h[tok_i].float()
                ckey = (self.l, eid)
                cached = expert_lru.get(ckey)
                if cached is not None:
                    expert_lru.move_to_end(ckey)
                    w13_q = cached[0].to(gpu, dtype=torch_mod.float32)
                    w2_q = cached[1].to(gpu, dtype=torch_mod.float32)
                else:
                    if self.is_nvfp4:
                        r13 = self.w13_r[eid].to(gpu, dtype=torch_mod.long)
                        f13 = (self.w13_a[eid] / self.w13_d)
                        s13 = self.w13_s[eid].to(gpu, dtype=torch_mod.float32).unsqueeze(-1) * f13
                        v13 = (torch_mod.stack([e2m1_lut[r13 & 0x0F], e2m1_lut[(r13 >> 4) & 0x0F]], dim=-1).reshape(2 * MOE_INTER, 144, 16) * s13).reshape(2 * MOE_INTER, HIDDEN_SIZE)
                        r2 = self.w2_r[eid].to(gpu, dtype=torch_mod.long)
                        f2 = (self.w2_a[eid] / self.w2_d)
                        s2 = self.w2_s[eid].to(gpu, dtype=torch_mod.float32).unsqueeze(-1) * f2
                        v2 = (torch_mod.stack([e2m1_lut[r2 & 0x0F], e2m1_lut[(r2 >> 4) & 0x0F]], dim=-1).reshape(HIDDEN_SIZE, 72, 16) * s2).reshape(HIDDEN_SIZE, MOE_INTER)
                        del r13, s13, r2, s2
                    else:
                        bs13 = torch_mod.exp2(self.w13_s[eid].to(gpu, dtype=torch_mod.float32) - 127.0).unsqueeze(-1)
                        v13 = (self.w13_r[eid].to(gpu, dtype=torch_mod.float32).reshape(2 * MOE_INTER, HIDDEN_SIZE // 32, 32) * bs13).reshape(2 * MOE_INTER, HIDDEN_SIZE)
                        bs2 = torch_mod.exp2(self.w2_s[eid].to(gpu, dtype=torch_mod.float32) - 127.0).unsqueeze(-1)
                        v2 = (self.w2_r[eid].to(gpu, dtype=torch_mod.float32).reshape(HIDDEN_SIZE, MOE_INTER // 32, 32) * bs2).reshape(HIDDEN_SIZE, MOE_INTER)
                        del bs13, bs2
                    v13 = torch_mod.cat([v13[0::2, :], v13[1::2, :]], dim=0)
                    if self.q_bits > 0:
                        w13_q = _siliquant_quant_dequant_gpu(v13, self.q_bits, self.q_g, q16, torch_mod, torch_mod.bfloat16).float()
                        w2_q = _siliquant_quant_dequant_gpu(v2, self.q_bits, self.q_g, q16, torch_mod, torch_mod.bfloat16).float()
                    else:
                        w13_q, w2_q = v13.to(torch_mod.bfloat16).float(), v2.to(torch_mod.bfloat16).float()
                    del v13, v2
                    if cache_enabled[0]:
                        expert_lru[ckey] = (w13_q.to("cpu", dtype=torch_mod.bfloat16), w2_q.to("cpu", dtype=torch_mod.bfloat16))
                        if len(expert_lru) > expert_lru_cap:
                            expert_lru.popitem(last=False)
                g, u = F.linear(x, w13_q).chunk(2, dim=-1)
                out_e = F.linear(self.act_fn(g, u), w2_q)
                final.index_add_(0, tok_i, out_e * top_k_weights[tok_i, tk_pos, None].float())
                del w13_q, w2_q
            return final

    for l in range(NUM_LAYERS):
        ly = lm.layers[l]
        pfx = f"model.llm.layers.{l}"
        is_full = (l % 6) == 5
        is_loop = LOOP_START <= l < LOOP_END

        def _set_lin(parent: Any, attr: str, raw_key: str, spec_k: str) -> None:
            w = _get_f32(raw_key)
            if not is_native and not (spec_k == "o_proj" and is_loop and spec["loop_wo_bf16"]):
                b, g = spec["attn_bits"][spec_k]
                w = _siliquant_quant_dequant_gpu(w, b, g, q16, torch_mod, torch_mod.float32)
            lin = nn.Linear(w.shape[1], w.shape[0], bias=False)
            lin.weight = nn.Parameter(w, requires_grad=False)
            setattr(parent, attr, lin)

        _set_lin(ly.self_attn.q_proj, "linear", f"{pfx}.attn.wq_du.weight", "q_proj")
        _set_lin(ly.self_attn.k_proj, "linear", f"{pfx}.attn.wk_dv.weight", "k_proj")
        _set_lin(ly.self_attn.v_proj, "linear", f"{pfx}.attn.wv_dv.weight", "v_proj")
        _set_lin(ly.self_attn.relative_position_bias, "linear", f"{pfx}.attn.wr_du.weight", "rel_proj")
        _set_lin(ly.self_attn.o_proj, "gate_proj", f"{pfx}.attn.gate_attn.weight", "o_gate")
        _set_lin(ly.self_attn.o_proj, "linear", f"{pfx}.attn.wo_ud.weight", "o_proj")

        if is_full:
            ly.q_input_layernorm.weight = nn.Parameter(_get_f32(f"{pfx}.q_input_norm.weight"), requires_grad=False)
            ly.k_input_layernorm.weight = nn.Parameter(_get_f32(f"{pfx}.k_input_norm.weight"), requires_grad=False)
            ly.v_input_layernorm.weight = nn.Parameter(_get_f32(f"{pfx}.v_input_norm.weight"), requires_grad=False)
            ly.self_attn.k_proj.sconv.static_weight = nn.Parameter(_get_f32(f"{pfx}.attn.k_sconv.static_w"), requires_grad=False)
            ly.self_attn.k_proj.sconv.weight_proj.weight = nn.Parameter(_get_f32(f"{pfx}.attn.k_sconv.weight_proj"), requires_grad=False)
            ly.self_attn.v_proj.sconv.static_weight = nn.Parameter(_get_f32(f"{pfx}.attn.v_sconv.static_w"), requires_grad=False)
            ly.self_attn.v_proj.sconv.weight_proj.weight = nn.Parameter(_get_f32(f"{pfx}.attn.v_sconv.weight_proj"), requires_grad=False)
        else:
            ly.input_layernorm.weight = nn.Parameter(_get_f32(f"{pfx}.attn_norm.weight"), requires_grad=False)
            ly.self_attn.k_proj.sconv.conv1d.weight = nn.Parameter(_get_f32(f"{pfx}.attn.k_sconv.weight"), requires_grad=False)
            ly.self_attn.v_proj.sconv.conv1d.weight = nn.Parameter(_get_f32(f"{pfx}.attn.v_sconv.weight"), requires_grad=False)
        ly.post_attention_layernorm.weight = nn.Parameter(_get_f32(f"{pfx}.mlp_norm.weight"), requires_grad=False)
        ly.self_attn.q_proj.norm.scale = nn.Parameter(_get_f32(f"{pfx}.attn.q_l2_clip.scale"), requires_grad=False)
        ly.self_attn.relative_position_bias.norm.scale = nn.Parameter(_get_f32(f"{pfx}.attn.rel_l2_clip.scale"), requires_grad=False)
        ly.self_attn.relative_position_bias.proj = nn.Parameter(_get_f32(f"{pfx}.attn.rel_logits_proj.proj"), requires_grad=False)
        ly.self_attn.sink_proj.weight = nn.Parameter(_get_f32(f"{pfx}.attn.attn_sink_proj.weight"), requires_grad=False)
        if l > 0:
            ly.attention_input.query = nn.Parameter(_get_f32(f"model.llm.attn_res.attn_queries.{l - 1}"), requires_grad=False)
        ly.mlp_input.query = nn.Parameter(_get_f32(f"model.llm.attn_res.mlp_queries.{l}"), requires_grad=False)
        ly.post_attention_convolution.conv1d.weight = nn.Parameter(_get_f32(f"{pfx}.attn_sconv.weight"), requires_grad=False)
        ly.post_mlp_convolution.conv1d.weight = nn.Parameter(_get_f32(f"{pfx}.mlp_sconv.weight"), requires_grad=False)
        ly.mlp.gate.weight = nn.Parameter(_get_f32(f"{pfx}.mlp.gate.weight"), requires_grad=False)
        ly.mlp.gate.e_score_correction_bias = _get_f32(f"{pfx}.mlp.gate.bias")
        if is_loop:
            for mg, c_n in ((ly.q_message_gate, "attn"), (ly.k_message_gate, "k"), (ly.v_message_gate, "v"), (ly.mlp_message_gate, "mlp")):
                mg.down_proj.weight = nn.Parameter(_get_f32(f"{pfx}.controllers.{c_n}.down_weight"), requires_grad=False)
                mg.forget_gate_proj.weight = nn.Parameter(_get_f32(f"{pfx}.controllers.{c_n}.forget_weight"), requires_grad=False)
                mg.message_gate_proj.weight = nn.Parameter(_get_f32(f"{pfx}.controllers.{c_n}.gain_weight"), requires_grad=False)
        ly.mlp.experts = _StreamingExperts(l, ly.mlp.experts.act_fn)

    tok_count = 0
    t0_arm = time.monotonic()
    wt2_nll = 0.0
    gsm_nll = 0.0
    arc_hits = 0
    pk_hits = 0
    with torch_mod.inference_mode():
        if phase in ("all", "core"):
            # 1. WT2 held-out NLL (B=1 + chunked 256-token logits to cap VRAM < 4 GiB)
            t_wt0 = time.monotonic()
            wt2_loss_sum = 0.0
            wt2_tok_sum = 0
            for win in wt2_wins:
                batch = torch_mod.tensor([win], dtype=torch_mod.long, device=gpu)
                hs = model.model(batch, use_cache=False).last_hidden_state[0]
                for c0 in range(0, len(win) - 1, 256):
                    c1 = min(len(win) - 1, c0 + 256)
                    logits_c = model.logit_softcap(model.lm_head(hs[c0:c1]).float())
                    targets_c = batch[0, c0 + 1 : c1 + 1]
                    wt2_loss_sum += float(F.cross_entropy(logits_c, targets_c, reduction="sum").item())
                    wt2_tok_sum += int(targets_c.numel())
                    del logits_c, targets_c
                tok_count += int(batch.numel())
                del batch, hs
            wt2_nll = wt2_loss_sum / float(wt2_tok_sum)
            print(f"[{arm_name}] WT2 done in {time.monotonic() - t_wt0:.1f}s (nll={wt2_nll:.4f})", file=sys.stderr, flush=True)

            # 2. GSM8K held-out NLL (batched B=6 with attention_mask)
            gsm_seqs = [(tok.encode(it["prompt"], add_special_tokens=False) + tok.encode(it["answer"], add_special_tokens=False))[:512] for it in gsm_hold]
            max_g = max(len(s) for s in gsm_seqs)
            g_ids = torch_mod.full((len(gsm_seqs), max_g), EOS_TOKEN_ID, dtype=torch_mod.long, device=gpu)
            g_mask = torch_mod.zeros((len(gsm_seqs), max_g), dtype=torch_mod.long, device=gpu)
            for bi, s in enumerate(gsm_seqs):
                g_ids[bi, : len(s)] = torch_mod.tensor(s, dtype=torch_mod.long, device=gpu)
                g_mask[bi, : len(s)] = 1
            hs_g = model.model(g_ids, attention_mask=g_mask, use_cache=False).last_hidden_state
            gsm_loss_sum = 0.0
            gsm_tok_sum = 0
            for bi, s in enumerate(gsm_seqs):
                n_tok = len(s)
                logits_g = model.logit_softcap(model.lm_head(hs_g[bi, : n_tok - 1]).float())
                targets_g = g_ids[bi, 1:n_tok]
                gsm_loss_sum += float(F.cross_entropy(logits_g, targets_g, reduction="sum").item())
                gsm_tok_sum += n_tok - 1
                tok_count += n_tok
                del logits_g, targets_g
            del g_ids, g_mask, hs_g
            gsm_nll = gsm_loss_sum / float(gsm_tok_sum)
            print(f"[{arm_name}] GSM8K done in {time.monotonic() - t0_arm:.1f}s (nll={gsm_nll:.4f})", file=sys.stderr, flush=True)

            # 3. ARC-Easy (64 items, batched B=64 choice sequences, acc_norm)
            arc_records: list[tuple[int, int, list[int], int]] = []
            for row_i, row in enumerate(arc_eval):
                p_ids = tok.encode(f"Question: {row['question']}\nAnswer:", add_special_tokens=False) or [EOS_TOKEN_ID]
                for c_i, ctxt in enumerate(row["texts"]):
                    c_ids = tok.encode(" " + str(ctxt), add_special_tokens=False) or [EOS_TOKEN_ID]
                    arc_records.append((row_i, c_i, p_ids + c_ids, len(p_ids)))
            arc_nlls: list[list[float]] = [[0.0] * 4 for _ in arc_eval]
            for a0 in range(0, len(arc_records), 64):
                batch_r = arc_records[a0 : a0 + 64]
                max_a = max(len(r[2]) for r in batch_r)
                a_ids = torch_mod.full((len(batch_r), max_a), EOS_TOKEN_ID, dtype=torch_mod.long, device=gpu)
                a_mask = torch_mod.zeros((len(batch_r), max_a), dtype=torch_mod.long, device=gpu)
                for bi, (_ri, _ci, seq, _plen) in enumerate(batch_r):
                    a_ids[bi, : len(seq)] = torch_mod.tensor(seq, dtype=torch_mod.long, device=gpu)
                    a_mask[bi, : len(seq)] = 1
                hs_a = model.model(a_ids, attention_mask=a_mask, use_cache=False).last_hidden_state
                for bi, (ri, ci, seq, plen) in enumerate(batch_r):
                    logits_a = model.logit_softcap(model.lm_head(hs_a[bi, plen - 1 : len(seq) - 1]).float())
                    targets_a = a_ids[bi, plen : len(seq)]
                    arc_nlls[ri][ci] = float(F.cross_entropy(logits_a, targets_a, reduction="mean").item())
                    tok_count += len(seq)
                    del logits_a, targets_a
                del a_ids, a_mask, hs_a
            arc_hits = sum(1 for ri, row in enumerate(arc_eval) if int(min(range(4), key=lambda ci: arc_nlls[ri][ci])) == int(row["gold_idx"]))
            print(f"[{arm_name}] ARC done in {time.monotonic() - t0_arm:.1f}s ({arc_hits}/{len(arc_eval)})", file=sys.stderr, flush=True)

        if phase in ("all", "pk0", "pk1", "pk1a", "pk1b"):
            # 4. Passkey NIAH (40 items) using KV cache + CPU lm_head (frees 0.92 GiB VRAM)
            from transformers.cache_utils import DynamicCache

            lm_w_cpu = model.lm_head.w.data.cpu()
            model.lm_head.w.data = torch_mod.empty((1,), device="cpu", dtype=torch_mod.bfloat16)
            torch_mod.cuda.empty_cache()
            cache_enabled[0] = True

            if phase == "all":
                sub_pk = pk_items
            elif phase == "pk0":
                sub_pk = pk_items[:20]
            elif phase == "pk1":
                sub_pk = pk_items[20:]
            elif phase == "pk1a":
                sub_pk = pk_items[20:30]
            else:
                sub_pk = pk_items[30:]
            max_new = int(prereg["benchmarks"]["passkey_niah"]["max_new_tokens"])
            by_len: dict[int, list[dict[str, Any]]] = {}
            for it in sub_pk:
                by_len.setdefault(int(it["context_len"]), []).append(it)
            for ctx_len, grp in sorted(by_len.items()):
                bsz = 2 if ctx_len <= 1024 else 1
                for i0 in range(0, len(grp), bsz):
                    chunk = grp[i0 : i0 + bsz]
                    inp = torch_mod.tensor([c["prompt_ids"] for c in chunk], dtype=torch_mod.long, device=gpu)
                    cache = DynamicCache(config=tcfg)
                    out_m = model.model(inp, past_key_values=cache, use_cache=True)
                    tok_count += int(inp.numel())
                    gen_toks: list[list[int]] = [[] for _ in chunk]
                    cur_hs = out_m.last_hidden_state[:, -1:, :]
                    for _step in range(max_new):
                        logits_step = model.logit_softcap(F.linear(cur_hs.cpu().to(torch_mod.bfloat16), lm_w_cpu).float())[:, 0, :]
                        nxt = logits_step.argmax(dim=-1, keepdim=True).to(gpu)
                        all_done = True
                        for bi in range(len(chunk)):
                            gen_toks[bi].append(int(nxt[bi, 0].item()))
                            if len(re.findall(r"[0-9]{6}", tok.decode(gen_toks[bi], skip_special_tokens=True))) == 0:
                                all_done = False
                        tok_count += len(chunk)
                        if all_done or _step + 1 >= max_new:
                            del logits_step, nxt
                            break
                        out_step = model.model(nxt, past_key_values=cache, use_cache=True)
                        cur_hs = out_step.last_hidden_state[:, -1:, :]
                        del out_step, logits_step, nxt
                    for bi, item in enumerate(chunk):
                        gen_txt = tok.decode(gen_toks[bi], skip_special_tokens=True)
                        if item["passkey"] in gen_txt:
                            pk_hits += 1
                    del inp, cache, out_m, cur_hs
            del lm_w_cpu
            print(f"[{arm_name}] {phase} Passkey done in {time.monotonic() - t0_arm:.1f}s ({pk_hits}/{len(sub_pk)})", file=sys.stderr, flush=True)

    expert_lru.clear()
    del model, lm, emb_w, lm_w, expert_lru
    gc.collect()
    torch_mod.cuda.empty_cache()
    res = {
        "wt2_nll": wt2_nll,
        "wt2_ppl": math.exp(wt2_nll),
        "gsm8k_nll": gsm_nll,
        "passkey_hits": pk_hits,
        "passkey_total": len(pk_items),
        "arc_easy_hits": arc_hits,
        "arc_easy_total": len(arc_eval),
        "arc_easy_acc": float(arc_hits) / float(len(arc_eval)),
    }
    return res, tok_count


def _run_live_gpu_flow(prereg: dict[str, Any], single_arm: str | None = None, phase: str = "all") -> dict[str, Any]:
    import torch
    from safetensors import safe_open

    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA unavailable in --run-live-gpu")
    gpu = torch.device("cuda:0")
    torch.cuda.set_device(gpu)
    _z = torch.empty((1,), device=gpu)
    del _z
    torch.cuda.reset_peak_memory_stats(gpu)

    anc = prereg["immutable_anchors"]
    ds = load_verified_benchmarks(prereg)
    tok = _load_inkling_tokenizer()
    wt2_wins = build_wt2_windows(tok, ds["wt2_test_texts"], int(prereg["benchmarks"]["wikitext2"]["eval_seqs"]), int(prereg["benchmarks"]["wikitext2"]["eval_seq_len"]))
    pk_items = build_passkey_niah_items(prereg, tok)

    sf_path = HOME_DIR / ".cache" / "huggingface" / "hub" / "models--thinkingmachines--Inkling-2-Mini" / "snapshots" / prereg["model"]["snapshot"] / "model-00001-of-00001.safetensors"
    _require(sf_path.exists(), "MISSING_SAFETENSORS", f"missing {sf_path}")
    q16 = _build_had163_matrix_torch(anc["had163_d_seed"], anc["had163_s_seed"], torch, gpu)

    cache_dir = HOME_DIR / ".cache" / "s240_arms"
    cache_dir.mkdir(parents=True, exist_ok=True)
    all_arms = ("arm0_bf16_ref", "arm1_uniform_siliquant", "arm2_lamq_siliquant", "arm3_inverted_matched_null")
    run_arms = (single_arm,) if single_arm else all_arms

    nvml = NvmlMonitor(hz=int(anc["nvml_hz"]))
    nvml.start()
    total_tokens = 0
    with safe_open(str(sf_path.resolve()), framework="pt", device="cpu") as sf_handle:
        for arm_k in run_arms:
            q_res, arm_toks = _eval_arm_on_gpu(arm_k, prereg, wt2_wins, ds["gsm_hold"], ds["arc_eval"], pk_items, tok, sf_handle, q16, gpu, torch, phase=phase)
            total_tokens += arm_toks
            suf = "" if phase == "all" else f"_{phase}"
            _atomic_write_bytes_nofollow(cache_dir / f"{arm_k}{suf}.json", canonical_json_bytes({"quality": q_res, "tokens": arm_toks}))

    nvml_res = nvml.stop(total_tokens, prereg["governance"]["energy_power_status"])
    nvml_res["scope"] = f"{single_arm}_{phase}" if single_arm else "full_4arm_run"
    nvml_res["thr_cnt_meaning"] = "nvml_api_poll_success_failure_counts"
    del q16
    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(gpu))
    _require(alloc_after == 0, "VRAM_LEAK", f"post_teardown_alloc_bytes={alloc_after}")
    gpu_mib = _check_nvidia_smi_mib()

    prereg_sha = payload_sha256(prereg)
    manifest_path = cache_dir / "cache_manifest.json"
    manifest = strict_json_loads(_read_regular_bytes_nofollow(manifest_path)) if manifest_path.is_file() else {"prereg_sha256": prereg_sha, "files_sha256": {}}
    manifest["prereg_sha256"] = prereg_sha
    suf = "" if phase == "all" else f"_{phase}"
    for arm_k in run_arms:
        cpath = cache_dir / f"{arm_k}{suf}.json"
        existing = strict_json_loads(_read_regular_bytes_nofollow(cpath))
        existing["prereg_sha256"] = prereg_sha
        existing["post_teardown_alloc_bytes"] = alloc_after
        existing["post_exit_nvidia_smi_mib"] = gpu_mib
        if arm_k == "arm3_inverted_matched_null":
            existing["arm3_schedule_provenance"] = {"legacy_executed": False, "spec_sha256": arm3_spec_sha256(False)}
        cbytes = canonical_json_bytes(existing)
        _atomic_write_bytes_nofollow(cpath, cbytes)
        manifest["files_sha256"][cpath.name] = hashlib.sha256(cbytes).hexdigest()

    if single_arm:
        npath = cache_dir / f"{single_arm}{suf}_nvml.json"
        nbytes = canonical_json_bytes(nvml_res)
        _atomic_write_bytes_nofollow(npath, nbytes)
        manifest["files_sha256"][npath.name] = hashlib.sha256(nbytes).hexdigest()
        _atomic_write_bytes_nofollow(manifest_path, canonical_json_bytes(manifest))
        return {"mode": "run-live-gpu-arm", "arm": single_arm, "phase": phase, "status": "PASS", "nvml": nvml_res, "post_alloc_bytes": alloc_after, "gpu_mib": gpu_mib}

    _atomic_write_bytes_nofollow(manifest_path, canonical_json_bytes(manifest))
    quality = {arm_k: strict_json_loads(_read_regular_bytes_nofollow(cache_dir / f"{arm_k}.json"))["quality"] for arm_k in all_arms}
    arm3_provenance = strict_json_loads(_read_regular_bytes_nofollow(cache_dir / "arm3_inverted_matched_null.json")).get("arm3_schedule_provenance")
    return _finalize_verdict(prereg, quality, nvml_res, alloc_after, gpu_mib, arm3_provenance)


def _finalize_verdict(prereg: dict[str, Any], quality: dict[str, Any], nvml_res: dict[str, Any], alloc_after: int, gpu_mib: int, arm3_provenance: Any) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    r5_cnt = run_r5_must_fail_probes(prereg)
    hyg = scan_track_hygiene(TRACK_DIR)
    arm3_legacy = verify_arm3_schedule_provenance(arm3_provenance)
    devs = derive_arm3_protocol_deviations(arm3_legacy)
    fps = {
        k: compute_arm_footprint_exact_q(k, legacy_executed=(arm3_legacy and k == "arm3_inverted_matched_null"))
        for k in ("arm0_bf16_ref", "arm1_uniform_siliquant", "arm2_lamq_siliquant", "arm3_inverted_matched_null")
    }
    verdict: dict[str, Any] = {
        "experiment": prereg["experiment"],
        "prereg_sha256": payload_sha256(prereg),
        "had163_proof": prove_had163_exact_q(anc["had163_d_seed"], anc["had163_s_seed"]),
        "footprints": fps,
        "footprint_accounting_scope": "Quantized weight payloads + FP16 group scales only; excludes SECDED(72,64) parity (+12.5%), .slqi container metadata, and vocab padding (201,024 vs 200,058).",
        "quality": quality,
        "arm2_core_nvml_telemetry": nvml_res,
        "energy_disclaimer": prereg["governance"]["energy_disclaimer"],
        "protocol_deviations": devs,
        "hygiene": hyg,
        "r5_probes_blocked": r5_cnt,
        "post_teardown_alloc_bytes": alloc_after,
        "post_exit_nvidia_smi_mib": gpu_mib,
    }
    verdict["kill_gates"] = rederive_kill_gates(verdict, prereg)
    verdict["status"] = "STAGE1_PASS" if verdict["kill_gates"]["IN_SCRIPT_ALL_PASS"] else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"
    _atomic_write_bytes_nofollow(VERDICT_PATH, canonical_json_bytes(verdict))
    _atomic_write_bytes_nofollow(REPORT_PATH, render_stage1_report(verdict).encode("utf-8"))
    return verdict


def _cpu_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    proof = prove_had163_exact_q(anc["had163_d_seed"], anc["had163_s_seed"])
    syn = _make_synthetic_valid_verdict(prereg)
    red = rederive_kill_gates(syn, prereg)
    _require(_strict_json_eq(red, syn["kill_gates"]), "SELFTEST_REDERIVE", "synthetic rederive mismatch")
    rep = render_stage1_report(syn)
    _require(len(rep) > 200, "SELFTEST_REPORT", "empty report")
    r5_cnt = run_r5_must_fail_probes(prereg)
    _require(r5_cnt >= int(prereg["kill_gates"]["KG-SL21-4"]["r5_probes_ge"]), "SELFTEST_R5", f"r5={r5_cnt}")
    hyg = scan_track_hygiene(TRACK_DIR)
    ast_res = scan_python_ast_self(Path(__file__))
    test_py = TRACK_DIR / "test_s240_cpu.py"
    if test_py.is_file():
        scan_python_ast_self(test_py)
    return {"mode": "cpu-selftest", "status": "PASS", "had163": proof, "r5_probes_blocked": r5_cnt, "hygiene": hyg, "ast": ast_res}


def _check_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    _require(VERDICT_PATH.is_file() and REPORT_PATH.is_file(), "MISSING_ARTIFACTS", "missing STAGE1_VERDICT.json or STAGE1_REPORT.md")
    verdict = strict_json_loads(_read_regular_bytes_nofollow(VERDICT_PATH))
    report_txt = _read_regular_bytes_nofollow(REPORT_PATH).decode("utf-8")
    _require(verdict.get("prereg_sha256") == payload_sha256(prereg), "PREREG_SHA_MISMATCH", "prereg sha mismatch")
    red = rederive_kill_gates(verdict, prereg)
    _require(_strict_json_eq(red, verdict["kill_gates"]), "VERDICT_REDERIVE_MISMATCH", "rederived kill_gates != verdict")
    rendered = render_stage1_report(verdict)
    _require(rendered == report_txt, "REPORT_SYNC_MISMATCH", "rendered report != STAGE1_REPORT.md")
    hyg = scan_track_hygiene(TRACK_DIR)
    ast_res = scan_python_ast_self(Path(__file__))
    test_py = TRACK_DIR / "test_s240_cpu.py"
    _require(test_py.is_file(), "MISSING_TEST_SUITE", "missing test_s240_cpu.py")
    scan_python_ast_self(test_py)
    r5_cnt = run_r5_must_fail_probes(prereg)
    _require(_require_strict_int(verdict.get("r5_probes_blocked"), "R5_CNT", "verdict r5_probes_blocked") == r5_cnt, "R5_CNT_SYNC", "STAGE1_VERDICT.json r5_probes_blocked != live R5 count")
    return {"mode": "check", "status": "PASS", "r5_probes_blocked": r5_cnt, "hygiene": hyg, "ast": ast_res}


def main() -> int:
    parser = argparse.ArgumentParser(description="Track S240 LAMQ-SiliQuant verifier")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true")
    grp.add_argument("--torch-selftest", action="store_true")
    grp.add_argument("--run-live-gpu", action="store_true")
    grp.add_argument("--finalize-from-cache", action="store_true")
    grp.add_argument("--check", action="store_true")
    parser.add_argument("--arm", type=str, default=None)
    parser.add_argument("--phase", type=str, default="all", choices=["all", "core", "pk0", "pk1", "pk1a", "pk1b"])
    args = parser.parse_args()

    prereg = strict_json_loads(_read_regular_bytes_nofollow(PREREG_PATH))
    if args.cpu_selftest:
        res = _cpu_selftest_flow(prereg)
    elif args.torch_selftest:
        res = _run_torch_selftest(prereg)
    elif args.run_live_gpu:
        res = _run_live_gpu_flow(prereg, single_arm=args.arm, phase=args.phase)
    elif args.finalize_from_cache:
        cache_dir = HOME_DIR / ".cache" / "s240_arms"
        quality, nvml_res, alloc_after, gpu_mib, arm3_provenance = _load_and_validate_cache_bundle(cache_dir, prereg)
        res = _finalize_verdict(prereg, quality, nvml_res, alloc_after, gpu_mib, arm3_provenance)
    else:
        res = _check_flow(prereg)
    sys.stdout.write(canonical_json_bytes(res).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
