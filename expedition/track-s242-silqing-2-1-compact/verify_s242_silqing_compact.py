#!/usr/bin/env python3
"""Track S242 (EXP-S242-SILQING-2.1-COMPACT): Silqing-2.1-Compact 3-bit early-layer cure on Inkling-2-Mini."""


from __future__ import annotations

import sys as _sys_bootstrap

_sys_bootstrap.dont_write_bytecode = True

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

sys.dont_write_bytecode = True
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
KNOWN_THROTTLE_MASK = 0x7FF  # 0x7FFULL
ARM_NAMES = ("arm0_silqing20_ref", "arm1_silqing21_compact", "arm2_matched_byte_inverted_null", "arm3_s240_2bit_early_ref")
FWD_TIERS = [(0, 8192, 8, 32), (8192, 32768, 6, 32), (32768, 65536, 4, 32), (65536, 131072, 3, 128), (131072, 200058, 2, 256)]
INV_TIERS = [(0, 68986, 2, 256), (68986, 134522, 3, 128), (134522, 167290, 4, 32), (167290, 191866, 6, 32), (191866, 200058, 8, 32)]
MAX_JSON_BYTES = 16 * 1024 * 1024
VERDICT_KEYSET = {"experiment", "prereg_sha256", "prereg_file_sha256", "had163_proof", "footprints", "footprint_accounting_scope", "quality", "arm1_core_nvml_telemetry", "energy_disclaimer", "hygiene", "r5_probes_blocked", "post_teardown_alloc_bytes", "post_exit_nvidia_smi_mib", "peak_vram_bytes", "peak_vram_gib", "kill_gates", "status"}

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
    """Preregistered S242 per-tensor quant specs (legacy_executed kept for signature parity, must be False)."""
    _require(legacy_executed is False, "LEGACY_NOT_SUPPORTED", "S242 has no legacy executed schedule")
    if arm_name == "arm0_silqing20_ref":
        return {"mode": "siliquant", "expert_bits": {l: (3, 128) if l < 20 else (4, 32) for l in range(NUM_LAYERS)},
                "attn_bits": {k: (4, 32) for k in ("q_proj", "k_proj", "v_proj", "rel_proj", "o_gate", "o_proj")},
                "loop_wo_bf16": True, "embed_spec": (16, 1), "embed_tiers": None, "lm_head_tiers": [(0, UNPADDED_VOCAB, 4, 32)]}
    if arm_name == "arm1_silqing21_compact":
        exp_bits = {}
        for l in range(NUM_LAYERS):
            exp_bits[l] = (3, 128) if l <= 5 else (4, 128) if l == 18 else (3, 128) if l >= 19 else (2, 256)
        return {"mode": "siliquant", "expert_bits": exp_bits,
                "attn_bits": {"q_proj": (4, 32), "k_proj": (4, 32), "v_proj": (8, 32), "rel_proj": (4, 32), "o_gate": (4, 32), "o_proj": (6, 32)},
                "loop_wo_bf16": True, "embed_spec": None, "embed_tiers": list(FWD_TIERS), "lm_head_tiers": list(FWD_TIERS)}
    if arm_name == "arm2_matched_byte_inverted_null":
        three_bit = set(range(6, 18)) | {19}
        exp_bits = {l: (3, 128) if l in three_bit else (2, 256) for l in range(NUM_LAYERS)}
        return {"mode": "siliquant", "expert_bits": exp_bits,
                "attn_bits": {"q_proj": (8, 32), "k_proj": (6, 32), "v_proj": (3, 128), "rel_proj": (4, 32), "o_gate": (4, 32), "o_proj": (3, 128)},
                "loop_wo_bf16": True, "embed_spec": None, "embed_tiers": list(INV_TIERS), "lm_head_tiers": list(INV_TIERS)}
    if arm_name == "arm3_s240_2bit_early_ref":
        exp_bits = {}
        for l in range(NUM_LAYERS):
            exp_bits[l] = (4, 128) if l == 18 else (3, 128) if l >= 19 else (2, 256)
        return {"mode": "siliquant", "expert_bits": exp_bits,
                "attn_bits": {"q_proj": (4, 32), "k_proj": (4, 32), "v_proj": (8, 32), "rel_proj": (4, 32), "o_gate": (4, 32), "o_proj": (6, 32)},
                "loop_wo_bf16": True, "embed_spec": None, "embed_tiers": list(FWD_TIERS), "lm_head_tiers": list(FWD_TIERS)}
    raise GateError("UNKNOWN_ARM", f"unknown arm: {arm_name}")


def tier_bytes_exact(tiers: list[tuple[int, int, int, int]]) -> int:
    total = 0
    covered = 0
    for r0, r1, b, g in tiers:
        _require(type(r0) is int and type(r1) is int and r0 == covered and r1 > r0, "LM_TIER_CONTIG", f"bad tier {r0}..{r1}")
        total += _quant_bytes_exact((r1 - r0) * HIDDEN_SIZE, b, g)
        covered = r1
    _require(covered == UNPADDED_VOCAB, "LM_TIER_VOCAB", f"covered {covered} != {UNPADDED_VOCAB}")
    return total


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

    if spec.get("embed_tiers"):
        emb_bytes = tier_bytes_exact(spec["embed_tiers"])
    else:
        eb, eg = spec["embed_spec"]
        emb_bytes = _quant_bytes_exact(embed_params, eb, eg)
    lm_bytes = tier_bytes_exact(spec["lm_head_tiers"])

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


def arm_spec_sha256(arm_name: str) -> str:
    return payload_sha256(get_arm_quant_spec(arm_name))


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
    _require(set(verdict.keys()) <= VERDICT_KEYSET | {"kill_gates", "status"}, "VERDICT_KEYSET", f"extra keys {sorted(set(verdict.keys()) - VERDICT_KEYSET)}")
    fp = verdict["footprints"]
    arms_q = verdict["quality"]
    for arm_k in ARM_NAMES:
        _require(arm_k in fp and arm_k in arms_q, "MISSING_ARM", f"missing {arm_k}")
        exp_fp = compute_arm_footprint_exact_q(arm_k)
        _require(type(fp[arm_k]["total_params"]) is int and fp[arm_k]["total_params"] == exp_fp["total_params"], "FP_PARAMS_MISMATCH", f"{arm_k} params")
        _require(type(fp[arm_k]["total_bytes"]) is int and fp[arm_k]["total_bytes"] == exp_fp["total_bytes"], "FP_BYTES_MISMATCH", f"{arm_k} bytes")
        _require(fp[arm_k]["bpw_exact_q"] == exp_fp["bpw_exact_q"], "FP_BPW_Q_MISMATCH", f"{arm_k} bpw_q")
        bpw_re = float(Fraction(8 * exp_fp["total_bytes"], exp_fp["total_params"]))
        _require(abs(bpw_re - _require_finite(fp[arm_k]["bpw_float"], "FP_BPW_TOL", arm_k)) < float(anc["bpw_audit_tol"]), "FP_BPW_TOL", f"{arm_k} bpw tol")
    a0_b = _require_strict_int(fp["arm0_silqing20_ref"]["total_bytes"], "A0_B", "arm0 bytes")
    a1_b = _require_strict_int(fp["arm1_silqing21_compact"]["total_bytes"], "A1_B", "arm1 bytes")
    a2_b = _require_strict_int(fp["arm2_matched_byte_inverted_null"]["total_bytes"], "A2_B", "arm2 bytes")
    ratio_10 = Fraction(a1_b, a0_b)
    rel_diff_21 = Fraction(abs(a2_b - a1_b), a1_b)
    kg1 = a1_b <= int(kg["KG-S242-1"]["arm1_total_bytes_le"]) and ratio_10 <= Fraction(str(kg["KG-S242-1"]["arm1_vs_arm0_ratio_le"]))
    def _q(arm, k): return _require_finite(arms_q[arm][k], "Q_FINITE", f"{arm}.{k}")
    for arm_k in ARM_NAMES:
        qd = arms_q[arm_k]
        wt = _q(arm_k, "wt2_nll"); ppl = _q(arm_k, "wt2_ppl"); _q(arm_k, "gsm8k_nll")
        _require(abs(ppl - math.exp(wt)) <= 1e-3 * ppl, "WT_PPL_EXP", f"{arm_k} ppl != exp(nll)")
        ah = _require_strict_int(qd["arc_easy_hits"], "ARC_HITS", arm_k); at = _require_strict_int(qd["arc_easy_total"], "ARC_TOT", arm_k)
        _require(at == int(prereg["benchmarks"]["arc_easy"]["eval_items"]), "ARC_N", f"{arm_k} arc_tot")
        _require(0 <= ah <= at, "ARC_BOUNDS", f"{arm_k} arc_hits")
        _require(abs(_q(arm_k, "arc_easy_acc") - float(ah) / float(at)) <= 1e-12, "ARC_ACC_MISMATCH", f"{arm_k} arc acc")
        ph = _require_strict_int(qd["passkey_hits"], "PK_HITS", arm_k); pt = _require_strict_int(qd["passkey_total"], "PK_TOT", arm_k)
        _require(pt == int(prereg["benchmarks"]["passkey_niah"]["total_items"]), "PK_TOT", f"{arm_k} pk_tot={pt}")
        _require(0 <= ph <= pt, "PK_BOUNDS", f"{arm_k} pk {ph}>{pt}")
    wt_delta = _q("arm1_silqing21_compact", "wt2_nll") - _q("arm0_silqing20_ref", "wt2_nll")
    gsm_delta = _q("arm1_silqing21_compact", "gsm8k_nll") - _q("arm0_silqing20_ref", "gsm8k_nll")
    gsm_adv = _q("arm2_matched_byte_inverted_null", "gsm8k_nll") - _q("arm1_silqing21_compact", "gsm8k_nll")
    kg2 = wt_delta <= float(kg["KG-S242-2"]["wt2_nll_delta_arm1_vs_arm0_le"])
    kg3 = gsm_delta <= float(kg["KG-S242-3"]["gsm8k_nll_delta_arm1_vs_arm0_le"]) and gsm_adv >= float(kg["KG-S242-3"]["gsm8k_adv_arm2null_minus_arm1_ge"])
    pk1 = _require_strict_int(arms_q["arm1_silqing21_compact"]["passkey_hits"], "PK1", "arm1 pk")
    kg4 = pk1 == int(kg["KG-S242-4"]["passkey_hits_eq"])
    _require("arm1_core_nvml_telemetry" in verdict, "NVML_KEY_MISSING", "missing arm1_core_nvml_telemetry")
    validate_nvml_telemetry(verdict["arm1_core_nvml_telemetry"], prereg)
    hyg = verdict["hygiene"]
    r5_cnt = _require_strict_int(verdict.get("r5_probes_blocked"), "R5_CNT", "r5_probes_blocked")
    gpu_mib = _require_strict_int(verdict.get("post_exit_nvidia_smi_mib"), "GPU_MIB", "post_exit_nvidia_smi_mib")
    alloc_after = _require_strict_int(verdict.get("post_teardown_alloc_bytes"), "ALLOC_AFTER", "post_teardown_alloc_bytes")
    _require(alloc_after == 0, "VRAM_LEAK", f"post_teardown_alloc_bytes={alloc_after}")
    peak_bytes = _require_strict_int(verdict.get("peak_vram_bytes"), "PEAK_VRAM_BYTES", "peak_vram_bytes")
    peak_gib = _require_finite(verdict.get("peak_vram_gib"), "PEAK_VRAM", "peak_vram_gib")
    _require(peak_bytes > 0 and abs(peak_gib - peak_bytes / float(1024 ** 3)) <= 1e-12, "PEAK_VRAM_MISMATCH", "peak vram gib != bytes/1024^3")
    kg5 = (rel_diff_21 <= Fraction(str(kg["KG-S242-5"]["matched_byte_rel_diff_le"]))
           and r5_cnt >= int(kg["KG-S242-5"]["r5_probes_ge"])
           and peak_gib < float(kg["KG-S242-5"]["peak_vram_gib_lt"])
           and hyg["weights_count"] == 0 and hyg["elf_count"] == 0 and hyg["pycache_count"] == 0 and hyg["home_leaks"] == 0
           and gpu_mib < int(kg["KG-S242-5"]["post_exit_gpu_mib_lt"]))
    return {"KG-S242-1": kg1, "KG-S242-1_details": {"arm1_total_bytes": a1_b, "arm1_vs_arm0_ratio": float(ratio_10)},
            "KG-S242-2": kg2, "KG-S242-2_details": {"wt2_delta_arm1_vs_arm0": wt_delta},
            "KG-S242-3": kg3, "KG-S242-3_details": {"gsm8k_delta_arm1_vs_arm0": gsm_delta, "gsm8k_adv_arm2null_minus_arm1": gsm_adv},
            "KG-S242-4": kg4, "KG-S242-4_details": {"passkey_hits": pk1},
            "KG-S242-5_in_script": kg5, "KG-S242-5_details": {"matched_byte_rel_diff": float(rel_diff_21), "peak_vram_gib": peak_gib, "r5_probes_blocked": r5_cnt},
            "IN_SCRIPT_ALL_PASS": kg1 and kg2 and kg3 and kg4 and kg5}


def render_stage1_report(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]; fp = verdict["footprints"]; q = verdict["quality"]; nv = verdict["arm1_core_nvml_telemetry"]; hyg = verdict["hygiene"]
    lines = ["# Track S242 (`Silqing-2.1-Compact`): 3-bit Early-Layer Cure for the S240 2-bit Wall", "",
             f"- **In-Script Status:** `{verdict['status']}` (`KG-S242-1={kg['KG-S242-1']}`, `KG-S242-2={kg['KG-S242-2']}`, `KG-S242-3={kg['KG-S242-3']}`, `KG-S242-4={kg['KG-S242-4']}`, `KG-S242-5_in_script={kg['KG-S242-5_in_script']}`, `ALL={kg['IN_SCRIPT_ALL_PASS']}`)",
             f"- **PREREG SHA-256 (canonical payload):** `{verdict['prereg_sha256']}`",
             f"- **PREREG SHA-256 (file bytes):** `{verdict['prereg_file_sha256']}`",
             f"- **Had.16.3 exact orthogonality:** `{verdict['had163_proof']['had163_exact_orthogonal']}` (err_Q={verdict['had163_proof']['ortho_max_err_q']})", "",
             "| Arm | Total Bytes | bpw | WT2 NLL/PPL | GSM8K NLL | Passkey | ARC-Easy |", "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for arm_k in ARM_NAMES:
        qd = q[arm_k]
        lines.append(f"| {arm_k} | {fp[arm_k]['total_bytes']:,} | {fp[arm_k]['bpw_float']:.4f} | {qd['wt2_nll']:.4f} / {qd['wt2_ppl']:.3f} | {qd['gsm8k_nll']:.4f} | {qd['passkey_hits']}/{qd['passkey_total']} | {qd['arc_easy_hits']}/{qd['arc_easy_total']} |")
    lines += ["", f"- **Footprint scope:** {verdict['footprint_accounting_scope']}",
              f"- **Arm1 core NVML (100 Hz, scope={nv['scope']}, UNCONTROLLED_LAPTOP_NOT_CLAIMED):** avg_power={nv['nvml_avg_power_w']:.2f} W, energy_j_per_tok={nv['energy_j_per_tok']:.4f}, energy_tok_per_j={nv['energy_tok_per_j']:.4f}, energy_wh_run={nv['energy_wh_run']:.4f}, max_temp_c={nv['max_temp_c']:.1f}",
              f"- **Energy disclaimer:** {verdict['energy_disclaimer']}",
              f"- **Peak VRAM:** {verdict['peak_vram_gib']:.4f} GiB; post-teardown alloc={verdict['post_teardown_alloc_bytes']} B; post-exit GPU={verdict['post_exit_nvidia_smi_mib']} MiB",
              f"- **Hygiene/R5:** r5={verdict['r5_probes_blocked']}, weights={hyg['weights_count']}, elf={hyg['elf_count']}, pycache={hyg['pycache_count']}, home_leaks={hyg['home_leaks']}", ""]
    return "\n".join(lines)


def _make_synthetic_valid_verdict(prereg: dict[str, Any]) -> dict[str, Any]:
    fps = {k: compute_arm_footprint_exact_q(k) for k in ARM_NAMES}
    def _q(wt, gsm, pk, arc):
        return {"wt2_nll": wt, "wt2_ppl": math.exp(wt), "gsm8k_nll": gsm, "passkey_hits": pk, "passkey_total": 40, "arc_easy_hits": arc, "arc_easy_total": 64, "arc_easy_acc": arc / 64.0}
    q = {"arm0_silqing20_ref": _q(2.090, 1.470, 40, 54), "arm1_silqing21_compact": _q(2.110, 1.490, 40, 53),
         "arm2_matched_byte_inverted_null": _q(2.250, 1.550, 30, 45), "arm3_s240_2bit_early_ref": _q(2.3004, 1.610, 39, 50)}
    peak_b = 6500 * 1024 * 1024
    v: dict[str, Any] = {"experiment": prereg["experiment"], "prereg_sha256": payload_sha256(prereg),
        "prereg_file_sha256": _sha256_bytes_and_len(PREREG_PATH)[0],
        "had163_proof": prove_had163_exact_q(prereg["immutable_anchors"]["had163_d_seed"], prereg["immutable_anchors"]["had163_s_seed"]),
        "footprints": fps, "footprint_accounting_scope": "Quantized weight payloads + FP16 group scales only; excludes SECDED(72,64) parity (+12.5%), .slqi container metadata, and vocab padding (201,024 vs 200,058).",
        "quality": q,
        "arm1_core_nvml_telemetry": {"scope": "arm1_core_only", "thr_cnt_meaning": "nvml_api_poll_success_failure_counts", "telemetry_complete": True, "thr_ok_cnt": 100, "thr_fail_cnt": 0, "unknown_throttle_bits_count": 0, "nvml_avg_power_w": 75.0, "energy_j_per_tok": 1.5, "energy_tok_per_j": 1.0 / 1.5, "energy_wh_run": 0.05, "max_temp_c": 72.0, "energy_power_status": prereg["governance"]["energy_power_status"]},
        "energy_disclaimer": prereg["governance"]["energy_disclaimer"],
        "hygiene": {"weights_count": 0, "elf_count": 0, "pycache_count": 0, "home_leaks": 0, "lone_cr": 0},
        "r5_probes_blocked": 41, "post_teardown_alloc_bytes": 0, "post_exit_nvidia_smi_mib": 2,
        "peak_vram_bytes": peak_b, "peak_vram_gib": peak_b / float(1024 ** 3)}
    v["kill_gates"] = rederive_kill_gates(v, prereg)
    v["status"] = "STAGE1_PASS" if v["kill_gates"]["IN_SCRIPT_ALL_PASS"] else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"
    return v




def _expect_gate_code(fn: Any, expected_code: str, label: str) -> None:
    try:
        fn()
    except GateError as exc:
        _require(exc.code == expected_code, "R5_WRONG_CODE", f"{label}: expected {expected_code}, got {exc.code}")
        return
    raise GateError("R5_DID_NOT_FAIL", f"{label}: did not fail (expected {expected_code})")


def run_r5_must_fail_probes(prereg: dict[str, Any]) -> int:
    """Domain-valid negative-control R5 probes against real verifiers (>=38)."""
    count = 0
    def _p(fn, code, name):
        nonlocal count
        _expect_gate_code(fn, code, name); count += 1
    _p(lambda: strict_json_loads('{"a": NaN}'), "JSON_NONFINITE_CONST", "json_nan")
    _p(lambda: strict_json_loads('{"a": Infinity}'), "JSON_NONFINITE_CONST", "json_inf")
    _p(lambda: strict_json_loads('{"a": 1, "a": 2}'), "JSON_DUP_KEY", "json_dup_key")
    _p(lambda: strict_json_loads('{"a": 1e999}'), "JSON_FLOAT_INF", "json_float_inf")
    _p(lambda: strict_json_loads('{"a": 1e-999}'), "JSON_FLOAT_UNDERFLOW", "json_float_underflow")
    _p(lambda: strict_json_loads('{"a": ' + "9" * 65 + "}"), "JSON_INT_LEN", "json_int_len")
    _p(lambda: strict_json_loads('{"a": 1.' + "0" * 64 + "}"), "JSON_FLOAT_LEN", "json_float_len")
    _p(lambda: strict_json_loads('{"a": 1}\r\n'), "JSON_CR", "json_cr")
    _p(lambda: _quant_bytes_exact(1024, 5, 32), "Q_BITS", "bad_bits_5")
    _p(lambda: _quant_bytes_exact(1024, 4, 64), "Q_GSIZE", "bad_gsize_64")
    _p(lambda: _quant_bytes_exact(100, 4, 32), "Q_DIV", "indivisible_group")
    _p(lambda: _quant_bytes_exact(True, 4, 32), "Q_NPARAMS", "bool_nparams")
    _p(lambda: get_arm_quant_spec("arm99_fake"), "UNKNOWN_ARM", "unknown_arm")
    _p(lambda: tier_bytes_exact([(1, 8192, 8, 32)]), "LM_TIER_CONTIG", "tier_gap")
    _p(lambda: tier_bytes_exact([(0, 8192, 8, 32)]), "LM_TIER_VOCAB", "tier_short")
    _p(lambda: _require_strict_int(True, "STRICT_INT_BOOL", "x"), "STRICT_INT_BOOL", "strict_int_bool")
    _p(lambda: _require_strict_bool(1, "STRICT_BOOL_INT", "x"), "STRICT_BOOL_INT", "strict_bool_int")
    _p(lambda: _require_finite(float("inf"), "FINITE_INF", "x"), "FINITE_INF", "finite_inf")
    base_v = _make_synthetic_valid_verdict(prereg)
    def _mut_nvml(k, val):
        d = json.loads(canonical_json_bytes(base_v)); d["arm1_core_nvml_telemetry"][k] = val; return d
    _p(lambda: validate_nvml_telemetry(_mut_nvml("scope", "")["arm1_core_nvml_telemetry"], prereg), "NVML_SCOPE", "nvml_empty_scope")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("telemetry_complete", False)["arm1_core_nvml_telemetry"], prereg), "NVML_INCOMPLETE", "nvml_incomplete")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("thr_ok_cnt", 5)["arm1_core_nvml_telemetry"], prereg), "NVML_FEW_SAMPLES", "nvml_few")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("thr_fail_cnt", 1)["arm1_core_nvml_telemetry"], prereg), "NVML_THR_FAILS", "nvml_thr_fails")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("unknown_throttle_bits_count", 1)["arm1_core_nvml_telemetry"], prereg), "NVML_UNK_BITS", "nvml_unk")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("nvml_avg_power_w", 0.5)["arm1_core_nvml_telemetry"], prereg), "NVML_PWR_BOUNDS", "nvml_pwr_low")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("max_temp_c", 120.0)["arm1_core_nvml_telemetry"], prereg), "NVML_TEMP_BOUNDS", "nvml_temp_high")
    _p(lambda: validate_nvml_telemetry(_mut_nvml("energy_j_per_tok", 0.0)["arm1_core_nvml_telemetry"], prereg), "NVML_ENERGY_POS", "nvml_energy_zero")
    def _mut_v(fn):
        d = json.loads(canonical_json_bytes(base_v)); fn(d); return d
    A1 = "arm1_silqing21_compact"
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"][A1].__setitem__("total_params", 123)), prereg), "FP_PARAMS_MISMATCH", "fp_params")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"][A1].__setitem__("total_bytes", 123)), prereg), "FP_BYTES_MISMATCH", "fp_bytes")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"][A1].__setitem__("bpw_exact_q", "1/1")), prereg), "FP_BPW_Q_MISMATCH", "fp_bpw_q")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["footprints"][A1].__setitem__("bpw_float", 9.9)), prereg), "FP_BPW_TOL", "fp_bpw_float")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"][A1].__setitem__("wt2_ppl", 99.0)), prereg), "WT_PPL_EXP", "wt_ppl")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"][A1].__setitem__("passkey_total", 10)), prereg), "PK_TOT", "pk_tot")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"][A1].__setitem__("passkey_hits", 45)), prereg), "PK_BOUNDS", "pk_bounds")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"][A1].__setitem__("arc_easy_total", 10)), prereg), "ARC_N", "arc_n")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"][A1].__setitem__("arc_easy_acc", 0.5)), prereg), "ARC_ACC_MISMATCH", "arc_acc")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d.__setitem__("post_teardown_alloc_bytes", 1024)), prereg), "VRAM_LEAK", "vram_leak")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d.__setitem__("peak_vram_gib", 9.9)), prereg), "PEAK_VRAM_MISMATCH", "peak_mismatch")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d["quality"].pop("arm2_matched_byte_inverted_null")), prereg), "MISSING_ARM", "missing_null")
    _p(lambda: rederive_kill_gates(_mut_v(lambda d: d.__setitem__("extra_key", 1)), prereg), "VERDICT_KEYSET", "extra_key")
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td); (tp / "ok.py").write_text("x = 1\n", encoding="utf-8")
        (tp / "bad.pyc").write_bytes(b"0000"); _p(lambda: scan_track_hygiene(tp), "HYGIENE_PYCACHE", "hyg_pyc"); (tp / "bad.pyc").unlink()
        (tp / "fake.safetensors").write_bytes(b"00"); _p(lambda: scan_track_hygiene(tp), "HYGIENE_WEIGHTS", "hyg_w"); (tp / "fake.safetensors").unlink()
        (tp / "__pycache__").mkdir(); _p(lambda: scan_track_hygiene(tp), "HYGIENE_PYCACHE", "hyg_pycache"); (tp / "__pycache__").rmdir()
        (tp / "prog").write_bytes(b"\x7fELF" + b"\x00" * 16); _p(lambda: scan_track_hygiene(tp), "HYGIENE_ELF", "hyg_elf"); (tp / "prog").unlink()
        (tp / "leak.md").write_text("/ho" + "me/" + os.environ.get("USER", "shahid") + "/x\n", encoding="utf-8"); _p(lambda: scan_track_hygiene(tp), "HYGIENE_HOME_LEAK", "hyg_leak"); (tp / "leak.md").unlink()
        (tp / "cr.md").write_bytes(b"hello\r\n"); _p(lambda: scan_track_hygiene(tp), "HYGIENE_CR", "hyg_cr"); (tp / "cr.md").unlink()
        bad = tp / "bad_assert.py"; bad.write_text("assert True\n", encoding="utf-8"); _p(lambda: scan_python_ast_self(bad), "AST_BARE_ASSERT", "ast_assert"); bad.unlink()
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


def _pack_unpack_indices(idx_np: Any, bits: int, np_mod: Any) -> Any:
    flat = idx_np.reshape(-1).astype(np_mod.uint8)
    bitmat = ((flat[:, None] >> np_mod.arange(bits, dtype=np_mod.uint8)[None, ::-1]) & 1).astype(np_mod.uint8)
    packed = np_mod.packbits(bitmat.reshape(-1))
    unpacked_bits = np_mod.unpackbits(packed)[: flat.size * bits].reshape(-1, bits)
    weights = (1 << np_mod.arange(bits, dtype=np_mod.int64)[::-1])
    return (unpacked_bits.astype(np_mod.int64) * weights[None, :]).sum(axis=1).reshape(idx_np.shape)


def _run_torch_selftest(prereg: dict[str, Any]) -> dict[str, Any]:
    """Tiny mock Inkling-2-Mini CPU selftest: pack->dequant->forward parity, strict load, clean modules (<5s)."""
    import types
    import numpy as np
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    dev = torch.device("cpu")
    mock_name = "mock_inkling2_mini_s242"
    _require(mock_name not in sys.modules, "MOCK_MODULE_PREEXISTING", mock_name)
    mock_mod = types.ModuleType(mock_name)
    sys.modules[mock_name] = mock_mod
    try:
        anc = prereg["immutable_anchors"]
        q16 = _build_had163_matrix_torch(anc["had163_d_seed"], anc["had163_s_seed"], torch, dev)
        ortho_err = float((q16.T @ q16 - torch.eye(16, device=dev)).abs().max().item())
        _require(ortho_err < 1e-5, "TORCH_HAD163_ORTHO", f"ortho_err={ortho_err}")
        mock_vocab = 512; hidden = 256
        gen = torch.Generator(device=dev).manual_seed(242)
        w_test = torch.randn((64, hidden), device=dev, dtype=torch.float32, generator=gen)
        sqnrs: dict[str, float] = {}
        for bits, g in ((2, 256), (3, 128), (4, 32), (6, 32), (8, 32)):
            w_hat = _siliquant_quant_dequant_gpu(w_test, bits, g, q16, torch, torch.float32).float()
            sig = float(w_test.pow(2).sum().item()); noise = float((w_test - w_hat).pow(2).sum().item())
            sqnrs[f"b{bits}_g{g}_db"] = 10.0 * math.log10(sig / max(1e-12, noise))
            levels = 1 << bits
            idx = torch.randint(0, levels, (32, hidden), generator=gen).numpy()
            rec = _pack_unpack_indices(idx, bits, np)
            _require(bool(np.array_equal(idx, rec)), "PACK_UNPACK_PARITY", f"bits={bits}")
        _require(sqnrs["b8_g32_db"] > sqnrs["b4_g32_db"] > sqnrs["b2_g256_db"] > 5.0, "SQNR_MONO", f"{sqnrs}")
        mock_tiers = [(0, 128, 8, 32), (128, 256, 6, 32), (256, 384, 4, 32), (384, 448, 3, 128), (448, mock_vocab, 2, 256)]
        class MockInkling(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.embed = nn.Parameter(torch.randn((mock_vocab, hidden), generator=gen) * 0.05, requires_grad=False)
                self.lin = nn.Linear(hidden, hidden, bias=False)
                with torch.no_grad(): self.lin.weight.copy_(torch.randn((hidden, hidden), generator=gen) * 0.05)
                self.lm_head_w = nn.Parameter(torch.randn((mock_vocab, hidden), generator=gen) * 0.05, requires_grad=False)
            def forward(self, input_ids: Any) -> Any:
                ids = input_ids % mock_vocab
                hidden = F.embedding(ids, self.embed)
                hidden = self.lin(hidden)
                w_emb = self.lm_head_w
                return F.linear(hidden, w_emb.to(hidden.dtype))
        mock_mod.MockInkling = MockInkling
        model = MockInkling().eval()
        with torch.no_grad():
            for param in (model.embed, model.lm_head_w):
                tiered = torch.empty((mock_vocab, hidden), dtype=torch.float32)
                for r0, r1, b, g in mock_tiers:
                    tiered[r0:r1] = _siliquant_quant_dequant_gpu(param.data[r0:r1].clone(), b, g, q16, torch, torch.float32)
                param.copy_(tiered)
            tiered_lm = model.lm_head_w.data
        ids = torch.tensor([[0, 511, 512, 9999, 200006]], dtype=torch.long)
        with torch.inference_mode():
            logits_a = model(ids)
        _require(tuple(logits_a.shape) == (1, 5, mock_vocab) and bool(torch.isfinite(logits_a).all().item()), "MOCK_FORWARD", f"{tuple(logits_a.shape)}")
        fresh = MockInkling().eval()
        fresh.load_state_dict(model.state_dict(), strict=True)
        with torch.inference_mode():
            logits_b = fresh(ids)
        fwd_err = float((logits_a - logits_b).abs().max().item())
        _require(fwd_err == 0.0, "MOCK_STRICT_PARITY", f"fwd_err={fwd_err}")
        del model, fresh, q16, w_test, tiered_lm, logits_a, logits_b
    finally:
        sys.modules.pop(mock_name, None)
    _require(mock_name not in sys.modules, "SYS_MODULES_CLEAN", mock_name)
    gc.collect()
    alloc = int(torch.cuda.memory_allocated(0)) if torch.cuda.is_available() else 0
    _require(alloc == 0, "SELFTEST_VRAM_LEAK", f"alloc={alloc}")
    return {"mode": "torch-selftest", "status": "PASS", "device": "cpu", "ortho_err": ortho_err, "sqnrs_db": sqnrs, "mock_vocab": 512, "sys_modules_clean": True, "post_alloc_bytes": alloc}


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
    elif spec.get("embed_tiers"):
        emb_w = _quant_lm_head_tiered_gpu(raw_emb, spec["embed_tiers"], q16, torch_mod).cpu()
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
    os.environ.setdefault("HF_HUB_OFFLINE", "1")
    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA unavailable in --run-live-gpu")
    gpu = torch.device("cuda:0"); torch.cuda.set_device(gpu)
    _z = torch.empty((1,), device=gpu); del _z
    torch.cuda.reset_peak_memory_stats(gpu)
    anc = prereg["immutable_anchors"]
    ds = load_verified_benchmarks(prereg); tok = _load_inkling_tokenizer()
    wt2_wins = sorted(build_wt2_windows(tok, ds["wt2_test_texts"], int(prereg["benchmarks"]["wikitext2"]["eval_seqs"]), int(prereg["benchmarks"]["wikitext2"]["eval_seq_len"])), key=len)
    pk_items = build_passkey_niah_items(prereg, tok)
    sf_path = HOME_DIR / ".cache" / "huggingface" / "hub" / "models--thinkingmachines--Inkling-2-Mini" / "snapshots" / prereg["model"]["snapshot"] / "model-00001-of-00001.safetensors"
    _require(sf_path.exists(), "MISSING_SAFETENSORS", f"missing {sf_path}")
    q16 = _build_had163_matrix_torch(anc["had163_d_seed"], anc["had163_s_seed"], torch, gpu)
    run_arms = (single_arm,) if single_arm else ARM_NAMES
    if single_arm: _require(single_arm in ARM_NAMES, "UNKNOWN_ARM", str(single_arm))
    quality: dict[str, Any] = {}; nvml_res: dict[str, Any] | None = None; peak_bytes = 0
    with safe_open(str(sf_path.resolve()), framework="pt", device="cpu") as sf_handle:
        for arm_k in run_arms:
            torch.cuda.reset_peak_memory_stats(gpu)
            nvml = None
            if arm_k == "arm1_silqing21_compact":
                nvml = NvmlMonitor(hz=int(anc["nvml_hz"])); nvml.start()
            q_res, arm_toks = _eval_arm_on_gpu(arm_k, prereg, wt2_wins, ds["gsm_hold"], ds["arc_eval"], pk_items, tok, sf_handle, q16, gpu, torch, phase=phase)
            if nvml is not None:
                nvml_res = nvml.stop(arm_toks, prereg["governance"]["energy_power_status"])
                nvml_res["scope"] = "arm1_core_only"; nvml_res["thr_cnt_meaning"] = "nvml_api_poll_success_failure_counts"
            peak_bytes = max(peak_bytes, int(torch.cuda.max_memory_allocated(gpu)))
            quality[arm_k] = q_res
    del q16; gc.collect(); torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(gpu))
    _require(alloc_after == 0, "VRAM_LEAK", f"post_teardown_alloc_bytes={alloc_after}")
    _require(nvml_res is not None, "NVML_MISSING", "arm1 NVML telemetry missing (single-arm runs other than arm1 unsupported for finalize)")
    gpu_mib = _check_nvidia_smi_mib()
    if single_arm:
        return {"mode": "run-live-gpu-arm", "arm": single_arm, "phase": phase, "status": "PASS", "quality": quality, "nvml": nvml_res, "peak_vram_bytes": peak_bytes, "post_alloc_bytes": alloc_after, "gpu_mib": gpu_mib}
    verdict = _finalize_verdict(prereg, quality, nvml_res, alloc_after, gpu_mib, peak_bytes)
    alloc_final = int(torch.cuda.memory_allocated(gpu))
    _require(alloc_final == 0, "VRAM_LEAK_FINAL", f"{alloc_final}")
    return verdict


def _finalize_verdict(prereg: dict[str, Any], quality: dict[str, Any], nvml_res: dict[str, Any], alloc_after: int, gpu_mib: int, peak_bytes: int) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    r5_cnt = run_r5_must_fail_probes(prereg); hyg = scan_track_hygiene(TRACK_DIR)
    verdict: dict[str, Any] = {"experiment": prereg["experiment"], "prereg_sha256": payload_sha256(prereg), "prereg_file_sha256": _sha256_bytes_and_len(PREREG_PATH)[0],
        "had163_proof": prove_had163_exact_q(anc["had163_d_seed"], anc["had163_s_seed"]),
        "footprints": {k: compute_arm_footprint_exact_q(k) for k in ARM_NAMES},
        "footprint_accounting_scope": "Quantized weight payloads + FP16 group scales only; excludes SECDED(72,64) parity (+12.5%), .slqi container metadata, and vocab padding (201,024 vs 200,058).",
        "quality": quality, "arm1_core_nvml_telemetry": nvml_res, "energy_disclaimer": prereg["governance"]["energy_disclaimer"],
        "hygiene": hyg, "r5_probes_blocked": r5_cnt, "post_teardown_alloc_bytes": alloc_after, "post_exit_nvidia_smi_mib": gpu_mib,
        "peak_vram_bytes": int(peak_bytes), "peak_vram_gib": int(peak_bytes) / float(1024 ** 3)}
    verdict["kill_gates"] = rederive_kill_gates(verdict, prereg)
    verdict["status"] = "STAGE1_PASS" if verdict["kill_gates"]["IN_SCRIPT_ALL_PASS"] else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"
    _atomic_write_bytes_nofollow(VERDICT_PATH, canonical_json_bytes(verdict))
    _atomic_write_bytes_nofollow(REPORT_PATH, render_stage1_report(verdict).encode("utf-8"))
    return verdict


def _cpu_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    proof = prove_had163_exact_q(anc["had163_d_seed"], anc["had163_s_seed"])
    _require(tier_bytes_exact(FWD_TIERS) == tier_bytes_exact(INV_TIERS), "TIER_BYTE_PARITY", "fwd/inv tier bytes differ")
    fps = {k: compute_arm_footprint_exact_q(k) for k in ARM_NAMES}
    a1 = fps["arm1_silqing21_compact"]["total_bytes"]; a0 = fps["arm0_silqing20_ref"]["total_bytes"]; a2 = fps["arm2_matched_byte_inverted_null"]["total_bytes"]
    _require(a1 <= int(prereg["kill_gates"]["KG-S242-1"]["arm1_total_bytes_le"]), "KG1_BYTES", f"{a1}")
    _require(Fraction(a1, a0) <= Fraction(4, 5), "KG1_RATIO", f"{float(Fraction(a1, a0))}")
    _require(Fraction(abs(a2 - a1), a1) <= Fraction(1, 200), "MATCHED_BYTE_PARITY", f"{float(Fraction(abs(a2 - a1), a1))}")
    s1 = get_arm_quant_spec("arm1_silqing21_compact"); s3 = get_arm_quant_spec("arm3_s240_2bit_early_ref")
    _require(all(s1["expert_bits"][l] == (3, 128) for l in range(6)) and all(s3["expert_bits"][l] == (2, 256) for l in range(6)), "EARLY_BITS", "L0..L5")
    _require(s1["expert_bits"][18] == (4, 128) and s1["attn_bits"]["v_proj"] == (8, 32) and s1["attn_bits"]["o_proj"] == (6, 32), "PROTECTED_BITS", "L18/v/o")
    syn = _make_synthetic_valid_verdict(prereg)
    red = rederive_kill_gates(syn, prereg)
    _require(_strict_json_eq(red, syn["kill_gates"]), "SELFTEST_REDERIVE", "synthetic rederive mismatch")
    _require(red["IN_SCRIPT_ALL_PASS"] is True, "SELFTEST_SYN_PASS", "synthetic verdict must pass all gates")
    _require(len(render_stage1_report(syn)) > 200, "SELFTEST_REPORT", "empty report")
    r5_cnt = run_r5_must_fail_probes(prereg)
    _require(r5_cnt >= int(prereg["kill_gates"]["KG-S242-5"]["r5_probes_ge"]), "SELFTEST_R5", f"r5={r5_cnt}")
    hyg = scan_track_hygiene(TRACK_DIR); ast_res = scan_python_ast_self(Path(__file__))
    test_py = TRACK_DIR / "test_s242_cpu.py"
    if test_py.is_file(): scan_python_ast_self(test_py)
    return {"mode": "cpu-selftest", "status": "PASS", "prereg_file_sha256": _sha256_bytes_and_len(PREREG_PATH)[0], "prereg_sha256": payload_sha256(prereg), "had163": proof, "footprints": fps, "r5_probes_blocked": r5_cnt, "hygiene": hyg, "ast": ast_res}


def _check_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    _require(VERDICT_PATH.is_file() and REPORT_PATH.is_file(), "MISSING_ARTIFACTS", "missing STAGE1_VERDICT.json or STAGE1_REPORT.md")
    verdict = strict_json_loads(_read_regular_bytes_nofollow(VERDICT_PATH))
    _require(type(verdict) is dict and set(verdict.keys()) == VERDICT_KEYSET, "VERDICT_KEYSET", f"{sorted(verdict.keys())}")
    report_txt = _read_regular_bytes_nofollow(REPORT_PATH).decode("utf-8")
    _require(verdict.get("prereg_sha256") == payload_sha256(prereg), "PREREG_SHA_MISMATCH", "canonical prereg sha mismatch")
    _require(verdict.get("prereg_file_sha256") == _sha256_bytes_and_len(PREREG_PATH)[0], "PREREG_FILE_SHA_MISMATCH", "file prereg sha mismatch")
    red = rederive_kill_gates(verdict, prereg)
    _require(_strict_json_eq(red, verdict["kill_gates"]), "VERDICT_REDERIVE_MISMATCH", "rederived kill_gates != verdict")
    _require(render_stage1_report(verdict) == report_txt, "REPORT_SYNC_MISMATCH", "rendered report != STAGE1_REPORT.md")
    hyg = scan_track_hygiene(TRACK_DIR); ast_res = scan_python_ast_self(Path(__file__))
    test_py = TRACK_DIR / "test_s242_cpu.py"
    _require(test_py.is_file(), "MISSING_TEST_SUITE", "missing test_s242_cpu.py")
    scan_python_ast_self(test_py)
    r5_cnt = run_r5_must_fail_probes(prereg)
    _require(_require_strict_int(verdict.get("r5_probes_blocked"), "R5_CNT", "verdict r5") == r5_cnt, "R5_CNT_SYNC", "verdict r5 != recomputed")
    return {"mode": "check", "status": "PASS", "r5_probes_blocked": r5_cnt, "hygiene": hyg, "ast": ast_res}


def main() -> int:
    parser = argparse.ArgumentParser(description="Track S242 Silqing-2.1-Compact verifier")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true"); grp.add_argument("--torch-selftest", action="store_true")
    grp.add_argument("--run-live-gpu", action="store_true"); grp.add_argument("--check", action="store_true")
    parser.add_argument("--arm", type=str, default=None)
    parser.add_argument("--phase", type=str, default="all", choices=["all", "core", "pk0", "pk1", "pk1a", "pk1b"])
    args = parser.parse_args()
    prereg = strict_json_loads(_read_regular_bytes_nofollow(PREREG_PATH))
    if args.cpu_selftest: res = _cpu_selftest_flow(prereg)
    elif args.torch_selftest: res = _run_torch_selftest(prereg)
    elif args.run_live_gpu: res = _run_live_gpu_flow(prereg, single_arm=args.arm, phase=args.phase)
    else: res = _check_flow(prereg)
    sys.stdout.write(canonical_json_bytes(res).decode("utf-8") + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

