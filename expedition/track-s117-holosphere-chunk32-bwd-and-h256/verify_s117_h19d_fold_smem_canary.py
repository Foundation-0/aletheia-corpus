#!/usr/bin/env python3
"""Pure-Q / Pure-Z Fail-Closed Verifier for Track S117 / EXP-Q27d (H19d).

Zero-float, pure-stdlib, self-bound on-disk verifier for:
  1. PREREG-ORDA-V3-UPGRADES (6cf193ea...) source lock & on-disk SHA-256 bindings
  2. sm_86 ptxas & cuobjdump SASS zero-spill / RED.E.ADD.STRONG.SYS receipt
  3. Exact pure-Z [16,11,4] SECDED (16/16 SEC + 120/120 DED) & CTA-SMEM fail-closed
     (ded_count << 16) | sec_count packer oracle
  4. Exact pure-Z FWHT_256 x bent4 + 1 KiB FP16 channel-fold Parseval & gradient oracle
  5. Exact pure-Q recomputation of latency overhead, storm atomic reduction ratios,
     per-arm held-out UTF-8 BPB means/deltas, kill gates G1/G2/G3, and Law-4 verdict
  6. Fail-closed uncontrolled-laptop energy-claim guard (zero mJ/tok, W, or power claims)
"""

from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence as AbcSequence, Set as AbcSet
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple
import unicodedata

SCHEMA_PTXAS = "holosphere.track_s117.h19d_ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s117.h19d_fold_smem_canary_results.v1"
SCHEMA_VERIFY = "holosphere.track_s117.h19d_verification_summary.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
EXPECTED_PREREG_SHA256 = "6cf193ea720392c54a2e66c5b3ef1a0adc04eeacfbbf88acb4c65b611f83bd97"
FOLDED_CELL_SYMBOL = (
    "_ZN9s117_h19d40s117_h19d_cell_folded1k_smem_canary_sm86E"
    "PKhPK5uint4PKfPK6float3S4_S4_PK7__half2PKjP6float4PfSH_PhSH_PjSJ_SJ_ffiii"
)
UNFOLDED_CELL_SYMBOL = (
    "_ZN9s117_h19d40s117_h19d_cell_unfolded_warp_canary_sm86E"
    "PKhPK5uint4PKfPK6float3S4_S4_PKjP6float4PfSE_PhSE_PjSG_SG_ffiii"
)
FOLDED_HEAD_SYMBOL = "_ZN9s117_h19d31s117_h19d_lm_head_folded1k_sm86EPKfPK7__half2Pff"
UNFOLDED_HEAD_SYMBOL = "_ZN9s117_h19d31s117_h19d_lm_head_unfolded_sm86EPKfPff"
OVERFLOW_PROBE_SYMBOL = "_ZN9s117_h19d41s117_h19d_smem_canary_overflow_probe_sm86EjjjPjS0_"
_EXPECTED_KERNEL_SYMBOLS: frozenset[str] = frozenset(
    {
        FOLDED_CELL_SYMBOL,
        UNFOLDED_CELL_SYMBOL,
        FOLDED_HEAD_SYMBOL,
        UNFOLDED_HEAD_SYMBOL,
        OVERFLOW_PROBE_SYMBOL,
    }
)

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_Q_STR_RE = re.compile(r"^-?[0-9]+/[1-9][0-9]*$")
_ALNUM_TOKEN_RE = re.compile(r"[a-z0-9]+")
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")

_FORBIDDEN_ENERGY_KEYS: frozenset[str] = frozenset(
    {
        "w", "pw", "nw", "uw", "mw", "kw", "gw", "tw",
        "wh", "whr", "whrs", "mwh", "kwh",
        "j", "pj", "nj", "uj", "mj", "kj", "gj", "tj",
        "tdp", "pwr", "watt", "watts", "joule", "joules",
        "millijoule", "millijoules", "energy", "power", "edp",
    }
)
_FORBIDDEN_COMPACT_KEY_RE = re.compile(
    r"(?:(?:tera|giga|mega|kilo|milli|micro|nano|pico)?(?:watt|joule)"
    r"|power|energy|mjpertok|mjtok|jpertok|ujpertok|kwh|mwh|whpertok|tdp)"
)
_ENERGY_PFX = r"(?:p|n|u|\u03bc|m|k|g|t|pico|nano|micro|milli|kilo|mega|giga|tera)"
_ENERGY_UNIT = r"(?:watt[^a-z0-9]*hours?|watthours?|watts?|joules?|whrs?|wh|w|j|tdp)"
_ENERGY_SEP = r"[^a-z0-9]*"
_ENERGY_NUM = r"\d[\d.,]*(?:e[+-]?\d+)?"
_FORBIDDEN_ENERGY_VALUE_RE = re.compile(
    "(?:"
    rf"{_ENERGY_NUM}{_ENERGY_SEP}(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}(?![a-z0-9])(?!/\s)"
    rf"|(?<![a-z0-9])(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}\s*[:=]\s*{_ENERGY_NUM}"
    rf"|(?<![a-z0-9])tdp[^a-z0-9]*{_ENERGY_NUM}"
    rf"|^[^a-z0-9]*(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}[^a-z0-9]*$"
    r"|\b(?:joules?|watts?|mj|uj|kwh|wh)\s*(?:per|/)\s*tok(?:en)?s?\b"
    r"|\b(?:less|lower|reduced|fewer)\s+(?:in\s+)?(?:energy|power)\b"
    r"|\b(?:energy|power)\s+(?:use|usage|reduction|savings?|dropped|consumption)\b"
    ")"
)

_EXPECTED_ARMS: Tuple[str, ...] = (
    "arm1_prefix_fwht",
    "arm2_fixed_diff_fwht",
    "arm2b_fixed_diff_1scalar_fwht",
    "arm3_learned_1kib_fp16_fold_fwht",
    "arm4_dense_256x512",
)
_EXPECTED_HEAD_PARAMS: Dict[str, Tuple[int, int, int]] = {
    # arm -> (head_params, head_fp16_bytes, hbm_vocab_table_bytes)
    "arm1_prefix_fwht": (0, 0, 0),
    "arm2_fixed_diff_fwht": (0, 0, 0),
    "arm2b_fixed_diff_1scalar_fwht": (1, 2, 0),
    "arm3_learned_1kib_fp16_fold_fwht": (512, 1024, 0),
    "arm4_dense_256x512": (131073, 262146, 262146),
}


class H19dVerifyError(ValueError):
    """Fail-closed typed error for H19d verification."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise H19dVerifyError(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def is_hex64(val: Any) -> bool:
    return type(val) is str and bool(_HEX64_RE.match(val))


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    except (TypeError, ValueError) as exc:
        raise H19dVerifyError("BAD_JSON", str(exc)) from exc


def canonical_sha256(obj: Any, *, exclude_key: Optional[str] = None) -> str:
    if exclude_key is None:
        payload = obj
    else:
        payload = {k: v for k, v in obj.items() if k != exclude_key}
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def sha256_file(path: Path) -> str:
    require_ok(path.is_file(), "MISSING_FILE", path.name)
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def format_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def parse_q(raw: Any, *, code: str = "BAD_RATIONAL") -> Fraction:
    require_ok(type(raw) is str and bool(_Q_STR_RE.match(raw)), code, f"invalid rational: {raw!r}")
    num_s, den_s = raw.split("/", 1)
    q = Fraction(int(num_s), int(den_s))
    require_ok(format_q(q) == raw, code, f"non-canonical rational: {raw!r}")
    return q


def q_div_int(q: Fraction, n: int) -> Fraction:
    require_ok(is_strict_int(n) and n > 0, "BAD_DIVISOR", f"n={n!r}")
    return Fraction(q.numerator, q.denominator * n)


def contains_any_float(obj: Any) -> bool:
    if any(base.__name__ == "float" for base in type(obj).__mro__):
        return True
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if contains_any_float(k) or contains_any_float(v):
                return True
        return False
    if isinstance(obj, (AbcSequence, AbcSet)) and not isinstance(obj, (str, bytes, bytearray)):
        for item in obj:
            if contains_any_float(item):
                return True
    return False


def _strip_nfkd_marks(raw: str) -> str:
    nfkd = unicodedata.normalize("NFKD", unicodedata.normalize("NFKC", raw))
    return "".join(ch for ch in nfkd if unicodedata.category(ch) not in ("Cf", "Mn"))


def _has_non_ascii_letter(norm: str) -> bool:
    return any(not ch.isascii() and ch.isalpha() and ch != "\u03bc" for ch in norm)


def is_forbidden_energy_value(raw: str) -> bool:
    norm = _strip_nfkd_marks(raw).casefold()
    return _has_non_ascii_letter(norm) or bool(_FORBIDDEN_ENERGY_VALUE_RE.search(norm))


def is_forbidden_energy_key_name(raw: str) -> bool:
    cleaned = _strip_nfkd_marks(raw)
    spaced = _CAMEL_BOUNDARY_RE.sub(" ", cleaned).replace("_", " ")
    if is_forbidden_energy_value(spaced):
        return True
    tokens = _ALNUM_TOKEN_RE.findall(spaced.casefold())
    for tok in tokens:
        if tok in _FORBIDDEN_ENERGY_KEYS:
            return True
    return bool(_FORBIDDEN_COMPACT_KEY_RE.search("".join(tokens)))


def has_forbidden_energy_claim(obj: Any, *, _path: Tuple[str, ...] = ()) -> bool:
    if isinstance(obj, str):
        return is_forbidden_energy_value(obj)
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if isinstance(k, str):
                child = _path + (k,)
                if child == ("energy_power_status",) and v == ENERGY_POLICY_STATUS:
                    continue
                if len(child) == 2 and child[0] == "kernels" and k in _EXPECTED_KERNEL_SYMBOLS:
                    if has_forbidden_energy_claim(v, _path=child):
                        return True
                    continue
                if is_forbidden_energy_key_name(k):
                    return True
                if has_forbidden_energy_claim(v, _path=child):
                    return True
            else:
                if has_forbidden_energy_claim(v, _path=_path):
                    return True
        return False
    if isinstance(obj, (AbcSequence, AbcSet)) and not isinstance(obj, (bytes, bytearray)):
        for item in obj:
            if has_forbidden_energy_claim(item, _path=_path):
                return True
    return False


# ============================================================================
# Pure-Z Exact Algebraic Oracles ([16,11,4] SECDED, CTA-SMEM Packer, FWHT_256)
# ============================================================================

def a16_encode_u16(data11: int) -> int:
    require_ok(is_strict_int(data11) and 0 <= data11 < 2048, "BAD_DATA11", f"data11={data11!r}")
    dpos = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
    w = 0
    for i, pos in enumerate(dpos):
        if (data11 >> i) & 1:
            w |= 1 << pos
    p1 = (w & 0xAAAA).bit_count() & 1
    p2 = (w & 0xCCCC).bit_count() & 1
    p3 = (w & 0xF0F0).bit_count() & 1
    p4 = (w & 0xFF00).bit_count() & 1
    w |= (p1 << 1) | (p2 << 2) | (p3 << 4) | (p4 << 8)
    p0 = w.bit_count() & 1
    return w | p0


def a16_syndrome_u5(w16: int) -> int:
    require_ok(is_strict_int(w16) and 0 <= w16 <= 0xFFFF, "BAD_W16", f"w16={w16!r}")
    p0 = w16.bit_count() & 1
    p1 = (w16 & 0xAAAA).bit_count() & 1
    p2 = (w16 & 0xCCCC).bit_count() & 1
    p3 = (w16 & 0xF0F0).bit_count() & 1
    p4 = (w16 & 0xFF00).bit_count() & 1
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4)


def pack_sec_ded_fail_closed_int(sec_tot: int, ded_tot: int, diag_in: int) -> Tuple[int, int]:
    require_ok(
        is_strict_int(sec_tot) and is_strict_int(ded_tot) and is_strict_int(diag_in)
        and sec_tot >= 0 and ded_tot >= 0 and 0 <= diag_in <= 0xFFFFFFFF,
        "BAD_PACK_ARGS",
        "pack_sec_ded_fail_closed_int requires non-negative ints",
    )
    ovf = sec_tot > 0xFFFF or ded_tot > 0xFFFF
    sec_sat = 0xFFFF if sec_tot > 0xFFFF else sec_tot
    ded_sat = 0xFFFF if ded_tot > 0xFFFF else ded_tot
    diag_out = diag_in
    if ovf:
        if ded_sat == 0:
            ded_sat = 1
        diag_out |= 0x80000000
    return ((ded_sat << 16) | sec_sat, diag_out)


def verify_secded_and_smem_packer_oracle(
    *,
    encode_fn: Any = a16_encode_u16,
    syndrome_fn: Any = a16_syndrome_u5,
    pack_fn: Any = pack_sec_ded_fail_closed_int,
) -> Dict[str, Any]:
    cw = encode_fn(0x5A3)
    require_ok(syndrome_fn(cw) == 0, "ORACLE_CLEAN_SYND", "clean codeword nonzero syndrome")

    sec_healed = 0
    for bit in range(16):
        corrupted = cw ^ (1 << bit)
        s = syndrome_fn(corrupted)
        require_ok((s & 1) == 1, "ORACLE_SEC_PARITY", f"bit={bit}")
        pos = (s >> 1) & 15
        healed = corrupted ^ (1 << pos)
        require_ok(healed == cw, "ORACLE_SEC_HEAL", f"bit={bit}")
        sec_healed += 1

    ded_caught = 0
    for i in range(16):
        for j in range(i + 1, 16):
            corrupted = cw ^ (1 << i) ^ (1 << j)
            s = syndrome_fn(corrupted)
            require_ok(s != 0 and (s & 1) == 0, "ORACLE_DED_DETECT", f"pair=({i},{j})")
            ded_caught += 1

    pk_clean, dg_clean = pack_fn(0, 0, 0)
    pk_ovf_sec, dg_ovf_sec = pack_fn(70000, 0, 0x15)
    pk_ovf_ded, dg_ovf_ded = pack_fn(12, 70000, 0x22)
    require_ok(pk_clean == 0 and dg_clean == 0, "ORACLE_PACK_CLEAN", "clean mismatch")
    require_ok(
        pk_ovf_sec == ((1 << 16) | 0xFFFF) and dg_ovf_sec == (0x80000000 | 0x15),
        "ORACLE_PACK_OVF_SEC",
        "sec overflow mismatch",
    )
    require_ok(
        pk_ovf_ded == ((0xFFFF << 16) | 12) and dg_ovf_ded == (0x80000000 | 0x22),
        "ORACLE_PACK_OVF_DED",
        "ded overflow mismatch",
    )
    return {
        "sec_healed": sec_healed,
        "ded_caught": ded_caught,
        "overflow_sec70000_packed_u32": pk_ovf_sec,
        "overflow_sec70000_diag_u32": dg_ovf_sec,
        "overflow_ded70000_packed_u32": pk_ovf_ded,
        "overflow_ded70000_diag_u32": dg_ovf_ded,
    }


def fwht256_bent4_int(u256: Sequence[int]) -> List[int]:
    """Exact pure-Z Walsh-Hadamard 256 x bent4 butterfly (matching sm_86 kernel up to 1/sqrt(32))."""
    require_ok(len(u256) == 256, "BAD_FWHT_LEN", f"len={len(u256)}")
    buf: List[int] = [0] * 256
    for idx in range(256):
        w = idx >> 5
        lane = idx & 31
        src_w = w ^ (lane & 7)
        src_idx = (src_w << 5) | lane
        b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
        val = u256[src_idx]
        buf[idx] = -val if b4 else val
    step = 1
    while step < 256:
        stride = step << 1
        for base in range(0, 256, stride):
            for off in range(step):
                a = buf[base + off]
                b = buf[base + off + step]
                buf[base + off] = a + b
                buf[base + off + step] = a - b
        step = stride
    return buf


def verify_fwht256_fold_oracle(*, fwht_fn: Any = fwht256_bent4_int) -> Dict[str, Any]:
    """Verify exact Parseval identity (sum y^2 == 256 * sum u^2) & upper-half gradient routing over Z."""
    h512 = [((i * 17 + 5) % 13) - 6 for i in range(512)]
    alpha = [((i * 3 + 1) % 5) + 1 for i in range(256)]
    beta = [-(((i * 7 + 2) % 5) + 1) for i in range(256)]

    u_fold = [alpha[i] * h512[i] + beta[i] * h512[256 + i] for i in range(256)]
    y_fold = fwht_fn(u_fold)
    energy_u = sum(x * x for x in u_fold)
    energy_y = sum(y * y for y in y_fold)
    require_ok(energy_y == 256 * energy_u, "ORACLE_PARSEVAL_FAIL", "Parseval mismatch")

    # Perturb upper-half h[256..511]: prefix-slice is strictly blind (delta == 0), 1 KiB fold reacts!
    h512_pert = list(h512)
    h512_pert[300] += 3
    y_prefix_a = fwht_fn(h512[:256])
    y_prefix_b = fwht_fn(h512_pert[:256])
    prefix_upper_diff_l1 = sum(abs(a - b) for a, b in zip(y_prefix_a, y_prefix_b))

    u_fold_pert = [alpha[i] * h512_pert[i] + beta[i] * h512_pert[256 + i] for i in range(256)]
    y_fold_pert = fwht_fn(u_fold_pert)
    fold_upper_diff_l1 = sum(abs(a - b) for a, b in zip(y_fold, y_fold_pert))
    require_ok(prefix_upper_diff_l1 == 0 and fold_upper_diff_l1 > 0, "ORACLE_UPPER_ROUTING", "bad routing")
    return {
        "parseval_input_l2_sq": energy_u,
        "parseval_output_l2_sq": energy_y,
        "prefix_upper_half_delta_l1": prefix_upper_diff_l1,
        "fold1k_upper_half_delta_l1": fold_upper_diff_l1,
        "fold1k_param_count": 512,
        "fold1k_fp16_bytes": 1024,
    }


# ============================================================================
# Self-Bound On-Disk Receipt Verifier (PTXAS + Live Results + Law-4 Re-Grading)
# ============================================================================

def verify_ptxas_receipt(ptx: Any, *, expected_cu_sha: Optional[str] = None) -> Dict[str, Any]:
    require_ok(type(ptx) is dict, "PTXAS_TYPE", "ptxas receipt must be dict")
    require_ok(ptx.get("schema") == SCHEMA_PTXAS, "PTXAS_SCHEMA", "bad ptxas schema")
    require_ok(
        ptx.get("energy_power_status") == ENERGY_POLICY_STATUS and not has_forbidden_energy_claim(ptx),
        "PTXAS_ENERGY_POLICY",
        "ptxas receipt violates energy policy",
    )
    require_ok(not contains_any_float(ptx), "PTXAS_FLOAT_FORBIDDEN", "ptxas receipt contains float")
    rsha = ptx.get("receipt_sha256")
    require_ok(is_hex64(rsha), "PTXAS_SHA_FORMAT", "bad receipt_sha256")
    require_ok(canonical_sha256(ptx, exclude_key="receipt_sha256") == rsha, "PTXAS_SHA_MISMATCH", "sha mismatch")
    require_ok(ptx.get("arch") == "sm_86", "PTXAS_ARCH", "arch != sm_86")
    cu_sha = ptx.get("cu_sha256")
    require_ok(is_hex64(cu_sha), "PTXAS_CU_SHA", "bad cu_sha256")
    if expected_cu_sha is not None:
        require_ok(cu_sha == expected_cu_sha, "PTXAS_CU_SHA_DISK", "cu_sha256 mismatch vs disk")

    kernels = ptx.get("kernels")
    require_ok(type(kernels) is dict and len(kernels) == 5, "PTXAS_KERNELS", "expected 5 kernels")
    require_ok(
        FOLDED_CELL_SYMBOL in kernels and FOLDED_HEAD_SYMBOL in kernels and UNFOLDED_HEAD_SYMBOL in kernels,
        "PTXAS_REQUIRED_SYMBOLS",
        "missing required H19d kernel symbols",
    )
    nonzero = 0
    for name, st in kernels.items():
        require_ok(type(st) is dict, "PTXAS_KSTAT", name)
        for field in (
            "stack_bytes", "spill_store_bytes", "spill_load_bytes",
            "registers", "barriers", "smem_bytes",
            "ldl_insns", "stl_insns", "red_sys_insns", "st_sys_insns", "atoms_smem_insns",
        ):
            require_ok(is_strict_int(st.get(field)) and st[field] >= 0, "PTXAS_FIELD_TYPE", f"{name}.{field}")
        if (
            st["stack_bytes"] != 0
            or st["spill_store_bytes"] != 0
            or st["spill_load_bytes"] != 0
            or st["ldl_insns"] != 0
            or st["stl_insns"] != 0
            or st["registers"] <= 0
        ):
            nonzero += 1
    require_ok(
        ptx.get("total_kernels") == 5
        and ptx.get("zero_spill_kernels") == 5
        and ptx.get("nonzero_spill_kernels") == 0
        and nonzero == 0,
        "PTXAS_SPILL_FAIL",
        f"nonzero_spills={nonzero}",
    )
    folded_cell = kernels[FOLDED_CELL_SYMBOL]
    require_ok(
        folded_cell["red_sys_insns"] == 1 and folded_cell["atoms_smem_insns"] >= 2,
        "PTXAS_SMEM_CANARY_SASS",
        "CTA-SMEM canary kernel must emit <=1 RED_SYS and >=2 ATOMS_SMEM",
    )
    return ptx


def verify_results_receipt(
    res: Any,
    ptx: Dict[str, Any],
    *,
    expected_prereg_sha: Optional[str] = None,
    expected_bench_cu_sha: Optional[str] = None,
) -> Dict[str, Any]:
    require_ok(type(res) is dict, "RESULTS_TYPE", "results must be dict")
    require_ok(res.get("schema") == SCHEMA_RESULTS, "RESULTS_SCHEMA", "bad results schema")
    require_ok(
        res.get("energy_power_status") == ENERGY_POLICY_STATUS and not has_forbidden_energy_claim(res),
        "RESULTS_ENERGY_POLICY",
        "results violates uncontrolled-laptop energy policy",
    )
    require_ok(not contains_any_float(res), "RESULTS_FLOAT_FORBIDDEN", "results contains float")

    rsha = res.get("result_sha256")
    require_ok(is_hex64(rsha), "RESULTS_SHA_FORMAT", "bad result_sha256")
    require_ok(canonical_sha256(res, exclude_key="result_sha256") == rsha, "RESULTS_SHA_MISMATCH", "sha mismatch")

    prereg_sha = res.get("prereg_sha256")
    require_ok(prereg_sha == EXPECTED_PREREG_SHA256, "RESULTS_PREREG_SHA", "prereg sha mismatch")
    if expected_prereg_sha is not None:
        require_ok(prereg_sha == expected_prereg_sha, "RESULTS_PREREG_DISK", "prereg disk mismatch")

    sb = res.get("source_bindings")
    require_ok(type(sb) is dict, "RESULTS_BINDINGS", "missing source_bindings")
    require_ok(sb.get("kernel_cu_sha256") == ptx["cu_sha256"], "RESULTS_CU_BIND", "kernel cu sha mismatch")
    require_ok(sb.get("ptxas_receipt_sha256") == ptx["receipt_sha256"], "RESULTS_PTX_BIND", "ptxas sha mismatch")
    require_ok(is_hex64(sb.get("bench_cu_sha256")), "RESULTS_BENCH_SHA", "bad bench_cu_sha256")
    if expected_bench_cu_sha is not None:
        require_ok(sb["bench_cu_sha256"] == expected_bench_cu_sha, "RESULTS_BENCH_DISK", "bench cu disk mismatch")

    # Verify silicon parity, SEC/DED, overflow, head overhead, and storm table
    sil = res.get("silicon_parity_and_canary")
    require_ok(type(sil) is dict, "RESULTS_SILICON", "missing silicon section")
    cell_err = parse_q(sil.get("folded1k_cell_fp64_max_err_q"), code="RESULTS_PARITY_Q")
    head_err = parse_q(sil.get("folded1k_head_fp64_max_err_q"), code="RESULTS_PARITY_Q")
    require_ok(Fraction(0, 1) <= cell_err <= Fraction(1, 100000), "RESULTS_CELL_PARITY", f"cell_err={cell_err}")
    require_ok(Fraction(0, 1) <= head_err <= Fraction(1, 100000), "RESULTS_HEAD_PARITY", f"head_err={head_err}")

    sec16_hid_err = parse_q(sil.get("sec16_hidden_max_abs_err_q"), code="RESULTS_SEC_ERR")
    sec16_log_err = parse_q(sil.get("sec16_logits_max_abs_err_q"), code="RESULTS_SEC_ERR")
    head_unf_q = parse_q(sil.get("standalone_head_unfolded_us_q"), code="RESULTS_HEAD_US")
    head_fld_q = parse_q(sil.get("standalone_head_folded1k_us_q"), code="RESULTS_HEAD_US")
    head_ovh_q = parse_q(sil.get("standalone_head_overhead_us_q"), code="RESULTS_HEAD_US")
    require_ok(head_unf_q > 0 and head_fld_q > 0, "RESULTS_HEAD_POS", "head latency must be > 0")
    require_ok(head_fld_q - head_unf_q == head_ovh_q, "RESULTS_HEAD_DELTA", "head overhead delta mismatch")

    storms = sil.get("storms")
    require_ok(type(storms) is list and len(storms) == 4, "RESULTS_STORMS_LEN", "expected 4 storm rates")
    seen_rates: List[int] = []
    for st in storms:
        require_ok(type(st) is dict, "RESULTS_STORM_TYPE", "storm entry must be dict")
        rate = st.get("rate_pct")
        require_ok(is_strict_int(rate), "RESULTS_STORM_RATE", "bad rate_pct")
        seen_rates.append(rate)
        for k in ("expected_sec", "expected_ded", "warp_sec", "warp_ded", "warp_sys_atomics", "smem_sec", "smem_ded", "smem_sys_atomics"):
            require_ok(is_strict_int(st.get(k)) and st[k] >= 0, "RESULTS_STORM_INT", k)
        red_q = parse_q(st.get("atomic_reduction_ratio_q"), code="RESULTS_STORM_RED")
        expected_red = Fraction(st["warp_sys_atomics"], st["smem_sys_atomics"]) if st["smem_sys_atomics"] > 0 else Fraction(0, 1)
        require_ok(red_q == expected_red, "RESULTS_STORM_RED_MISMATCH", f"rate={rate}")
        w_us = parse_q(st.get("warp_us_per_tok_q"), code="RESULTS_STORM_US")
        s_us = parse_q(st.get("smem_us_per_tok_q"), code="RESULTS_STORM_US")
        sp_q = parse_q(st.get("latency_speedup_q"), code="RESULTS_STORM_US")
        require_ok(w_us > 0 and s_us > 0 and sp_q > 0, "RESULTS_STORM_POS", f"rate={rate}")
    require_ok(seen_rates == [0, 1, 10, 100], "RESULTS_STORM_RATES", f"rates={seen_rates}")

    # Verify CS-08 5-arm x 3-seed UTF-8 BPB study
    bpb = res.get("cs08_utf8_bpb_study")
    require_ok(type(bpb) is dict, "RESULTS_BPB", "missing cs08_utf8_bpb_study")
    arms = bpb.get("arms")
    require_ok(type(arms) is dict and tuple(sorted(arms.keys())) == tuple(sorted(_EXPECTED_ARMS)), "RESULTS_ARMS", "bad arms")
    but_err = parse_q(bpb.get("butterfly_vs_matrix_fp64_max_err_q"), code="RESULTS_BUT_ERR")
    g1_norm = parse_q(bpb.get("arm1_upper_half_grad_norm_q"), code="RESULTS_GRAD_Q")
    g3_norm = parse_q(bpb.get("arm3_upper_half_grad_norm_q"), code="RESULTS_GRAD_Q")
    require_ok(Fraction(0, 1) <= but_err <= Fraction(1, 10**11), "RESULTS_BUT_BOUND", f"err={but_err}")
    require_ok(g1_norm == Fraction(0, 1) and g3_norm > Fraction(0, 1), "RESULTS_GRAD_ROUTING", "bad grad routing")

    arm_means: Dict[str, Fraction] = {}
    arm_seed_bpbs: Dict[str, List[Fraction]] = {}
    for arm_name in _EXPECTED_ARMS:
        entry = arms[arm_name]
        require_ok(type(entry) is dict, "RESULTS_ARM_TYPE", arm_name)
        exp_p, exp_b, exp_hbm = _EXPECTED_HEAD_PARAMS[arm_name]
        require_ok(
            entry.get("head_params") == exp_p
            and entry.get("head_fp16_bytes") == exp_b
            and entry.get("hbm_vocab_table_bytes") == exp_hbm,
            "RESULTS_ARM_BYTES",
            arm_name,
        )
        seeds_list = entry.get("seeds")
        require_ok(type(seeds_list) is list and len(seeds_list) == 3, "RESULTS_ARM_SEEDS", arm_name)
        vals: List[Fraction] = []
        for row in seeds_list:
            require_ok(type(row) is dict and is_strict_int(row.get("seed")), "RESULTS_SEED_ROW", arm_name)
            v = parse_q(row.get("eval_bpb_q"), code="RESULTS_SEED_BPB")
            require_ok(v > 0, "RESULTS_SEED_BPB_POS", arm_name)
            vals.append(v)
        calc_mean = q_div_int(sum(vals, Fraction(0, 1)), len(vals))
        stored_mean = parse_q(entry.get("mean_eval_bpb_q"), code="RESULTS_MEAN_BPB")
        require_ok(stored_mean == calc_mean, "RESULTS_MEAN_MISMATCH", arm_name)
        arm_means[arm_name] = calc_mean
        arm_seed_bpbs[arm_name] = vals

    # Verify stored deltas match exact Fraction recomputation
    deltas = res.get("bpb_deltas")
    require_ok(type(deltas) is dict, "RESULTS_DELTAS", "missing bpb_deltas")
    a1 = arm_means["arm1_prefix_fwht"]
    a2 = arm_means["arm2_fixed_diff_fwht"]
    a2b = arm_means["arm2b_fixed_diff_1scalar_fwht"]
    a3 = arm_means["arm3_learned_1kib_fp16_fold_fwht"]
    a4 = arm_means["arm4_dense_256x512"]
    require_ok(parse_q(deltas.get("arm3_minus_arm1_prefix_q")) == a3 - a1, "RESULTS_DELTA_A1", "a3-a1 mismatch")
    require_ok(parse_q(deltas.get("arm3_minus_arm2_fixed_diff_q")) == a3 - a2, "RESULTS_DELTA_A2", "a3-a2 mismatch")
    require_ok(parse_q(deltas.get("arm3_minus_arm2b_1scalar_q")) == a3 - a2b, "RESULTS_DELTA_A2B", "a3-a2b mismatch")
    require_ok(parse_q(deltas.get("arm3_minus_arm4_dense_q")) == a3 - a4, "RESULTS_DELTA_A4", "a3-a4 mismatch")

    beats_a1 = all(x < y for x, y in zip(arm_seed_bpbs["arm3_learned_1kib_fp16_fold_fwht"], arm_seed_bpbs["arm1_prefix_fwht"]))
    beats_a2 = all(x < y for x, y in zip(arm_seed_bpbs["arm3_learned_1kib_fp16_fold_fwht"], arm_seed_bpbs["arm2_fixed_diff_fwht"]))
    beats_a2b = all(x < y for x, y in zip(arm_seed_bpbs["arm3_learned_1kib_fp16_fold_fwht"], arm_seed_bpbs["arm2b_fixed_diff_1scalar_fwht"]))
    require_ok(
        deltas.get("arm3_beats_arm1_all_seeds") is beats_a1
        and deltas.get("arm3_beats_arm2_all_seeds") is beats_a2
        and deltas.get("arm3_beats_arm2b_all_seeds") is beats_a2b,
        "RESULTS_BEATS_FLAGS",
        "per-seed win flags mismatch",
    )

    # Recompute Law-4 kill gates & verdict fail-closed
    g1_calc = ptx["nonzero_spill_kernels"] == 0 and ptx["total_kernels"] == 5
    g2_calc = a3 < a1 and a3 < a2 and beats_a1 and beats_a2 and head_ovh_q <= Fraction(1, 2)
    g3_calc = (
        sil.get("clean_packed_u32") == 0
        and sil.get("clean_sys_atomics") == 0
        and sil.get("sec16_sec_count") == 16
        and sil.get("sec16_ded_count") == 0
        and sil.get("sec16_sys_atomics") == 1
        and sec16_hid_err == Fraction(0, 1)
        and sec16_log_err == Fraction(0, 1)
        and sil.get("ded120_sec_count") == 0
        and sil.get("ded120_ded_count") == 120
        and sil.get("ded120_sys_atomics") == 1
        and sil.get("overflow_sec70000_packed_u32") == ((1 << 16) | 0xFFFF)
        and is_strict_int(sil.get("overflow_sec70000_diag_u32"))
        and (sil["overflow_sec70000_diag_u32"] & 0x80000000) != 0
        and sil.get("overflow_ded70000_packed_u32") == ((0xFFFF << 16) | 12)
        and is_strict_int(sil.get("overflow_ded70000_diag_u32"))
        and (sil["overflow_ded70000_diag_u32"] & 0x80000000) != 0
        and all(
            st["smem_sec"] == st["expected_sec"]
            and st["smem_ded"] == st["expected_ded"]
            and st["smem_sys_atomics"] <= 1
            and (st["rate_pct"] != 0 or st["smem_sys_atomics"] == 0)
            for st in storms
        )
    )
    gates = res.get("gates")
    require_ok(
        type(gates) is dict
        and gates.get("G1_zero_spill_sm86") is g1_calc
        and gates.get("G2_fold1k_bpb_and_latency") is g2_calc
        and gates.get("G3_smem_canary_atomic_and_recovery") is g3_calc,
        "RESULTS_GATES_MISMATCH",
        "recomputed gates mismatch",
    )
    if g1_calc and g2_calc and g3_calc:
        expected_verdict = "CONFIRMED"
    elif g1_calc and (g2_calc or g3_calc):
        expected_verdict = "PARTIAL"
    else:
        expected_verdict = "FALSIFIED"
    require_ok(res.get("verdict") == expected_verdict, "RESULTS_VERDICT_MISMATCH", f"expected={expected_verdict}")
    return res


def verify_on_disk(track_dir: Path, *, prereg_path: Optional[Path] = None) -> Dict[str, Any]:
    if prereg_path is not None:
        prereg_sha: Optional[str] = sha256_file(prereg_path)
    else:
        sibling_prereg = track_dir.parent.joinpath(
            "notes", "holosphere_kernel_transformer_2026_11_25", "PREREG_ORDA_V3_UPGRADES.md"
        )
        prereg_sha = sha256_file(sibling_prereg) if sibling_prereg.is_file() else None
    kernel_cu = track_dir.joinpath("s117_h19d_fold_and_smem_canary_sm86.cu")
    bench_cu = track_dir.joinpath("s117_h19d_live_gpu_bench.cu")
    ptx_path = track_dir.joinpath("ptxas_s117_h19d_zero_spill_receipt.json")
    res_path = track_dir.joinpath("s117_h19d_fold_and_smem_canary_results.json")

    kernel_sha = sha256_file(kernel_cu)
    bench_sha = sha256_file(bench_cu)
    require_ok(ptx_path.is_file() and res_path.is_file(), "MISSING_RECEIPTS", "missing json receipts")

    try:
        ptx = json.loads(ptx_path.read_text(encoding="utf-8"))
        res = json.loads(res_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise H19dVerifyError("READ_OR_PARSE_ERROR", str(exc)) from exc

    verify_ptxas_receipt(ptx, expected_cu_sha=kernel_sha)
    verify_results_receipt(res, ptx, expected_prereg_sha=prereg_sha, expected_bench_cu_sha=bench_sha)
    secded_oracle = verify_secded_and_smem_packer_oracle()
    fwht_oracle = verify_fwht256_fold_oracle()

    summary: Dict[str, Any] = {
        "schema": SCHEMA_VERIFY,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "status": "PASS",
        "verdict": res["verdict"],
        "gates": res["gates"],
        "ptxas_receipt_sha256": ptx["receipt_sha256"],
        "result_sha256": res["result_sha256"],
        "secded_oracle": secded_oracle,
        "fwht_oracle": fwht_oracle,
    }
    summary["summary_sha256"] = canonical_sha256(summary)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Q / Pure-Z Verifier for Track S117 EXP-Q27d (H19d)")
    parser.add_argument("--check", action="store_true", help="Verify on-disk receipts and oracles")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    parser.add_argument("--track-dir", type=str, default=None, help="Override track directory")
    parser.add_argument("--prereg-path", type=str, default=None, help="Optional explicit preregistration markdown path")
    args = parser.parse_args(argv)

    tdir = Path(args.track_dir) if args.track_dir is not None else Path(__file__).resolve().parent
    ppath = Path(args.prereg_path) if args.prereg_path is not None else None
    try:
        summary = verify_on_disk(tdir, prereg_path=ppath)
    except H19dVerifyError as exc:
        sys.stderr.write(json.dumps({"status": "ERROR", "code": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        return 2

    if args.json:
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(f"PASS {summary['verdict']} result_sha256={summary['result_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
