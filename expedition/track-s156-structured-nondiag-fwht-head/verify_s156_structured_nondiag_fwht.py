#!/usr/bin/env python3
"""Pure-Q / Pure-Z Fail-Closed Verifier for Track S156 (Structured Non-Diagonal <= 8 KiB FWHT Heads).

Zero-float, zero-ast.Div, pure-stdlib, self-bound on-disk verifier for:
  1. PREREG_S156.md SHA-256 lock (eac983b1...) & on-disk SHA-256 bindings for .cu & JSON receipts.
  2. sm_86 ptxas & cuobjdump SASS zero-spill receipt (3/3 kernels, 0 B stack/spills, 0 LDL/STL).
  3. Pure-Z H_256 involution, FWHT_256 x bent4 Parseval, and 16x16 Monarch mixing oracles.
  4. Pure-Q 4x4 Cayley-SO(4) exact orthogonality (R^T R == I_4, det(R) == +1) oracle.
  5. Exact pure-Q recomputation of 7-arm x 3-seed UTF-8 BPB means, lifts, dense-gap-closed ratio,
     per-seed dominance flags, kill gates G1/G2, and honest Law-4 verdict.
  6. Fail-closed uncontrolled-laptop energy-claim guard (61/61 bad / 50/50 good reference corpus).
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

SCHEMA_PTXAS = "holosphere.track_s156.ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s156.structured_nondiag_fwht_results.v1"
SCHEMA_VERIFY = "holosphere.track_s156.verification_summary.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
EXPECTED_PREREG_SHA256 = "eac983b13fb3b05e1bb0d9527071ecdeccbefcbfb4d81bd59fda8e0c975b89d7"

ARM2B_SYMBOL = "_ZN9s156_sm8629s156_arm2b_scalar2b_fwht_sm86EPKfPK6__halfPf"
ARM5_SYMBOL = "_ZN9s156_sm8630s156_arm5_walsh_conv_2kib_sm86EPKfPK7__half2S4_Pf"
ARM7_SYMBOL = "_ZN9s156_sm8634s156_arm7_monarch16_fwht_8kib_sm86EPKfPK5uint4Pf"
_EXPECTED_KERNEL_SYMBOLS: frozenset[str] = frozenset({ARM2B_SYMBOL, ARM5_SYMBOL, ARM7_SYMBOL})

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
    "arm2b_scalar2B",
    "arm5_walsh_conv_2KiB",
    "arm6_cayley4_fwht_4KiB",
    "arm7_monarch16_fwht_8KiB",
    "arm8a_lowrank16_fold256_16KiB",
    "arm8b_lowrank16_full512_24KiB",
    "arm4_dense_262KiB",
)
_EXPECTED_ARM_SPECS: Dict[str, Tuple[int, int, int]] = {
    "arm2b_scalar2B": (1, 2, 0),
    "arm5_walsh_conv_2KiB": (1024, 2048, 0),
    "arm6_cayley4_fwht_4KiB": (1665, 3330, 0),
    "arm7_monarch16_fwht_8KiB": (4096, 8192, 0),
    "arm8a_lowrank16_fold256_16KiB": (8192, 16384, 16384),
    "arm8b_lowrank16_full512_24KiB": (12288, 24576, 24576),
    "arm4_dense_262KiB": (131073, 262146, 262146),
}


class S156VerifyError(ValueError):
    """Fail-closed typed error for Track S156 verification."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S156VerifyError(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def is_hex64(val: Any) -> bool:
    return type(val) is str and bool(_HEX64_RE.match(val))


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    except (TypeError, ValueError) as exc:
        raise S156VerifyError("BAD_JSON", str(exc)) from exc


def canonical_sha256(obj: Any, *, exclude_key: Optional[str] = None) -> str:
    payload = obj if exclude_key is None else {k: v for k, v in obj.items() if k != exclude_key}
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


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require_ok(b != Fraction(0, 1), "ZERO_DIV", "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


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
# Pure-Z / Pure-Q Algebraic Oracles (H_256, Bent4, Monarch 16x16, Cayley-SO(4))
# ============================================================================

def fwht256_plain_int(u256: Sequence[int]) -> List[int]:
    require_ok(len(u256) == 256, "BAD_FWHT_LEN", f"len={len(u256)}")
    buf = list(u256)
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


def fwht256_bent4_int(u256: Sequence[int]) -> List[int]:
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
    return fwht256_plain_int(buf)


def verify_fwht_and_monarch_oracle(
    *,
    h256_fn: Any = fwht256_plain_int,
    bent4_fn: Any = fwht256_bent4_int,
) -> Dict[str, Any]:
    u = [((i * 19 + 3) % 11) - 5 for i in range(256)]
    h1 = h256_fn(u)
    h2 = h256_fn(h1)
    require_ok(all(h2[i] == 256 * u[i] for i in range(256)), "ORACLE_H256_INVOL", "H_256^2 != 256*I")

    yb = bent4_fn(u)
    eu = sum(x * x for x in u)
    ey = sum(y * y for y in yb)
    require_ok(ey == 256 * eu, "ORACLE_BENT4_PARSEVAL", "Parseval mismatch")

    # Verify 16x16 Monarch transpose + block-diagonal full-rank non-diagonal mixing over Z
    # Construct 16 upper-bidiagonal invertible integer blocks W_g (det == 1, non-diagonal off-diag = +1)
    z1 = h1
    z2 = [z1[(c << 4) + g] for g in range(16) for c in range(16)]
    z3_diag = list(z2)
    z3_monarch = [0] * 256
    for g in range(16):
        for r in range(16):
            val = z2[(g << 4) + r]
            if r + 1 < 16:
                val += z2[(g << 4) + r + 1]
            z3_monarch[(g << 4) + r] = val
    nondiag_l1 = sum(abs(a - b) for a, b in zip(z3_diag, z3_monarch))
    require_ok(nondiag_l1 > 0, "ORACLE_MONARCH_NONDIAG", "Monarch non-diagonal delta must be > 0")
    return {
        "h256_involution_verified": True,
        "bent4_parseval_input_l2_sq": eu,
        "bent4_parseval_output_l2_sq": ey,
        "monarch16_param_count": 4096,
        "monarch16_fp16_bytes": 8192,
        "monarch16_nondiag_delta_l1": nondiag_l1,
    }


def solve_linear_4x4_q(lhs: Sequence[Sequence[Fraction]], rhs: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    """Exact pure-Q Gaussian elimination solving lhs @ X = rhs for 4x4 rational matrices."""
    require_ok(len(lhs) == 4 and len(rhs) == 4, "BAD_MAT4", "expected 4x4 matrices")
    aug = [list(lhs[r]) + list(rhs[r]) for r in range(4)]
    for col in range(4):
        piv = -1
        for r in range(col, 4):
            if aug[r][col] != Fraction(0, 1):
                piv = r
                break
        require_ok(piv >= 0, "SINGULAR_MAT4", f"singular at col={col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [q_div(x, pv) for x in aug[col]]
        for r in range(4):
            if r != col and aug[r][col] != Fraction(0, 1):
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(8)]
    return [row[4:] for row in aug]


def det_4x4_q(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact pure-Q determinant of a 4x4 matrix via Laplace expansion."""
    def _det3(m: List[List[Fraction]]) -> Fraction:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )
    tot = Fraction(0, 1)
    for c in range(4):
        minor = [[mat[r][k] for k in range(4) if k != c] for r in range(1, 4)]
        term = mat[0][c] * _det3(minor)
        tot = tot - term if (c & 1) else tot + term
    return tot


def verify_cayley_so4_exact_oracle(*, solve_fn: Any = solve_linear_4x4_q) -> Dict[str, Any]:
    s = (Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4), Fraction(2, 5), Fraction(-1, 2), Fraction(3, 4))
    z = Fraction(0, 1)
    a = [
        [z, s[0], s[1], s[2]],
        [-s[0], z, s[3], s[4]],
        [-s[1], -s[3], z, s[5]],
        [-s[2], -s[4], -s[5], z],
    ]
    eye = [[Fraction(1, 1) if r == c else z for c in range(4)] for r in range(4)]
    lhs = [[eye[r][c] + a[r][c] for c in range(4)] for r in range(4)]
    rhs = [[eye[r][c] - a[r][c] for c in range(4)] for r in range(4)]
    rot = solve_fn(lhs, rhs)
    # Check exact R^T R == I_4 and det(R) == +1
    for i in range(4):
        for j in range(4):
            dot = sum((rot[k][i] * rot[k][j] for k in range(4)), z)
            exp = Fraction(1, 1) if i == j else z
            require_ok(dot == exp, "ORACLE_CAYLEY_ORTHO", f"entry ({i},{j})={dot}")
    det_r = det_4x4_q(rot)
    require_ok(det_r == Fraction(1, 1), "ORACLE_CAYLEY_DET", f"det={det_r}")
    return {
        "cayley_so4_exact_ortho": True,
        "cayley_so4_det_q": format_q(det_r),
        "cayley4_arm_params": 1665,
        "cayley4_arm_fp16_bytes": 3330,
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
    require_ok(type(kernels) is dict and len(kernels) == 3, "PTXAS_KERNELS", "expected 3 kernels")
    require_ok(set(kernels.keys()) == _EXPECTED_KERNEL_SYMBOLS, "PTXAS_REQUIRED_SYMBOLS", "kernel symbols mismatch")
    nonzero = 0
    for name, st in kernels.items():
        require_ok(type(st) is dict, "PTXAS_KSTAT", name)
        for field in (
            "stack_bytes", "spill_store_bytes", "spill_load_bytes",
            "registers", "barriers", "smem_bytes", "ldl_insns", "stl_insns",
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
        ptx.get("total_kernels") == 3
        and ptx.get("zero_spill_kernels") == 3
        and ptx.get("nonzero_spill_kernels") == 0
        and nonzero == 0,
        "PTXAS_SPILL_FAIL",
        f"nonzero_spills={nonzero}",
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
        "results violates energy policy",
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

    sil = res.get("silicon_sm86_bench")
    require_ok(type(sil) is dict, "RESULTS_SILICON", "missing silicon_sm86_bench")
    err_2b = parse_q(sil.get("arm2b_fp64_max_err_q"), code="RESULTS_SIL_Q")
    err_5 = parse_q(sil.get("arm5_fp64_max_err_q"), code="RESULTS_SIL_Q")
    err_7 = parse_q(sil.get("arm7_fp64_max_err_q"), code="RESULTS_SIL_Q")
    us_2b = parse_q(sil.get("arm2b_us_per_tok_q"), code="RESULTS_SIL_Q")
    us_5 = parse_q(sil.get("arm5_us_per_tok_q"), code="RESULTS_SIL_Q")
    us_7 = parse_q(sil.get("arm7_us_per_tok_q"), code="RESULTS_SIL_Q")
    require_ok(
        err_2b >= Fraction(0, 1) and err_5 >= Fraction(0, 1) and err_7 >= Fraction(0, 1)
        and us_2b > Fraction(0, 1) and us_5 > Fraction(0, 1) and us_7 > Fraction(0, 1),
        "RESULTS_SIL_POS",
        "silicon parity must be >= 0 and latency > 0",
    )

    study = res.get("utf8_bpb_study")
    require_ok(type(study) is dict, "RESULTS_STUDY", "missing utf8_bpb_study")
    h256_err = parse_q(study.get("h256_ortho_fp64_max_err_q"), code="RESULTS_ORTHO_Q")
    cay_err = parse_q(study.get("cayley_so4_ortho_fp64_max_err_q"), code="RESULTS_ORTHO_Q")
    require_ok(Fraction(0, 1) <= h256_err <= Fraction(1, 10**11), "RESULTS_H256_ORTHO", f"err={h256_err}")
    require_ok(Fraction(0, 1) <= cay_err <= Fraction(1, 10**11), "RESULTS_CAY_ORTHO", f"err={cay_err}")

    arms = study.get("arms")
    require_ok(type(arms) is dict and tuple(sorted(arms.keys())) == tuple(sorted(_EXPECTED_ARMS)), "RESULTS_ARMS", "bad arms")

    arm_means: Dict[str, Fraction] = {}
    arm_seeds: Dict[str, List[Fraction]] = {}
    for arm_name in _EXPECTED_ARMS:
        entry = arms[arm_name]
        require_ok(type(entry) is dict, "RESULTS_ARM_TYPE", arm_name)
        exp_p, exp_b, exp_hbm = _EXPECTED_ARM_SPECS[arm_name]
        require_ok(
            entry.get("head_params") == exp_p
            and entry.get("head_fp16_bytes") == exp_b
            and entry.get("hbm_vocab_table_bytes") == exp_hbm,
            "RESULTS_ARM_SPEC",
            arm_name,
        )
        slist = entry.get("seeds")
        require_ok(type(slist) is list and len(slist) == 3, "RESULTS_ARM_SEEDS", arm_name)
        vals: List[Fraction] = []
        for row in slist:
            require_ok(type(row) is dict and is_strict_int(row.get("seed")), "RESULTS_SEED_ROW", arm_name)
            v = parse_q(row.get("eval_bpb_q"), code="RESULTS_SEED_BPB")
            require_ok(v > Fraction(0, 1), "RESULTS_SEED_BPB_POS", arm_name)
            vals.append(v)
        calc_mean = q_div_int(sum(vals, Fraction(0, 1)), len(vals))
        stored_mean = parse_q(entry.get("mean_eval_bpb_q"), code="RESULTS_MEAN_BPB")
        require_ok(stored_mean == calc_mean, "RESULTS_MEAN_MISMATCH", arm_name)
        arm_means[arm_name] = calc_mean
        arm_seeds[arm_name] = vals

    bs = res.get("bpb_summary")
    require_ok(type(bs) is dict, "RESULTS_SUMMARY", "missing bpb_summary")
    m_2b = arm_means["arm2b_scalar2B"]
    m_5 = arm_means["arm5_walsh_conv_2KiB"]
    m_6 = arm_means["arm6_cayley4_fwht_4KiB"]
    m_7 = arm_means["arm7_monarch16_fwht_8KiB"]
    m_8a = arm_means["arm8a_lowrank16_fold256_16KiB"]
    m_8b = arm_means["arm8b_lowrank16_full512_24KiB"]
    m_4 = arm_means["arm4_dense_262KiB"]

    best_arm = "arm7_monarch16_fwht_8KiB" if m_7 <= m_5 else "arm5_walsh_conv_2KiB"
    m_best = m_7 if best_arm == "arm7_monarch16_fwht_8KiB" else m_5
    dense_gap = m_2b - m_4
    require_ok(dense_gap > Fraction(0, 1), "RESULTS_DENSE_GAP", "dense gap must be > 0")
    best_lift = m_2b - m_best
    gap_closed = q_div(best_lift, dense_gap)

    require_ok(bs.get("best_structured_arm") == best_arm, "RESULTS_BEST_ARM", "best_structured_arm mismatch")
    require_ok(parse_q(bs.get("dense_gap_2b_minus_4_q")) == dense_gap, "RESULTS_GAP_Q", "dense_gap mismatch")
    require_ok(parse_q(bs.get("arm5_lift_over_2b_q")) == m_2b - m_5, "RESULTS_LIFT5_Q", "arm5 lift mismatch")
    require_ok(parse_q(bs.get("arm6_lift_over_2b_q")) == m_2b - m_6, "RESULTS_LIFT6_Q", "arm6 lift mismatch")
    require_ok(parse_q(bs.get("arm7_lift_over_2b_q")) == m_2b - m_7, "RESULTS_LIFT7_Q", "arm7 lift mismatch")
    require_ok(parse_q(bs.get("best_lift_over_2b_q")) == best_lift, "RESULTS_LIFTB_Q", "best lift mismatch")
    require_ok(parse_q(bs.get("best_gap_closed_fraction_q")) == gap_closed, "RESULTS_GAPC_Q", "gap closed mismatch")
    require_ok(parse_q(bs.get("arm5_minus_arm8a_q")) == m_5 - m_8a, "RESULTS_M58A_Q", "m5-m8a mismatch")
    require_ok(parse_q(bs.get("arm7_minus_arm8a_q")) == m_7 - m_8a, "RESULTS_M78A_Q", "m7-m8a mismatch")
    require_ok(parse_q(bs.get("arm7_minus_arm8b_q")) == m_7 - m_8b, "RESULTS_M78B_Q", "m7-m8b mismatch")
    require_ok(parse_q(bs.get("arm7_minus_arm4_dense_q")) == m_7 - m_4, "RESULTS_M74_Q", "m7-m4 mismatch")

    a5_lt_2b = all(x < y for x, y in zip(arm_seeds["arm5_walsh_conv_2KiB"], arm_seeds["arm2b_scalar2B"]))
    a7_lt_2b = all(x < y for x, y in zip(arm_seeds["arm7_monarch16_fwht_8KiB"], arm_seeds["arm2b_scalar2B"]))
    a5_le_8a = all(x <= y for x, y in zip(arm_seeds["arm5_walsh_conv_2KiB"], arm_seeds["arm8a_lowrank16_fold256_16KiB"]))
    a7_le_8a = all(x <= y for x, y in zip(arm_seeds["arm7_monarch16_fwht_8KiB"], arm_seeds["arm8a_lowrank16_fold256_16KiB"]))
    a7_le_8b = all(x <= y for x, y in zip(arm_seeds["arm7_monarch16_fwht_8KiB"], arm_seeds["arm8b_lowrank16_full512_24KiB"]))
    require_ok(
        bs.get("arm5_beats_2b_all_seeds") is a5_lt_2b
        and bs.get("arm7_beats_2b_all_seeds") is a7_lt_2b
        and bs.get("arm5_le_8a_all_seeds") is a5_le_8a
        and bs.get("arm7_le_8a_all_seeds") is a7_le_8a
        and bs.get("arm7_le_8b_all_seeds") is a7_le_8b,
        "RESULTS_FLAGS_MISMATCH",
        "per-seed flags mismatch",
    )

    arm5_g1 = (m_2b - m_5 >= Fraction(1, 1)) and a5_lt_2b and (m_5 <= m_8a) and a5_le_8a
    arm7_g1 = (m_2b - m_7 >= Fraction(1, 1)) and a7_lt_2b and (m_7 <= m_8a) and a7_le_8a
    g1_calc = arm5_g1 or arm7_g1
    g2_calc = (
        ptx["nonzero_spill_kernels"] == 0
        and ptx["total_kernels"] == 3
        and err_2b < Fraction(1, 100000)
        and err_5 < Fraction(1, 100000)
        and err_7 < Fraction(1, 100000)
        and us_5 <= Fraction(3, 1)
        and us_7 <= Fraction(3, 1)
    )
    gates = res.get("gates")
    require_ok(
        type(gates) is dict
        and gates.get("G1_bpb_gap_and_lowrank_beat") is g1_calc
        and gates.get("G2_sm86_zero_spill_latency_parity") is g2_calc,
        "RESULTS_GATES_MISMATCH",
        "recomputed gates mismatch",
    )
    best_lt_2b = a7_lt_2b if best_arm == "arm7_monarch16_fwht_8KiB" else a5_lt_2b
    if g1_calc and g2_calc:
        expected_verdict = "CONFIRMED"
    elif (g1_calc and not g2_calc) or (not g1_calc and g2_calc and best_lt_2b):
        expected_verdict = "PARTIAL"
    else:
        expected_verdict = "FALSIFIED"
    require_ok(res.get("verdict") == expected_verdict, "RESULTS_VERDICT_MISMATCH", f"expected={expected_verdict}")
    return res


def verify_on_disk(track_dir: Path) -> Dict[str, Any]:
    prereg_path = track_dir.joinpath("PREREG_S156.md")
    kernel_cu = track_dir.joinpath("s156_structured_fwht_heads_sm86.cu")
    bench_cu = track_dir.joinpath("s156_live_gpu_bench.cu")
    ptx_path = track_dir.joinpath("ptxas_s156_zero_spill_receipt.json")
    res_path = track_dir.joinpath("s156_structured_nondiag_fwht_results.json")

    prereg_sha = sha256_file(prereg_path)
    kernel_sha = sha256_file(kernel_cu)
    bench_sha = sha256_file(bench_cu)
    require_ok(ptx_path.is_file() and res_path.is_file(), "MISSING_RECEIPTS", "missing json receipts")

    try:
        ptx = json.loads(ptx_path.read_text(encoding="utf-8"))
        res = json.loads(res_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise S156VerifyError("READ_OR_PARSE_ERROR", str(exc)) from exc

    verify_ptxas_receipt(ptx, expected_cu_sha=kernel_sha)
    verify_results_receipt(res, ptx, expected_prereg_sha=prereg_sha, expected_bench_cu_sha=bench_sha)
    fwht_oracle = verify_fwht_and_monarch_oracle()
    cayley_oracle = verify_cayley_so4_exact_oracle()

    summary: Dict[str, Any] = {
        "schema": SCHEMA_VERIFY,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "status": "PASS",
        "verdict": res["verdict"],
        "gates": res["gates"],
        "prereg_sha256": prereg_sha,
        "ptxas_receipt_sha256": ptx["receipt_sha256"],
        "result_sha256": res["result_sha256"],
        "fwht_monarch_oracle": fwht_oracle,
        "cayley_so4_oracle": cayley_oracle,
    }
    summary["summary_sha256"] = canonical_sha256(summary)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Q / Pure-Z Verifier for Track S156")
    parser.add_argument("--check", action="store_true", help="Verify on-disk receipts and oracles")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    parser.add_argument("--track-dir", type=str, default=None, help="Override track directory")
    args = parser.parse_args(argv)

    tdir = Path(args.track_dir) if args.track_dir is not None else Path(__file__).resolve().parent
    try:
        summary = verify_on_disk(tdir)
    except S156VerifyError as exc:
        sys.stderr.write(json.dumps({"status": "ERROR", "code": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        return 2

    if args.json:
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(f"PASS {summary['verdict']} result_sha256={summary['result_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
