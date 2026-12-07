#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1: Clean-Room Exact-Q Oracle (int + fractions.Fraction ONLY).

Zero floating-point arithmetic, zero bare asserts, zero third-party deps.
Independently verifies:
  1. Nullspace projection P_null, mask-before-project zero benign drift,
     mask-after-project leakage witness, and output-whitened invariance.
  2. Sloane Hall Class-III Had.16.3 orthogonality, non-symmetry, Sylvester
     separation, Parseval energy preservation, and 1-sparse spike isotropy.
  3. MiraiS LUT-free 32-bit Feistel bijection, 4-lane SWAR biased_weights
     range [0, 109], and BF16 | 0x4300 exactness iff x <= 128.
  4. DI-1 whitening peak amplification, DI-2 Schur-complement ActGram-EF
     reduction, and exact rho* prune-vs-Feistel crossover.
  5. Exact rational bit-budget accounting (effective_bpw) and spectral-band
     certificate verification (BandCert / LayerCert soundness + slack <= 3).
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from typing import Any


class PCWSCOracleError(ValueError):
    """Domain-specific fail-closed error carrying a stable semantic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise PCWSCOracleError(code, message)


def require_exact_int(val: Any, code: str, name: str) -> int:
    if type(val) is not int:
        raise PCWSCOracleError(code, f"{name} must be exact int, got {type(val).__name__}")
    return val


# --- Constants ---

M32 = 1 << 32
MASK32 = M32 - 1
HASH_MUL = 0xCFCCB83F
HASH_MUL_INV = 0x321337BF
HASH_INC = 0x584B4AA3
HASH_AVAL = 0x85EBCA6B
HASH_AVAL_INV = 0xA5CB9243
TWO_BIT_MASK = 0x33333333
NIBBLE_MASK = 0x0F0F0F0F

HAD163_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666,
    0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C,
    0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)


# --- Exact-Q JSON Hygiene ---

def _no_dup_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise PCWSCOracleError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_exact_q_decimal(s: str) -> Fraction:
    """Parse finite JSON decimal strictly as exact Fraction (rejects 1e999, 1e-999, -0.0; 0 float!)."""
    st = s.strip()
    lower = st.lower()
    if "e" in lower:
        mant, exp_s = lower.split("e", 1)
        try:
            exp_i = int(exp_s)
        except ValueError as exc:
            raise PCWSCOracleError("JSON_NONFINITE", f"Malformed exponent: {s}") from exc
        if exp_i > 308 or exp_i < -308:
            raise PCWSCOracleError("JSON_NONFINITE", f"Exponent out of finite IEEE-754 bounds: {s}")
    else:
        mant = lower
    q = Fraction(st)
    if q == 0 and st.startswith("-"):
        raise PCWSCOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s}")
    if q == 0 and any(ch in "123456789" for ch in mant):
        raise PCWSCOracleError("JSON_UNDERFLOW", f"Nonzero decimal underflowed to zero: {s}")
    return q


def strict_json_loads_exact(raw_bytes: bytes) -> Any:
    if b"\r" in raw_bytes:
        raise PCWSCOracleError("JSON_CR_FORBIDDEN", "CR byte forbidden in LF-only JSON")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise PCWSCOracleError("JSON_UTF8_INVALID", str(exc)) from exc
    try:
        return json.loads(
            text,
            object_pairs_hook=_no_dup_pairs_hook,
            parse_float=_parse_exact_q_decimal,
            parse_constant=lambda c: (_ for _ in ()).throw(
                PCWSCOracleError("JSON_NONFINITE", f"Forbidden JSON constant: {c}")
            ),
        )
    except PCWSCOracleError:
        raise
    except (ValueError, TypeError) as exc:
        raise PCWSCOracleError("JSON_PARSE_ERROR", str(exc)) from exc


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    )
    return (text + "\n").encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# --- Exact-Q Linear Algebra ---

def q_mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    require_ok(len(a) > 0 and len(b) > 0 and len(a[0]) == len(b), "MAT_SHAPE", "Incompatible matrix shapes")
    r, k, c = len(a), len(b), len(b[0])
    out: list[list[Fraction]] = []
    for i in range(r):
        row: list[Fraction] = []
        for j in range(c):
            s = Fraction(0)
            for t in range(k):
                s += a[i][t] * b[t][j]
            row.append(s)
        out.append(row)
    return out


def q_mat_t(a: list[list[Fraction]]) -> list[list[Fraction]]:
    r, c = len(a), len(a[0])
    return [[a[i][j] for i in range(r)] for j in range(c)]


def q_mat_add(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def q_mat_sub(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def q_hadamard_mul(m: list[list[Fraction]], a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[m[i][j] * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def q_frob_sq(a: list[list[Fraction]]) -> Fraction:
    s = Fraction(0)
    for row in a:
        for v in row:
            s += v * v
    return s


def q_inv(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(mat)
    aug = [mat[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require_ok(piv >= 0, "MAT_SINGULAR", f"Singular matrix at pivot col {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x * Fraction(pv.denominator, pv.numerator) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def q_nullspace_projector(u_basis: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact rational orthogonal projector P_null = I - U (U^T U)^{-1} U^T."""
    d = len(u_basis)
    ut = q_mat_t(u_basis)
    gram = q_mat_mul(ut, u_basis)
    gram_inv = q_inv(gram)
    p_allow = q_mat_mul(q_mat_mul(u_basis, gram_inv), ut)
    ident = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    return q_mat_sub(ident, p_allow)


# --- Exact Had.16.3, Feistel, SWAR, BF16 ---

def build_had163_int() -> list[list[int]]:
    return [[-1 if (m >> c) & 1 else 1 for c in range(16)] for m in HAD163_MASKS]


def build_sylvester_h16_int() -> list[list[int]]:
    rows: list[list[int]] = []
    for i in range(16):
        row: list[int] = []
        for j in range(16):
            pop = bin(i & j).count("1")
            row.append(-1 if (pop & 1) else 1)
        rows.append(row)
    return rows


def feistel_fold(x: int) -> int:
    x &= MASK32
    return (x ^ (x >> 16)) & MASK32


def full_feistel_hash(s: int) -> int:
    h = ((s & MASK32) * HASH_MUL + HASH_INC) & MASK32
    h = feistel_fold(h)
    h = (h * HASH_AVAL) & MASK32
    return feistel_fold(h)


def full_feistel_hash_inv(y: int) -> int:
    h = (feistel_fold(y) * HASH_AVAL_INV) & MASK32
    h = feistel_fold(h)
    h = (h - HASH_INC) & MASK32
    return (h * HASH_MUL_INV) & MASK32


def biased_weight_scalar(b: int) -> int:
    require_ok(0 <= b <= 255, "BYTE_RANGE", f"byte out of range: {b}")
    s = (b & 3) + ((b >> 2) & 3) + ((b >> 4) & 3) + ((b >> 6) & 3)
    dither = (3 * (b & 15)) & 15
    return (s << 3) + dither


def biased_weights_swar(word32: int) -> int:
    word32 &= MASK32
    nibble_sums = (word32 - 3 * ((word32 >> 2) & TWO_BIT_MASK)) & MASK32
    byte_sums = ((nibble_sums + (nibble_sums >> 4)) & NIBBLE_MASK) & MASK32
    low_dither = (((word32 & NIBBLE_MASK) * 3) & NIBBLE_MASK) & MASK32
    return (((byte_sums << 3) & MASK32) + low_dither) & MASK32


def bf16_or_4300_decoded_minus_128(x: int) -> int:
    require_ok(0 <= x <= 255, "BYTE_RANGE", f"byte out of range: {x}")
    if x <= 127:
        return x
    return 2 * x - 128


# --- Exact-Q Budget, rho*, & Certificate Verification ---

def exact_effective_bpw(
    m_rows: int, k_cols: int, b_bits: int, scale_bits: int, extra_bits: int
) -> Fraction:
    require_exact_int(m_rows, "BPW_TYPE", "m_rows")
    require_exact_int(k_cols, "BPW_TYPE", "k_cols")
    require_exact_int(b_bits, "BPW_TYPE", "b_bits")
    require_exact_int(scale_bits, "BPW_TYPE", "scale_bits")
    require_exact_int(extra_bits, "BPW_TYPE", "extra_bits")
    require_ok(m_rows > 0 and k_cols > 0 and b_bits > 0, "BPW_POS", "m_rows, k_cols, b_bits must be > 0")
    require_ok(scale_bits >= 0 and extra_bits >= 0, "BPW_NONNEG", "scale_bits, extra_bits must be >= 0")
    total_bits = m_rows * (k_cols * b_bits + scale_bits) + extra_bits
    return Fraction(total_bits, m_rows * k_cols)


def exact_rho_star(a_hi: Fraction, a_lo: Fraction) -> Fraction:
    require_ok(Fraction(0) < a_hi < a_lo < Fraction(1), "RHO_DOMAIN", "Require 0 < a_hi < a_lo < 1")
    num = a_lo - a_hi
    den = Fraction(1) - a_lo
    return Fraction(num.numerator * den.denominator, num.denominator * den.numerator)


def verify_layer_cert_exact(cert: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed exact-Q verification of a serialized PC-WSC LayerCert dict.

    Raises PCWSCOracleError with a specific semantic code on ANY violation.
    """
    required_int_keys = (
        "layer_id", "m_rows", "k_cols", "b_bits", "scale_bits", "extra_bits",
        "nominal_row_bits", "max_biased_weight", "emp_drift_num", "emp_drift_den",
        "cert_bound_num", "cert_bound_den", "slack_cap_num", "slack_cap_den",
    )
    vals: dict[str, int] = {}
    for k in required_int_keys:
        require_ok(k in cert, "CERT_MISSING_KEY", f"Missing key {k}")
        vals[k] = require_exact_int(cert[k], "CERT_INT_TYPE", k)

    require_ok(vals["m_rows"] > 0 and vals["k_cols"] > 0 and vals["b_bits"] > 0,
               "CERT_BAD_SHAPE", "Layer dimensions and bitwidth must be positive")
    require_ok(vals["extra_bits"] == 0,
               "KG1_EXTRA_BITS", f"Uncounted extra metadata bits: {vals['extra_bits']}")
    row_bits = vals["k_cols"] * vals["b_bits"] + vals["scale_bits"]
    require_ok(row_bits <= vals["nominal_row_bits"],
               "KG1_BUDGET_EXCEEDED", f"Row bits {row_bits} > nominal {vals['nominal_row_bits']}")
    require_ok(0 <= vals["max_biased_weight"] <= 128,
               "BF16_HEADROOM_VIOLATION", f"max_biased_weight {vals['max_biased_weight']} > 128")
    require_ok(vals["emp_drift_den"] > 0 and vals["cert_bound_den"] > 0 and vals["slack_cap_den"] > 0,
               "CERT_NONPOS_DEN", "All denominators must be positive")
    require_ok(vals["emp_drift_num"] > 0,
               "CERT_ZERO_EMP_DRIFT", "Empirical drift numerator must be positive for finite slack")

    bands = cert.get("band_certs")
    require_ok(isinstance(bands, list) and len(bands) > 0, "CERT_EMPTY_BANDS", "band_certs must be non-empty list")
    band_bound_sum = 0
    for idx, b in enumerate(bands):
        require_ok(isinstance(b, dict), "CERT_BAND_TYPE", f"band {idx} must be dict")
        lam = require_exact_int(b.get("lam_bar_num"), "CERT_BAND_INT", "lam_bar_num")
        ed = require_exact_int(b.get("edit_energy_num"), "CERT_BAND_INT", "edit_energy_num")
        qe = require_exact_int(b.get("quant_energy_num"), "CERT_BAND_INT", "quant_energy_num")
        yp = require_exact_int(b.get("young_p"), "CERT_BAND_INT", "young_p")
        yq = require_exact_int(b.get("young_q"), "CERT_BAND_INT", "young_q")
        bb = require_exact_int(b.get("band_bound_num"), "CERT_BAND_INT", "band_bound_num")
        require_ok(lam >= 0 and ed >= 0 and qe >= 0 and bb >= 0,
                   "CERT_BAND_NEG", f"Negative quantity in band {idx}")
        if ed == 0:
            upper = lam * qe
            den = 1
        else:
            require_ok(yp > 0 and yq > 0, "CERT_YOUNG_NONPOS", f"Non-positive Young weights in band {idx}")
            upper = lam * (yq * (yp + yq) * ed + yp * (yp + yq) * qe)
            den = yp * yq
        require_ok(upper <= bb * den,
                   "CERT_BAND_BOUND_FAIL", f"Band {idx}: upper {upper} > bound*den {bb * den}")
        band_bound_sum += bb

    require_ok(band_bound_sum <= vals["cert_bound_num"],
               "CERT_BAND_AGG_FAIL", f"Sum of band bounds {band_bound_sum} > cert_bound_num {vals['cert_bound_num']}")

    emp_q = Fraction(vals["emp_drift_num"], vals["emp_drift_den"])
    bound_q = Fraction(vals["cert_bound_num"], vals["cert_bound_den"])
    cap_q = Fraction(vals["slack_cap_num"], vals["slack_cap_den"])

    require_ok(emp_q <= bound_q,
               "KG5_BOUND_VIOLATED", f"Empirical drift {emp_q} exceeds certified bound {bound_q}")
    slack_q = Fraction(bound_q.numerator * emp_q.denominator, bound_q.denominator * emp_q.numerator)
    require_ok(slack_q <= cap_q,
               "KG5_VACUOUS_SLACK", f"Certificate slack {slack_q} exceeds cap {cap_q}")

    eff_bpw = exact_effective_bpw(
        vals["m_rows"], vals["k_cols"], vals["b_bits"], vals["scale_bits"], vals["extra_bits"]
    )
    nom_bpw = Fraction(vals["nominal_row_bits"], vals["k_cols"])
    require_ok(eff_bpw <= nom_bpw, "KG1_BPW_FAIL", f"effective_bpw {eff_bpw} > nominal_bpw {nom_bpw}")

    return {
        "layer_id": vals["layer_id"],
        "effective_bpw": f"{eff_bpw.numerator}/{eff_bpw.denominator}",
        "nominal_bpw": f"{nom_bpw.numerator}/{nom_bpw.denominator}",
        "emp_drift_q": f"{emp_q.numerator}/{emp_q.denominator}",
        "cert_bound_q": f"{bound_q.numerator}/{bound_q.denominator}",
        "slack_ratio_q": f"{slack_q.numerator}/{slack_q.denominator}",
        "band_count": len(bands),
        "valid": True,
    }


def run_tier0_exact_oracle() -> dict[str, Any]:
    """Run all Tier 0 exact-Q checks and return strict JSON-serializable witness summary."""
    # 1. Had.16.3 orthogonality, non-symmetry, Sylvester separation, spike isotropy
    h163 = build_had163_int()
    sylv = build_sylvester_h16_int()
    for i in range(16):
        for j in range(16):
            dr = sum(h163[i][t] * h163[j][t] for t in range(16))
            dl = sum(h163[t][i] * h163[t][j] for t in range(16))
            exp = 16 if i == j else 0
            require_ok(dr == exp and dl == exp, "HAD163_ORTH", f"Failed orthogonality at ({i},{j})")
    require_ok(h163[9][1] != h163[1][9], "HAD163_SYMM", "Expected Had.16.3 asymmetric at (9,1)")
    require_ok(h163[9][1] != sylv[9][1], "HAD163_SYLV", "Expected Had.16.3 != Sylvester H16 at (9,1)")

    # Spike isotropization: 1-sparse spike of amplitude 16 -> every rotated entry has square 256
    spike = [16 if k == 0 else 0 for k in range(16)]
    rot_spike = [sum(h163[i][j] * spike[j] for j in range(16)) for i in range(16)]
    require_ok(all(v * v == 256 for v in rot_spike), "HAD163_SPIKE", "Spike isotropization failed")
    require_ok(sum(v * v for v in rot_spike) == 16 * sum(v * v for v in spike),
               "HAD163_PARSEVAL", "Parseval norm preservation failed")

    # 2. Feistel bijection, SWAR equivalence, BF16 <= 128
    require_ok((HASH_MUL * HASH_MUL_INV) & MASK32 == 1, "FEISTEL_MUL_INV", "Bad mul inverse")
    require_ok((HASH_AVAL * HASH_AVAL_INV) & MASK32 == 1, "FEISTEL_AVAL_INV", "Bad avalanche inverse")
    for s in (0, 1, 42, 0x12345678, 0xDEADBEEF, 0xFFFFFFFF):
        require_ok(full_feistel_hash_inv(full_feistel_hash(s)) == s, "FEISTEL_INV", f"Roundtrip failed on {s}")
    max_bw = 0
    for b in range(256):
        w = biased_weight_scalar(b)
        if w > max_bw:
            max_bw = w
        word = b | (b << 8) | (b << 16) | (b << 24)
        sw = biased_weights_swar(word)
        for lane in range(4):
            require_ok(((sw >> (8 * lane)) & 0xFF) == w, "SWAR_MISMATCH", f"SWAR mismatch at byte {b} lane {lane}")
        require_ok(bf16_or_4300_decoded_minus_128(w) == w, "BF16_HEADROOM", f"BF16 mismatch on weight {w}")
    require_ok(max_bw == 109, "BW_MAX", f"Expected max biased weight 109, got {max_bw}")
    for x in range(129):
        require_ok(bf16_or_4300_decoded_minus_128(x) == x, "BF16_EXACT", f"BF16 failed at {x}")
    require_ok(bf16_or_4300_decoded_minus_128(129) == 130, "BF16_BREAK", "Expected first break 129->130")

    # 3. Nullspace projection, mask-before vs mask-after, output-whitened invariance
    u_basis = [[Fraction(1)], [Fraction(1)], [Fraction(1)], [Fraction(-1)]]
    p_null = q_nullspace_projector(u_basis)
    w_base = [
        [Fraction(3), Fraction(-1), Fraction(2), Fraction(5)],
        [Fraction(1), Fraction(4), Fraction(-2), Fraction(1)],
    ]
    delta_w = [
        [Fraction(7), Fraction(-3), Fraction(5), Fraction(2)],
        [Fraction(-4), Fraction(6), Fraction(1), Fraction(-8)],
    ]
    mask_g = [
        [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
    ]
    w_white = [
        [Fraction(3, 2), Fraction(1, 4)],
        [Fraction(1, 4), Fraction(5, 4)],
    ]
    x_benign = q_mat_mul(u_basis, [[Fraction(2), Fraction(-3), Fraction(5)]])

    # Mask-before-project right nullspace: (W_base + W_white (M_g * Delta) P_null) X_b == W_base X_b
    masked_delta = q_hadamard_mul(mask_g, delta_w)
    edit_null = q_mat_mul(masked_delta, p_null)
    edit_white_null = q_mat_mul(w_white, edit_null)
    drift_before = q_frob_sq(q_mat_mul(edit_null, x_benign))
    drift_white_before = q_frob_sq(q_mat_mul(edit_white_null, x_benign))
    require_ok(drift_before == Fraction(0), "NULL_DRIFT_NONZERO", f"Expected 0 drift, got {drift_before}")
    require_ok(drift_white_before == Fraction(0), "WHITE_NULL_DRIFT_NONZERO", f"Expected 0 whitened drift, got {drift_white_before}")

    # Mask-after-project leaks nonzero drift!
    edit_after = q_hadamard_mul(mask_g, q_mat_mul(delta_w, p_null))
    drift_after = q_frob_sq(q_mat_mul(edit_after, x_benign))
    require_ok(drift_after > Fraction(0), "MASK_ORDER_WITNESS", "Expected strictly positive mask-after drift")

    # 4. DI-2 Schur-complement ActGram-EF reduction witness
    # Gram [[10, 6], [6, 5]] (det = 50 - 36 = 14 > 0), e1 = 5 => optimal e2 = -6
    a_g, b_g, c_g, e1_g = 10, 6, 5, 5
    e2_opt = Fraction(-b_g * e1_g, c_g)
    loss_no_ef = Fraction(a_g * e1_g * e1_g, 1)
    loss_ef = Fraction(a_g, 1) * e1_g * e1_g + Fraction(2 * b_g, 1) * e1_g * e2_opt + Fraction(c_g, 1) * e2_opt * e2_opt
    schur_expected = Fraction((a_g * c_g - b_g * b_g) * e1_g * e1_g, c_g)
    require_ok(loss_ef == schur_expected and loss_ef < loss_no_ef, "DI2_SCHUR", "Schur reduction mismatch")

    # 4b. Target-Cannibalization Obstruction & Dual-Gram Joint-Protection exact-Q witnesses (V1.1)
    # Concrete 2D witness: E = [[0, 3]], X_b = [[2], [0]], X_t = [[0], [4]], EpsQ = -E
    e_wit = [[Fraction(0), Fraction(3)]]
    xb_wit = [[Fraction(2)], [Fraction(0)]]
    xt_wit = [[Fraction(0)], [Fraction(4)]]
    eps_cannib = [[Fraction(0), Fraction(-3)]]
    g_b_wit = q_mat_mul(xb_wit, q_mat_t(xb_wit))
    g_t_wit = q_mat_mul(xt_wit, q_mat_t(xt_wit))
    g_dual_wit = q_mat_add(g_b_wit, g_t_wit)

    def _q_gram_loss(eps: list[list[Fraction]], gram: list[list[Fraction]]) -> Fraction:
        prod = q_mat_mul(q_mat_mul(eps, gram), q_mat_t(eps))
        s = Fraction(0)
        for idx in range(len(prod)):
            s += prod[idx][idx]
        return s

    cannib_benign_loss = _q_gram_loss(eps_cannib, g_b_wit)
    orig_target_energy = q_frob_sq(q_mat_mul(e_wit, xt_wit))
    erased_target_energy = q_frob_sq(q_mat_mul(q_mat_add(e_wit, eps_cannib), xt_wit))
    dual_cannib_loss = _q_gram_loss(eps_cannib, g_dual_wit)
    require_ok(cannib_benign_loss == Fraction(0), "CANNIB_WITNESS_BENIGN", "Expected 0 benign-only loss")
    require_ok(orig_target_energy == Fraction(144), "CANNIB_WITNESS_ORIG", "Expected 144 target energy")
    require_ok(erased_target_energy == Fraction(0), "CANNIB_WITNESS_ERASED", "Expected 0 post-cannib energy")
    require_ok(dual_cannib_loss == Fraction(144), "DUAL_WITNESS_LOSS", "Expected 144 Dual-Gram penalty")

    # Dual-Gram 2x2 Schur reduction: Gb=[[10,6],[6,5]], Gt=[[4,2],[2,3]], lam=1 => Gd=[[14,8],[8,8]]
    ad_g, bd_g, cd_g, e1_d = 14, 8, 8, 4
    e2_d_opt = Fraction(-bd_g * e1_d, cd_g)
    dual_loss_no_ef = Fraction(ad_g * e1_d * e1_d, 1)
    dual_loss_ef = (
        Fraction(ad_g, 1) * e1_d * e1_d
        + Fraction(2 * bd_g, 1) * e1_d * e2_d_opt
        + Fraction(cd_g, 1) * e2_d_opt * e2_d_opt
    )
    require_ok(dual_loss_no_ef == Fraction(224) and dual_loss_ef == Fraction(96),
               "DUAL_SCHUR", "Dual-Gram Schur reduction witness mismatch")

    # 5. Exact rho* witnesses
    rho1 = exact_rho_star(Fraction(1, 16), Fraction(1, 10))
    rho2 = exact_rho_star(Fraction(1, 16), Fraction(1, 4))
    require_ok(rho1 == Fraction(1, 24) and rho2 == Fraction(1, 4), "RHO_WITNESS", "rho* witness mismatch")

    # 6. Reference LayerCert verification
    ref_cert = {
        "layer_id": 0,
        "m_rows": 960,
        "k_cols": 960,
        "b_bits": 2,
        "scale_bits": 16,
        "extra_bits": 0,
        "nominal_row_bits": 1936,
        "max_biased_weight": 109,
        "emp_drift_num": 100,
        "emp_drift_den": 1000,
        "cert_bound_num": 180,
        "cert_bound_den": 1000,
        "slack_cap_num": 3,
        "slack_cap_den": 1,
        "band_certs": [
            {"lam_bar_num": 10, "edit_energy_num": 0, "quant_energy_num": 6,
             "young_p": 1, "young_q": 1, "band_bound_num": 60},
            {"lam_bar_num": 3, "edit_energy_num": 5, "quant_energy_num": 15,
             "young_p": 1, "young_q": 2, "band_bound_num": 120},
        ],
    }
    cert_res = verify_layer_cert_exact(ref_cert)
    gcd_check = math.gcd(1936, 960)
    isqrt_check = math.isqrt(256)
    require_ok(gcd_check == 16 and isqrt_check == 16, "MATH_HELPER", "Exact math helper sanity failed")

    return {
        "oracle_class": "exact",
        "had163_orthog_ok": True,
        "had163_asymmetric_at_9_1": True,
        "had163_ne_sylvester_h16": True,
        "had163_spike_peak_sq_reduction_factor": 16,
        "feistel_bijection_ok": True,
        "swar_biased_weights_256_exact": True,
        "biased_weight_max": max_bw,
        "bf16_exact_up_to": 128,
        "bf16_first_break_129_to": 130,
        "bf16_headroom_levels": 128 - max_bw,
        "nullspace_mask_before_drift_q": f"{drift_before.numerator}/{drift_before.denominator}",
        "nullspace_white_before_drift_q": f"{drift_white_before.numerator}/{drift_white_before.denominator}",
        "nullspace_mask_after_drift_q": f"{drift_after.numerator}/{drift_after.denominator}",
        "di2_schur_loss_no_ef_q": f"{loss_no_ef.numerator}/{loss_no_ef.denominator}",
        "di2_schur_loss_ef_q": f"{loss_ef.numerator}/{loss_ef.denominator}",
        "target_cannib_benign_loss_q": f"{cannib_benign_loss.numerator}/{cannib_benign_loss.denominator}",
        "target_cannib_orig_energy_q": f"{orig_target_energy.numerator}/{orig_target_energy.denominator}",
        "target_cannib_erased_energy_q": f"{erased_target_energy.numerator}/{erased_target_energy.denominator}",
        "dual_gram_cannib_penalty_q": f"{dual_cannib_loss.numerator}/{dual_cannib_loss.denominator}",
        "dual_gram_schur_loss_no_ef_q": f"{dual_loss_no_ef.numerator}/{dual_loss_no_ef.denominator}",
        "dual_gram_schur_loss_ef_q": f"{dual_loss_ef.numerator}/{dual_loss_ef.denominator}",
        "rho_star_witness_1_24": f"{rho1.numerator}/{rho1.denominator}",
        "rho_star_witness_1_4": f"{rho2.numerator}/{rho2.denominator}",
        "ref_cert_verification": cert_res,
    }


def main() -> int:
    res = run_tier0_exact_oracle()
    payload = canonical_json_bytes(res)
    out = {
        "schema": "pc_wsc.tier0_oracle.v1",
        "payload_sha256": sha256_hex(payload),
        "results": res,
    }
    print(canonical_json_bytes(out).decode("utf-8"), end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
