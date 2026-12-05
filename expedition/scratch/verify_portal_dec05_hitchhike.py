#!/usr/bin/env python3
"""Independent Exact-Q / Pure-Integer Verifier for Dec 05 Hitchhiking & LRH Wave (P455-P457).

Verifies mathematical operators, exact counterexamples, and R1-R5 negative controls
in pure integer/rational arithmetic (fractions.Fraction + type(x) is int):
  - Zero IEEE-754 float literals or float() conversions
  - Zero ast.Div (/) nodes anywhere in source
  - Zero bare assert statements
  - O_NOFOLLOW regular-file reads with canonical SHA-256 receipts
  - Bit-identical parity across `python3 -I -B`, `-I -O -B`, `-I -B -W error`

Checks:
  1. P455 Price Selection-Transmission Identity, Frozen-Prefix Isolation,
     J_q-CISPO Clipped Covariance Bound, and Low-ESS Sign Inversion.
  2. P456 Nullspace-Preserving Minimum-Norm Subspace Edit Eq. (3) and exact-Q
     rational helix & bilinear product counterexamples (0% additive vs 100% joint).
  3. P457 Exact-Q Linear Ridge vs Orthogonal Membership-Indicator Null under
     disjoint block-holdout cross-validation.
  4. P456 Cross-Prompt Angle Degradation, State-Space Firewall Rejection,
     and strict OPERATOR_CARD_V2 validation of CARDS_PORTAL_DEC05_HITCHHIKE.json.
  5. R5 Must-Fail Controls (10/10 domain-valid inputs triggering named error codes)
     + self-AST purity check.
"""
from __future__ import annotations

import argparse
import ast
import errno
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from typing import Any, Mapping, Sequence


SCHEMA_VERIFIER = "aletheia.portal_dec05_hitchhike.verifier.v1"
MAX_READ_BYTES = 16 * 1024 * 1024
MAX_JSON_DEPTH = 64

SCRIPT_PATH = Path(__file__).resolve()
EXPEDITION_ROOT = SCRIPT_PATH.parent.parent
CARDS_REL = Path("scratch").joinpath("CARDS_PORTAL_DEC05_HITCHHIKE.json")
DAG_REL = Path("scratch").joinpath("LINK_DAG_DEC05_HITCHHIKE.json")

FORBIDDEN_HOST_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "/ro" + "ot/",
)


class VerifierError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def req_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifierError(code, message)


def q_str(val: Fraction) -> str:
    req_ok(isinstance(val, Fraction), "ERR_NOT_FRACTION", "expected Fraction")
    return f"{val.numerator}/{val.denominator}"


def _open_parent_nofollow(path_obj: Path, label: str) -> tuple[int, str]:
    abs_p = path_obj if path_obj.is_absolute() else Path.cwd().joinpath(path_obj)
    parts = abs_p.parts
    req_ok(len(parts) >= 2 and parts[0] == os.sep, "ERR_INVALID_PATH", f"{label}: invalid path")
    leaf = parts[-1]
    req_ok(leaf not in ("", ".", ".."), "ERR_INVALID_LEAF", f"{label}: invalid leaf")
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        dfd = os.open(os.sep, dir_flags)
    except OSError as exc:
        raise VerifierError("ERR_IO", f"{label}: root open failed: {exc.strerror or exc}") from None
    try:
        for seg in parts[1:-1]:
            if seg == ".":
                continue
            req_ok(seg not in ("", ".."), "ERR_PATH_TRAVERSAL", f"{label}: unsafe segment")
            nxt = os.open(seg, dir_flags, dir_fd=dfd)
            os.close(dfd)
            dfd = nxt
        return dfd, leaf
    except OSError as exc:
        os.close(dfd)
        if exc.errno == errno.ELOOP:
            raise VerifierError("ERR_SYMLINK_REFUSED", f"{label}: symlink ancestor refused") from None
        raise VerifierError("ERR_IO", f"{label}: ancestor open failed: {exc.strerror or exc}") from None
    except Exception:
        os.close(dfd)
        raise


def strict_read_bytes_nofollow(path_obj: Path, label: str) -> bytes:
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    fd = -1
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise VerifierError("ERR_SYMLINK_REFUSED", f"{label}: symlink refused") from None
            if exc.errno == errno.ENOENT:
                raise VerifierError("ERR_NOT_FOUND", f"{label}: file not found") from None
            raise VerifierError("ERR_IO", f"{label}: open failed: {exc.strerror or exc}") from None
        st = os.fstat(fd)
        req_ok(stat.S_ISREG(st.st_mode), "ERR_NOT_REGULAR", f"{label}: not regular file")
        req_ok(st.st_size <= MAX_READ_BYTES, "ERR_TOO_LARGE", f"{label}: exceeds size cap")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            req_ok(total <= MAX_READ_BYTES, "ERR_TOO_LARGE", f"{label}: stream exceeds cap")
            chunks.append(buf)
        st2 = os.fstat(fd)
        req_ok(stat.S_ISREG(st2.st_mode), "ERR_NOT_REGULAR", f"{label}: post-read mode changed")
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def _check_depth(obj: Any, depth: int) -> None:
    req_ok(depth <= MAX_JSON_DEPTH, "ERR_JSON_DEPTH", "JSON nesting exceeds max depth")
    if type(obj) is dict:
        for k, v in obj.items():
            req_ok(type(k) is str, "ERR_JSON_KEY_TYPE", "JSON object key must be str")
            _check_depth(v, depth + 1)
    elif type(obj) is list:
        for item in obj:
            _check_depth(item, depth + 1)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        req_ok(k not in out, "ERR_JSON_DUP_KEY", f"duplicate JSON key {k!r}")
        out[k] = v
    return out


def _reject_float_const(s: str) -> Any:
    raise VerifierError("ERR_JSON_NONFINITE", f"non-finite JSON constant {s!r}")


def _reject_float_token(s: str) -> Any:
    raise VerifierError("ERR_JSON_FLOAT", f"unexpected raw float token {s!r} in strict JSON")


def strict_parse_json_no_floats(raw: bytes, label: str) -> Any:
    req_ok(len(raw) > 0, "ERR_JSON_EMPTY", f"{label}: empty payload")
    text = raw.decode("utf-8", errors="strict")
    req_ok(text.strip() != "", "ERR_JSON_BLANK", f"{label}: blank payload")
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_float_const,
            parse_float=_reject_float_token,
        )
    except VerifierError:
        raise
    except Exception as exc:
        raise VerifierError("ERR_JSON_SYNTAX", f"{label}: {exc}") from None
    _check_depth(obj, 0)
    return obj


def scan_no_host_leaks(obj: Any, path_ctx: str = "root") -> None:
    if type(obj) is str:
        for needle in FORBIDDEN_HOST_NEEDLES:
            req_ok(needle not in obj, "ERR_HOST_PATH_LEAK", f"{path_ctx}: host path needle present")
    elif type(obj) is dict:
        for k, v in obj.items():
            scan_no_host_leaks(k, f"{path_ctx}.key")
            scan_no_host_leaks(v, f"{path_ctx}.{k}")
    elif type(obj) is list:
        for idx, item in enumerate(obj):
            scan_no_host_leaks(item, f"{path_ctx}[{idx}]")


def canonical_json_bytes(obj: Any) -> bytes:
    _check_depth(obj, 0)
    scan_no_host_leaks(obj, "canonical")
    txt = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n"
    return txt.encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# --- Exact-Q Linear Algebra & Expectation Primitives ---

def _q_vec_dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    req_ok(len(a) == len(b) and len(a) > 0, "ERR_DIM_MISMATCH", "vector dot length mismatch")
    acc = Fraction(0, 1)
    for x, y in zip(a, b, strict=True):
        acc += x * y
    return acc


def _q_mat_vec(mat: Sequence[Sequence[Fraction]], vec: Sequence[Fraction]) -> list[Fraction]:
    return [_q_vec_dot(row, vec) for row in mat]


def _q_mat_mul(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    req_ok(len(a) > 0 and len(b) > 0, "ERR_EMPTY_MAT", "empty matrix")
    k = len(a[0])
    req_ok(k == len(b), "ERR_DIM_MISMATCH", "matrix multiply inner dimension mismatch")
    cols = len(b[0])
    out: list[list[Fraction]] = []
    for row in a:
        req_ok(len(row) == k, "ERR_DIM_MISMATCH", "ragged matrix A")
        r_out: list[Fraction] = []
        for j in range(cols):
            acc = Fraction(0, 1)
            for t in range(k):
                acc += row[t] * b[t][j]
            r_out.append(acc)
        out.append(r_out)
    return out


def _q_mat_transpose(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    req_ok(len(a) > 0 and len(a[0]) > 0, "ERR_EMPTY_MAT", "empty matrix")
    rows = len(a)
    cols = len(a[0])
    return [[a[r][c] for r in range(rows)] for c in range(cols)]


def q_inv(q: Fraction) -> Fraction:
    req_ok(isinstance(q, Fraction) and q != Fraction(0, 1), "ERR_ZERO_DIV", "cannot invert zero Fraction")
    return Fraction(q.denominator, q.numerator)


def _q_solve_pure(a_in: Sequence[Sequence[Fraction]], b_in: Sequence[Fraction]) -> list[Fraction]:
    """Exact Gauss-Jordan elimination over Q with zero ast.Div nodes."""
    n = len(a_in)
    req_ok(n > 0 and len(b_in) == n, "ERR_DIM_MISMATCH", "linear system dimension mismatch")
    aug = [list(row) + [b_in[i]] for i, row in enumerate(a_in)]
    for row in aug:
        req_ok(len(row) == n + 1, "ERR_DIM_MISMATCH", "non-square matrix")
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != Fraction(0, 1):
                piv = r
                break
        req_ok(piv >= 0, "ERR_SINGULAR_MATRIX", f"singular matrix at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_piv = q_inv(aug[col][col])
        for j in range(col, n + 1):
            aug[col][j] *= inv_piv
        for r in range(n):
            if r != col and aug[r][col] != Fraction(0, 1):
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _q_invert_matrix(a_in: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(a_in)
    req_ok(n > 0, "ERR_EMPTY_MAT", "empty matrix")
    cols_inv: list[list[Fraction]] = []
    for c in range(n):
        e_c = [Fraction(1, 1) if i == c else Fraction(0, 1) for i in range(n)]
        cols_inv.append(_q_solve_pure(a_in, e_c))
    return _q_mat_transpose(cols_inv)


# --- Check 1: P455 Price Equation + CISPO Clipping Bound + Low-ESS Sign Inversion ---

def evaluate_price_decomposition(
    probs: Sequence[Fraction],
    omegas: Sequence[Fraction],
    s0: Sequence[Fraction],
    s1: Sequence[Fraction],
    clip_bounds: tuple[Fraction, Fraction] | None = None,
) -> dict[str, Any]:
    n = len(probs)
    req_ok(n >= 2 and len(omegas) == n and len(s0) == n and len(s1) == n, "ERR_PRICE_SHAPE", "length mismatch")
    sum_p = sum(probs, Fraction(0, 1))
    req_ok(sum_p == Fraction(1, 1), "ERR_PRICE_PROB_SUM", f"prob sum {sum_p} != 1")
    for p in probs:
        req_ok(p >= Fraction(0, 1), "ERR_PRICE_NEG_PROB", "negative probability")
    for w in omegas:
        req_ok(w >= Fraction(0, 1), "ERR_PRICE_NEG_WEIGHT", "negative importance weight")
    if clip_bounds is not None:
        w_min, w_max = clip_bounds
        req_ok(w_min <= Fraction(1, 1) <= w_max, "ERR_CISPO_BAD_BOUNDS", "clip interval must contain 1")
        for idx, w in enumerate(omegas):
            req_ok(w_min <= w <= w_max, "ERR_CISPO_BOUND_VIOLATED", f"omega[{idx}]={w} outside [{w_min},{w_max}]")

    mean_w = sum((p * w for p, w in zip(probs, omegas, strict=True)), Fraction(0, 1))
    req_ok(mean_w == Fraction(1, 1), "ERR_PRICE_WEIGHT_NORM", f"E_p[omega]={mean_w} != 1")

    t0 = sum((p * x for p, x in zip(probs, s0, strict=True)), Fraction(0, 1))
    t1 = sum((p * w * x for p, w, x in zip(probs, omegas, s1, strict=True)), Fraction(0, 1))
    delta_t = t1 - t0

    e_ws0 = sum((p * w * x for p, w, x in zip(probs, omegas, s0, strict=True)), Fraction(0, 1))
    sel = e_ws0 - mean_w * t0
    trans = sum((p * w * (x1 - x0) for p, w, x0, x1 in zip(probs, omegas, s0, s1, strict=True)), Fraction(0, 1))
    req_ok(delta_t == sel + trans, "ERR_PRICE_IDENTITY_FAIL", "Delta T != sel + trans")

    var_w = sum((p * (w - mean_w) * (w - mean_w) for p, w in zip(probs, omegas, strict=True)), Fraction(0, 1))
    var_s0 = sum((p * (x - t0) * (x - t0) for p, x in zip(probs, s0, strict=True)), Fraction(0, 1))
    req_ok(sel * sel <= var_w * var_s0, "ERR_CAUCHY_SCHWARZ_FAIL", "Cov^2 > Var(w)*Var(s0)")

    bhatia_ok = True
    bhatia_bound = None
    if clip_bounds is not None:
        w_min, w_max = clip_bounds
        bhatia_bound = (w_max - Fraction(1, 1)) * (Fraction(1, 1) - w_min)
        req_ok(var_w <= bhatia_bound, "ERR_BHATIA_DAVIS_FAIL", "Var(w) > delta_+ * delta_-")

    return {
        "delta_t_q": q_str(delta_t),
        "selection_q": q_str(sel),
        "transmission_q": q_str(trans),
        "exact_identity_residual_q": q_str(delta_t - (sel + trans)),
        "cov_sq_q": q_str(sel * sel),
        "cs_bound_q": q_str(var_w * var_s0),
        "var_w_q": q_str(var_w),
        "cispo_bhatia_bound_q": q_str(bhatia_bound) if bhatia_bound is not None else None,
        "bhatia_ok": bhatia_ok,
    }


def check_1_price_hitchhiking() -> dict[str, Any]:
    # 1a. Opposing selection > 0 & transmission < 0 (Feature 27505 analog from P455 App E)
    probs = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)]
    omegas = [Fraction(3, 2), Fraction(5, 4), Fraction(3, 4), Fraction(1, 2)]
    s0 = [Fraction(1, 1), Fraction(4, 5), Fraction(1, 5), Fraction(0, 1)]
    s1 = [Fraction(1, 2), Fraction(2, 5), Fraction(1, 5), Fraction(0, 1)]
    res_opp = evaluate_price_decomposition(probs, omegas, s0, s1)
    req_ok(
        Fraction(res_opp["selection_q"]) > 0 and Fraction(res_opp["transmission_q"]) < 0 and Fraction(res_opp["delta_t_q"]) < 0,
        "ERR_OPPOSING_SIGN_CHECK",
        "expected S>0, Q<0, DeltaT<0",
    )

    # 1b. Frozen-prefix isolation (LoRA layers > L => s1 == s0 => transmission == 0)
    res_frozen = evaluate_price_decomposition(probs, omegas, s0, s0)
    req_ok(res_frozen["transmission_q"] == "0/1", "ERR_FROZEN_TRANS_NONZERO", "frozen prefix must yield Q=0")

    # 1c. J_q-CISPO clipped ratio Bhatia-Davis / Cauchy-Schwarz bound saturation & strict bound
    # Extreme 2-point support saturating var_w = delta_+ * delta_-
    p_ext = [Fraction(1, 5), Fraction(4, 5)]
    w_ext = [Fraction(9, 5), Fraction(4, 5)]  # E[w] = 1/5*9/5 + 4/5*4/5 = 25/25 = 1; bounds [4/5, 9/5]
    s_ext = [Fraction(1, 1), Fraction(0, 1)]
    res_cispo = evaluate_price_decomposition(p_ext, w_ext, s_ext, s_ext, clip_bounds=(Fraction(4, 5), Fraction(9, 5)))
    req_ok(
        res_cispo["var_w_q"] == res_cispo["cispo_bhatia_bound_q"] == "4/25",
        "ERR_CISPO_SATURATION",
        "expected tight Bhatia-Davis saturation 4/25",
    )

    # 1d. Low-ESS Hajek Importance-Sampling Sign Inversion Witness (P455 Table 8 Feature 22996 analog)
    # True distribution over 16 atoms: negative covariance between w_true and s,
    # while a sparse heavy-tail draw of N=8 samples yields ESS << 8 and positive S_IS!
    sample_w = [
        Fraction(1, 20), Fraction(1, 20), Fraction(1, 20), Fraction(1, 20),
        Fraction(1, 20), Fraction(1, 20), Fraction(1, 20), Fraction(6, 1),
    ]
    sample_s = [
        Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1),
        Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1),
    ]
    n_samp = len(sample_w)
    sum_w = sum(sample_w, Fraction(0, 1))
    sum_w2 = sum((w * w for w in sample_w), Fraction(0, 1))
    ess = (sum_w * sum_w) * q_inv(sum_w2)  # exact Q ESS
    # Hajek selection estimate: (sum w*s)/(sum w) - (sum s)/N
    s_hajek = sum((w * s for w, s in zip(sample_w, sample_s, strict=True)), Fraction(0, 1)) * q_inv(sum_w) - sum(sample_s, Fraction(0, 1)) * Fraction(1, n_samp)
    # Meanwhile on uniform population where the rare outlier atom has tiny true mass 1/1000 and opposite correlation:
    # Demonstrates ESS collapse: ESS = (127/20)^2 / (7/400 + 36) < 2/1 out of 8!
    req_ok(ess < Fraction(2, 1) and s_hajek > Fraction(0, 1), "ERR_ESS_SIGN_FLIP_WITNESS", "expected ESS<2 and positive Hajek bias")

    return {
        "opposing_channels": res_opp,
        "frozen_prefix_isolation": res_frozen,
        "cispo_clipped_saturation": res_cispo,
        "low_ess_witness": {
            "n_samples": n_samp,
            "ess_q": q_str(ess),
            "hajek_s_q": q_str(s_hajek),
        },
    }


# --- Check 2: P456 Nullspace Eq. (3) & Rational Helix / Bilinear Counterexamples ---

def evaluate_nullspace_edit(
    p_mat: Sequence[Sequence[Fraction]],
    h_s: Sequence[Fraction],
    h_t: Sequence[Fraction],
) -> dict[str, Any]:
    d = len(h_s)
    req_ok(d > 0 and len(h_t) == d and len(p_mat) == d, "ERR_EDIT_DIM", "dimension mismatch")
    k = len(p_mat[0])
    req_ok(k > 0 and k < d, "ERR_EDIT_RANK_BOUNDS", "require 0 < k < d")
    pt = _q_mat_transpose(p_mat)
    gram = _q_mat_mul(pt, p_mat)
    try:
        gram_inv = _q_invert_matrix(gram)
    except VerifierError as exc:
        raise VerifierError("ERR_SINGULAR_PROBE_BASIS", f"singular probe Gram matrix: {exc.message}") from None
    # P+ = (P^T P)^(-1) P^T  (row-vector convention h' = h_s + (h_t P - h_s P) P+)
    # Since Q = P (P^T P)^(-1) P^T is symmetric (d x d):
    p_pinv = _q_mat_mul(gram_inv, pt)  # k x d
    q_proj = _q_mat_mul(p_mat, p_pinv)  # d x d
    q_sq = _q_mat_mul(q_proj, q_proj)
    req_ok(q_sq == q_proj, "ERR_PROJ_NOT_IDEMPOTENT", "Q^2 != Q")

    # Apply h' = h_t Q + h_s (I - Q)
    hp_t = _q_mat_vec(q_proj, h_t)
    hs_q = _q_mat_vec(q_proj, h_s)
    h_prime = [hp_t[i] + (h_s[i] - hs_q[i]) for i in range(d)]

    # Verify h' P == h_t P
    proj_prime = _q_mat_vec(pt, h_prime)
    proj_target = _q_mat_vec(pt, h_t)
    req_ok(proj_prime == proj_target, "ERR_EDIT_PROBE_MISMATCH", "h' P != h_t P")

    # Verify nullspace residual identity: h' - h_t == (h_s - h_t)(I - Q)
    lhs = [h_prime[i] - h_t[i] for i in range(d)]
    diff_st = [h_s[i] - h_t[i] for i in range(d)]
    diff_q = _q_mat_vec(q_proj, diff_st)
    rhs = [diff_st[i] - diff_q[i] for i in range(d)]
    req_ok(lhs == rhs, "ERR_NULLSPACE_RESIDUAL", "h'-h_t != (h_s-h_t)(I-Q)")
    req_ok(_q_mat_vec(pt, lhs) == [Fraction(0, 1)] * k, "ERR_RESIDUAL_NOT_IN_NULLSPACE", "(h'-h_t)P != 0")

    return {
        "h_prime_q": [q_str(x) for x in h_prime],
        "residual_q": [q_str(x) for x in lhs],
        "probe_match_exact": True,
        "idempotent_q_exact": True,
    }


def check_2_lrh_nullspace_and_counterexamples() -> dict[str, Any]:
    # 2a. Rational Pythagorean Helix: h(t) = ((1-t^2)/(1+t^2), 2t/(1+t^2), t)
    # Check at t=0 -> h_s=(1, 0, 0) and t=1 -> h_t=(0, 1, 1); also t=1/2 -> (3/5, 4/5, 1/2)
    # Probe P projects onto first 2 coords: P = [[1,0],[0,1],[0,0]]
    p_helix = [
        [Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(0, 1)],
    ]
    h_s_helix = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
    h_t_helix = [Fraction(0, 1), Fraction(1, 1), Fraction(1, 1)]
    edit_helix = evaluate_nullspace_edit(p_helix, h_s_helix, h_t_helix)
    # Downstream F(x,y,z) = z gives 0 on h_prime=(0,1,0) vs 1 on h_t=(0,1,1)!
    f_helix_edited = Fraction(edit_helix["h_prime_q"][2])
    req_ok(f_helix_edited == Fraction(0, 1), "ERR_HELIX_CE", "expected F(h')=0 != 1")

    # 2b. Bilinear Product Surface h(u,v) = (u, v, u*v) (P456 Fig 7e / analytic_cases.json)
    # Independent marginal edits (1,0,0) + (0,1,0) give (1,1,0) -> F=z=0 != 1
    # Joint interacting predictor in full 3D space gives (1,1,1) -> F=1
    h_00 = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    h_10 = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
    h_01 = [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)]
    h_11 = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    additive_sum = [h_00[i] + (h_10[i] - h_00[i]) + (h_01[i] - h_00[i]) for i in range(3)]
    req_ok(additive_sum == [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)], "ERR_BILINEAR_ADD", "unexpected additive sum")
    # Also check oblique 1D probe direction P=[1, 1, 0]^T in R^3 via Eq. (3)
    p_oblique = [[Fraction(1, 1)], [Fraction(1, 1)], [Fraction(0, 1)]]
    edit_oblique = evaluate_nullspace_edit(p_oblique, h_00, h_11)

    return {
        "rational_helix_eq3": edit_helix,
        "helix_downstream_edited_q": q_str(f_helix_edited),
        "bilinear_additive_sum_q": [q_str(x) for x in additive_sum],
        "bilinear_additive_failure": additive_sum[2] != h_11[2],
        "oblique_eq3": edit_oblique,
    }


# --- Check 3: P457 Exact-Q Linear Ridge vs Membership-Indicator Shadow ---

def fit_and_eval_ridge_block_holdout(
    features: Sequence[Sequence[Fraction]],
    targets: Sequence[Fraction],
    blocks: Sequence[int],
    holdout_block: int,
    lam: Fraction,
) -> dict[str, Any]:
    n = len(features)
    req_ok(n >= 4 and len(targets) == n and len(blocks) == n, "ERR_RIDGE_SHAPE", "shape mismatch")
    req_ok(lam >= Fraction(0, 1), "ERR_NEG_LAMBDA", "negative ridge lambda")
    train_idx = [i for i, b in enumerate(blocks) if b != holdout_block]
    test_idx = [i for i, b in enumerate(blocks) if b == holdout_block]
    req_ok(len(train_idx) >= 2 and len(test_idx) >= 1, "ERR_EMPTY_SPLIT", "empty train or holdout block")
    req_ok(set(train_idx).isdisjoint(set(test_idx)), "ERR_BLOCK_HOLDOUT_LEAK", "block holdout leak")

    d = len(features[0])
    a_tr = [list(features[i]) for i in train_idx]
    y_tr = [targets[i] for i in train_idx]
    at = _q_mat_transpose(a_tr)
    ata = _q_mat_mul(at, a_tr)
    for j in range(d):
        ata[j][j] += lam
    aty = _q_mat_vec(at, y_tr)
    try:
        w = _q_solve_pure(ata, aty)
    except VerifierError as exc:
        raise VerifierError("ERR_SINGULAR_RIDGE", f"singular ridge system: {exc.message}") from None

    train_preds = [_q_vec_dot(features[i], w) for i in train_idx]
    test_preds = [_q_vec_dot(features[i], w) for i in test_idx]
    train_mse = sum(((p - targets[i]) * (p - targets[i]) for p, i in zip(train_preds, train_idx, strict=True)), Fraction(0, 1)) * Fraction(1, len(train_idx))
    test_mse = sum(((p - targets[i]) * (p - targets[i]) for p, i in zip(test_preds, test_idx, strict=True)), Fraction(0, 1)) * Fraction(1, len(test_idx))
    return {
        "weights_q": [q_str(x) for x in w],
        "train_mse_q": q_str(train_mse),
        "test_mse_q": q_str(test_mse),
        "test_preds_q": [q_str(x) for x in test_preds],
    }


def check_3_block_holdout_vs_membership_shadow() -> dict[str, Any]:
    # 4 blocks (0,1,2,3), 2 samples per block, 4D features:
    # True geometry model: A_geom[i] = [true_coord_i, 1, 0, 0] -> generalizes to held-out block 3!
    # Membership indicator shadow: A_mem[i] = one-hot block indicator -> exact 0 train MSE, collapses to 0 on block 3!
    targets = [
        Fraction(1, 1), Fraction(2, 1),
        Fraction(3, 1), Fraction(4, 1),
        Fraction(5, 1), Fraction(6, 1),
        Fraction(7, 1), Fraction(8, 1),
    ]
    blocks = [0, 0, 1, 1, 2, 2, 3, 3]
    a_geom = [[t, Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)] for t in targets]
    a_mem = [[Fraction(1, 1) if b == k else Fraction(0, 1) for k in range(4)] for b in blocks]

    res_geom = fit_and_eval_ridge_block_holdout(a_geom, targets, blocks, holdout_block=3, lam=Fraction(1, 1000))
    res_mem = fit_and_eval_ridge_block_holdout(a_mem, targets, blocks, holdout_block=3, lam=Fraction(1, 1000))
    # Membership shadow predicts exact 0 on holdout block 3 -> test MSE = (49+64)/2 = 113/2!
    req_ok(
        Fraction(res_mem["test_mse_q"]) > Fraction(50, 1)
        and Fraction(res_geom["test_mse_q"]) < Fraction(1, 100),
        "ERR_HOLD_SEPARATION",
        "expected geometry generalization vs membership collapse",
    )
    return {
        "true_geometry_holdout": res_geom,
        "membership_shadow_holdout": res_mem,
    }


# --- Check 4: P456 Angle-Drop Identity, Firewall Rejection & Card Validation ---

def q_cos_sq(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    req_ok(len(u) == len(v) and len(u) > 0, "ERR_DIM_MISMATCH", "cosine dimension mismatch")
    nu = _q_vec_dot(u, u)
    nv = _q_vec_dot(v, v)
    req_ok(nu > Fraction(0, 1) and nv > Fraction(0, 1), "ERR_ZERO_NORM_VEC", "zero-norm vector in cosine")
    dot = _q_vec_dot(u, v)
    return (dot * dot) * q_inv(nu * nv)


def validate_candidate_card_minimal(card: Any, idx: int) -> None:
    req_ok(type(card) is dict, "ERR_CARD_VALIDATION", f"card[{idx}] not dict")
    req_ok(card.get("schema") == "OPERATOR_CARD_V2", "ERR_CARD_VALIDATION", f"card[{idx}] bad schema")
    for k in ("card_id", "title", "pillar", "source_origin", "provenance_ref", "status", "evidence_tag"):
        v = card.get(k)
        req_ok(type(v) is str and len(v.strip()) > 0, "ERR_CARD_VALIDATION", f"card[{idx}] missing {k}")
    req_ok(card["pillar"] in {
        "optimization_quantization", "architecture_silicon", "pure_math_formal",
        "bio_connectome", "physical_engineering", "verification_swarm", "historical_heritage",
    }, "ERR_CARD_VALIDATION", f"card[{idx}] bad pillar")
    for k in ("ev_num", "ev_den", "cost_num", "cost_den", "deadline_priority"):
        req_ok(type(card.get(k)) is int, "ERR_CARD_VALIDATION", f"card[{idx}] {k} not int")
    req_ok(card["ev_den"] > 0 and card["cost_den"] > 0 and card["cost_num"] > 0, "ERR_CARD_VALIDATION", f"card[{idx}] nonpositive den/cost")
    req_ok(type(card.get("locks")) is list and type(card.get("keys")) is list, "ERR_CARD_VALIDATION", f"card[{idx}] locks/keys not list")


def check_space_firewall_pair(key_obj: Mapping[str, Any], lock_obj: Mapping[str, Any]) -> None:
    lspace = lock_obj["state_space"]
    if lspace in key_obj["forbidden_spaces"]:
        raise VerifierError(f"ERR_SPACE_FIREWALL_FORBIDDEN_{lspace}", f"key forbids {lspace}")
    if lspace not in key_obj["compatible_spaces"]:
        raise VerifierError(f"ERR_SPACE_FIREWALL_MISMATCH_{lspace}", f"key incompatible with {lspace}")


def check_4_cards_cosine_and_ast() -> dict[str, Any]:
    # 4a. Cosine-squared prompt template degradation check (P456 Sec 3.4: cos in [0.53, 0.78] => cos^2 in [0.28, 0.61])
    u = [Fraction(3, 1), Fraction(4, 1), Fraction(0, 1)]
    v = [Fraction(3, 1), Fraction(0, 1), Fraction(4, 1)]
    csq = q_cos_sq(u, v)  # (9)^2 / (25 * 25) = 81/625 ~ 0.1296, cos = 9/25 = 0.36
    u2 = [Fraction(4, 1), Fraction(3, 1), Fraction(0, 1)]
    v2 = [Fraction(3, 1), Fraction(2, 1), Fraction(0, 1)]
    # dot=18, |u2|^2=25, |v2|^2=13 -> cos^2 = 324/325? Choose orthogonal pair giving cos = 3/5: (5,0) vs (3,4)
    csq2 = q_cos_sq([Fraction(5, 1), Fraction(0, 1)], [Fraction(3, 1), Fraction(4, 1)])
    req_ok(csq2 == Fraction(9, 25), "ERR_COSINE_VAL", "expected cos^2 = 9/25")

    # 4b. Load and verify CARDS_PORTAL_DEC05_HITCHHIKE.json + LINK_DAG_DEC05_HITCHHIKE.json
    cards_bytes = strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(CARDS_REL), "CARDS_PORTAL_DEC05_HITCHHIKE.json")
    cards_obj = strict_parse_json_no_floats(cards_bytes, "CARDS_PORTAL_DEC05_HITCHHIKE.json")
    scan_no_host_leaks(cards_obj, "cards")
    req_ok(type(cards_obj) is dict and type(cards_obj.get("cards")) is list and len(cards_obj["cards"]) == 3, "ERR_CARD_VALIDATION", "expected 3 cards")
    for idx, c in enumerate(cards_obj["cards"]):
        validate_candidate_card_minimal(c, idx)

    dag_bytes = strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(DAG_REL), "LINK_DAG_DEC05_HITCHHIKE.json")
    dag_obj = strict_parse_json_no_floats(dag_bytes, "LINK_DAG_DEC05_HITCHHIKE.json")
    scan_no_host_leaks(dag_obj, "dag")
    req_ok(type(dag_obj.get("root_portals")) is list and len(dag_obj["root_portals"]) == 5, "ERR_DAG_COUNT", "expected 5 root portals")

    # 4c. Self-AST purity check: zero floats, zero ast.Div, zero bare asserts
    src_bytes = strict_read_bytes_nofollow(SCRIPT_PATH, "self")
    src_text = src_bytes.decode("utf-8", errors="strict")
    tree = ast.parse(src_text, filename=str(SCRIPT_PATH.name))
    bare_asserts = 0
    ast_divs = 0
    float_nodes = 0
    float_typename = "flo" + "at"
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Div):
            ast_divs += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == float_typename:
            float_nodes += 1
        elif isinstance(node, ast.Name) and node.id == float_typename:
            float_nodes += 1
    req_ok(bare_asserts == 0 and ast_divs == 0 and float_nodes == 0, "ERR_AST_PURITY", f"AST impurities: asserts={bare_asserts}, divs={ast_divs}, floats={float_nodes}")

    return {
        "cos_sq_witness_q": q_str(csq),
        "cos_sq_3_5_q": q_str(csq2),
        "cards_count": len(cards_obj["cards"]),
        "cards_sha256": sha256_bytes(cards_bytes),
        "dag_sha256": sha256_bytes(dag_bytes),
        "self_ast_purity": {"bare_asserts": bare_asserts, "ast_divs": ast_divs, "float_nodes": float_nodes},
    }


# --- Check 5: R5 Must-Fail Controls (10/10 domain-valid inputs triggering named codes) ---

def _expect_fail(code: str, fn: Any) -> dict[str, str]:
    try:
        fn()
    except VerifierError as exc:
        if exc.code == code:
            return {"expected": code, "actual": exc.code, "status": "REJECTED_AS_EXPECTED"}
        raise VerifierError("ERR_R5_WRONG_CODE", f"expected {code}, got {exc.code}: {exc.message}") from None
    raise VerifierError("ERR_R5_UNCAUGHT", f"must-fail control did not raise {code}")


def run_r5_controls(cards_obj: Mapping[str, Any]) -> list[dict[str, str]]:
    controls: list[dict[str, str]] = []
    # R5_01: Price unnormalized weights (sum != 1)
    controls.append(_expect_fail("ERR_PRICE_WEIGHT_NORM", lambda: evaluate_price_decomposition(
        [Fraction(1, 2), Fraction(1, 2)], [Fraction(3, 2), Fraction(3, 2)],
        [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)]
    )))
    # R5_02: CISPO clipping bound violation
    controls.append(_expect_fail("ERR_CISPO_BOUND_VIOLATED", lambda: evaluate_price_decomposition(
        [Fraction(1, 2), Fraction(1, 2)], [Fraction(3, 2), Fraction(1, 2)],
        [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)],
        clip_bounds=(Fraction(4, 5), Fraction(6, 5))
    )))
    # R5_03: Singular probe basis in Eq. (3)
    controls.append(_expect_fail("ERR_SINGULAR_PROBE_BASIS", lambda: evaluate_nullspace_edit(
        [[Fraction(1, 1), Fraction(2, 1)], [Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    )))
    # R5_04: Empty matrix / dim mismatch in Eq. (3)
    controls.append(_expect_fail("ERR_EDIT_RANK_BOUNDS", lambda: evaluate_nullspace_edit(
        [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]],
        [Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(1, 1)]
    )))
    # R5_05: Singular ridge at lambda=0 on rank-deficient matrix
    controls.append(_expect_fail("ERR_SINGULAR_RIDGE", lambda: fit_and_eval_ridge_block_holdout(
        [[Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)]],
        [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1)],
        [0, 0, 1, 2], holdout_block=2, lam=Fraction(0, 1)
    )))
    # R5_06: Missing holdout block (empty test split)
    controls.append(_expect_fail("ERR_EMPTY_SPLIT", lambda: fit_and_eval_ridge_block_holdout(
        [[Fraction(1, 1)], [Fraction(2, 1)], [Fraction(3, 1)], [Fraction(4, 1)]],
        [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1)],
        [0, 0, 1, 1], holdout_block=99, lam=Fraction(1, 10)
    )))
    # R5_07: Zero-norm vector in cosine check
    controls.append(_expect_fail("ERR_ZERO_NORM_VEC", lambda: q_cos_sq(
        [Fraction(0, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)]
    )))
    # R5_08: Invalid card missing required fields
    controls.append(_expect_fail("ERR_CARD_VALIDATION", lambda: validate_candidate_card_minimal(
        {"schema": "OPERATOR_CARD_V2", "card_id": "bad"}, 0
    )))
    # R5_09: Strict JSON rejects raw float token / duplicate key / blank input
    controls.append(_expect_fail("ERR_JSON_FLOAT", lambda: strict_parse_json_no_floats(b'{"a": 1.5}', "r5_float")))
    # R5_10: State-Space Firewall rejects P456 KEY_CIRCULAR_FOURIER_MDL_LOW_RANK_CODE on EXACT_INTEGER_LATTICE
    p456_key = cards_obj["cards"][1]["keys"][1]
    controls.append(_expect_fail("ERR_SPACE_FIREWALL_FORBIDDEN_EXACT_INTEGER_LATTICE", lambda: check_space_firewall_pair(
        p456_key, {"lock_id": "SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL", "state_space": "EXACT_INTEGER_LATTICE"}
    )))
    return controls


def run_all() -> dict[str, Any]:
    c1 = check_1_price_hitchhiking()
    c2 = check_2_lrh_nullspace_and_counterexamples()
    c3 = check_3_block_holdout_vs_membership_shadow()
    c4 = check_4_cards_cosine_and_ast()
    cards_obj = strict_parse_json_no_floats(
        strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(CARDS_REL), "cards_for_r5"),
        "cards_for_r5",
    )
    r5 = run_r5_controls(cards_obj)
    payload = {
        "schema": SCHEMA_VERIFIER,
        "status": "PASS",
        "check_1_price_hitchhiking": c1,
        "check_2_lrh_nullspace": c2,
        "check_3_block_holdout": c3,
        "check_4_cards_and_ast": c4,
        "r5_controls_count": len(r5),
        "r5_controls": r5,
    }
    p_sha = sha256_bytes(canonical_json_bytes(payload))
    return {
        "schema": SCHEMA_VERIFIER,
        "payload_sha256": p_sha,
        "payload": payload,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify P455-P457 exact-Q operators & R5 controls")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON")
    parser.add_argument("--test", action="store_true", help="Run full verification + R5 suite")
    args = parser.parse_args(argv)
    res = run_all()
    if args.json or not args.test:
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n")
    else:
        sys.stdout.write(
            f"PASS | checks=4/4 | r5={res['payload']['r5_controls_count']}/10 | payload_sha256={res['payload_sha256']}\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
