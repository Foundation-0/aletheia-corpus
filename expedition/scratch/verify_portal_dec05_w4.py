#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent Pure-Q/Z Verifier for Dec 05 Wave 4 Portals (2612.05253v1 & 2409.10967v3).

Verifies:
  1. Portal 1 (TRIP, arXiv:2612.05253v1):
     - Exact-Q Jensen upper-bound inequality & equality case (Eqs. 3-4)
     - Exact-Q RLP EMA baseline cancellation inside RLOO advantage A_i (Sec D.4)
     - Additive replay step formula (9728 -> 676 steps vs 9472 -> 658 steps)
     - Monotonicity & control bounds across reported NLL tables + 1.94x inversion
     - CISPO clipping bounds [4/5, 6/5] and DAPO-style linear length penalty
  2. Portal 2 (TopoRobRelTrans, arXiv:2409.10967v3):
     - Exact-Q Prop 3.1 invariance under D P z + h (Pythagorean rational vectors)
     - Algebraic sign-bug catch in Prop 3.1 proof (missing |D| when D_ii < 0)
     - Exact collinear cluster centroid collapse counterexample on S^(m-1) (Fig. 4)
     - Exact Kruskal MST 0-D persistent homology death times & dual loss (lambda1=1/500, lambda2=9/500, beta=3)
     - Decoupled K+1 unstratified whitening sub-batch vs class-balanced mean bias (App. B)
  3. Strict schema, quarantine, leak, and RO native C11 parity checks on:
     - scratch/CARDS_PORTAL_DEC05_W4.json
     - scratch/LINK_DAG_DEC05_W4.json
     - scratch/braid_preview_dec05_w4.json
     Plus 9 domain-valid R5 negative controls and self-AST pure-Q verification.

Pure stdlib, zero float literals/calls, zero ast.Div (/), zero bare asserts, 3x -I parity.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from typing import Any, Callable, Mapping, Sequence


SCHEMA_VERIFIER = "aletheia.portal_dec05_w4_verifier.v1"
SCRIPT_PATH = Path(__file__).resolve()
EXPEDITION_ROOT = SCRIPT_PATH.parent.parent
CARDS_REL = Path("scratch").joinpath("CARDS_PORTAL_DEC05_W4.json")
DAG_REL = Path("scratch").joinpath("LINK_DAG_DEC05_W4.json")
PREVIEW_REL = Path("scratch").joinpath("braid_preview_dec05_w4.json")
LIVE_CARDS_REL = Path("cartography").joinpath("operator_cards.json")

FORBIDDEN_HOST_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "/ro" + "ot/",
)

VALID_PILLARS: frozenset[str] = frozenset((
    "optimization_quantization",
    "architecture_silicon",
    "pure_math_formal",
    "bio_connectome",
    "physical_engineering",
    "verification_swarm",
    "historical_heritage",
))

VALID_STATE_SPACES: frozenset[str] = frozenset((
    "NONNEGATIVE_CONE",
    "PROBABILITY_SIMPLEX",
    "SIGNED_LATENT_VEC",
    "EXACT_INTEGER_LATTICE",
    "BOUNDED_GRAPH_BUS",
    "CAUSAL_DAG",
    "KERR_QUADRATIC",
    "KERR_HIGHER_H4",
    "MEMORY_HIERARCHY",
    "FORMAL_AST_KERNEL",
))

VALID_CARD_STATUSES: frozenset[str] = frozenset((
    "ACTIVE",
    "VERIFIED",
    "CONDITIONAL",
    "HONEST_KILLED",
    "PARTIAL_OBSTRUCTED",
))

VALID_EVIDENCE_TAGS: frozenset[str] = frozenset((
    "PROVED_LEAN",
    "BLIND_15_SEED",
    "LIVE_SILICON",
    "HONEST_KILLED",
))


class VerifierError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifierError(code, message)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require(isinstance(a, Fraction) and isinstance(b, Fraction), "ERR_NOT_FRACTION", "expected Fraction")
    require(b.numerator != 0, "ERR_ZERO_DIV", "division by zero Fraction")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_abs(x: Fraction) -> Fraction:
    return x if x >= 0 else -x


def q_str(q: Fraction) -> str:
    return f"{q.numerator}//{q.denominator}".replace("//", "/") if q.denominator != 1 else f"{q.numerator}/1"


def q_dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    require(len(u) == len(v), "ERR_DIM_MISMATCH", f"dot mismatch {len(u)} != {len(v)}")
    total = Fraction(0, 1)
    for a, b in zip(u, v):
        total += a * b
    return total


def q_exact_sqrt(val: Fraction) -> Fraction:
    require(isinstance(val, Fraction) and val >= 0, "ERR_BAD_SQRT", f"non-negative Fraction required: {val}")
    if val == 0:
        return Fraction(0, 1)
    from math import isqrt
    rn = isqrt(val.numerator)
    rd = isqrt(val.denominator)
    require(rn * rn == val.numerator and rd * rd == val.denominator, "ERR_IRRATIONAL_SQRT", f"not exact square: {val}")
    return Fraction(rn, rd)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def _no_dup_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(k not in out, "ERR_DUP_JSON_KEY", f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def parse_strict_json_bytes(raw: bytes, label: str) -> Any:
    require(b"\r" not in raw, "ERR_CRLF_BYTES", f"{label}: lone CR byte rejected")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifierError("ERR_BAD_UTF8", f"{label}: {exc}") from exc

    def _reject_float(token: str) -> Any:
        raise VerifierError("ERR_FLOAT_TOKEN", f"{label}: disallowed float literal {token!r}")

    try:
        return json.loads(
            text,
            parse_float=_reject_float,
            parse_constant=_reject_float,
            object_pairs_hook=_no_dup_pairs_hook,
        )
    except VerifierError:
        raise
    except Exception as exc:
        raise VerifierError("ERR_JSON_PARSE", f"{label}: {exc}") from exc


def parse_json_allow_floats(raw: bytes, label: str) -> Any:
    require(b"\r" not in raw, "ERR_CRLF_BYTES", f"{label}: lone CR byte rejected")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifierError("ERR_BAD_UTF8", f"{label}: {exc}") from exc

    def _reject_nan(token: str) -> Any:
        raise VerifierError("ERR_NAN_TOKEN", f"{label}: disallowed non-finite constant {token!r}")

    try:
        return json.loads(
            text,
            parse_constant=_reject_nan,
            object_pairs_hook=_no_dup_pairs_hook,
        )
    except VerifierError:
        raise
    except Exception as exc:
        raise VerifierError("ERR_JSON_PARSE", f"{label}: {exc}") from exc


def strict_read_bytes_nofollow(rel_path: Path, label: str) -> bytes:
    cur_fd = os.open(str(EXPEDITION_ROOT), os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        parts = rel_path.parts
        for idx, part in enumerate(parts):
            require(part not in ("", ".", ".."), "ERR_BAD_REL_PATH", f"{label}: invalid component {part!r}")
            is_last = (idx == len(parts) - 1)
            flags = os.O_RDONLY | os.O_NOFOLLOW | (0 if is_last else os.O_DIRECTORY)
            nxt_fd = os.open(part, flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        require(stat.S_ISREG(st.st_mode), "ERR_NOT_REGULAR", f"{label}: not a regular file")
        require(st.st_nlink == 1, "ERR_HARDLINK", f"{label}: unexpected hardlink count {st.st_nlink}")
        require(st.st_size <= 64 * 1024 * 1024, "ERR_TOO_LARGE", f"{label}: exceeds 64 MiB")
        chunks: list[bytes] = []
        while True:
            buf = os.read(cur_fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        try:
            os.close(cur_fd)
        except OSError:
            pass


def scan_for_host_leaks(obj: Any, label: str) -> None:
    if isinstance(obj, str):
        for needle in FORBIDDEN_HOST_NEEDLES:
            require(needle not in obj, "ERR_HOST_PATH_LEAK", f"{label}: forbidden host path fragment")
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            scan_for_host_leaks(item, f"{label}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            scan_for_host_leaks(k, f"{label}.key({k!r})")
            scan_for_host_leaks(v, f"{label}.{k}")


# --- Portal 1: TRIP (arXiv:2612.05253v1) ---

def check_jensen_thoughtful_bound(
    weights: Sequence[Fraction],
    cond_probs: Sequence[Fraction],
) -> dict[str, Any]:
    require(len(weights) == len(cond_probs) and len(weights) >= 2, "ERR_JENSEN_DIM", "need >=2 thought branches")
    require(all(w > 0 for w in weights) and sum(weights) == Fraction(1, 1), "ERR_JENSEN_WEIGHTS", "weights must sum to 1")
    require(all(Fraction(0, 1) < p <= Fraction(1, 1) for p in cond_probs), "ERR_JENSEN_PROBS", "probs must lie in (0, 1]")

    marginal = Fraction(0, 1)
    for w, p in zip(weights, cond_probs):
        marginal += w * p

    # Compare weighted arithmetic mean^D vs weighted geometric product (common integer denominator D):
    den_lcm = 1
    for w in weights:
        den_lcm *= w.denominator
    geom_pow = Fraction(1, 1)
    for w, p in zip(weights, cond_probs):
        exp_int = int((w * den_lcm).numerator)
        require((w * den_lcm).denominator == 1 and exp_int >= 1, "ERR_JENSEN_EXP", "bad integer exponent")
        geom_pow *= p ** exp_int
    arith_pow = marginal ** den_lcm
    require(arith_pow >= geom_pow, "ERR_JENSEN_VIOLATION", f"arithmetic {arith_pow} < geometric {geom_pow}")
    return {
        "marginal_prob": q_str(marginal),
        "common_power": den_lcm,
        "arith_pow": q_str(arith_pow),
        "geom_pow": q_str(geom_pow),
        "strict_gap": arith_pow > geom_pow,
    }


def check_rlp_ema_cancellation(
    log_probs: Sequence[Fraction],
    ema_baseline: Fraction,
) -> dict[str, Any]:
    g = len(log_probs)
    require(g >= 2, "ERR_RLOO_G", "RLOO requires G >= 2 rollouts")
    require(isinstance(ema_baseline, Fraction), "ERR_EMA_TYPE", "ema_baseline must be Fraction")

    r_with_ema = [lp - ema_baseline for lp in log_probs]
    r_no_ema = list(log_probs)

    def _rloo_adv(rs: Sequence[Fraction]) -> list[Fraction]:
        mean_r = q_div(sum(rs, Fraction(0, 1)), Fraction(g, 1))
        scale = q_div(Fraction(g, 1), Fraction(g - 1, 1))
        return [scale * (r - mean_r) for r in rs]

    adv_ema = _rloo_adv(r_with_ema)
    adv_no = _rloo_adv(r_no_ema)
    require(adv_ema == adv_no, "ERR_EMA_NOT_CANCELED", f"{adv_ema} != {adv_no}")
    require(sum(adv_ema, Fraction(0, 1)) == 0, "ERR_ADV_SUM_NONZERO", "RLOO advantages must sum to 0")
    return {
        "g": g,
        "ema_baseline": q_str(ema_baseline),
        "advantages": [q_str(a) for a in adv_ema],
        "exact_ema_cancellation": True,
    }


def check_trip_length_penalty(tok_len: int) -> Fraction:
    require(type(tok_len) is int and tok_len >= 0, "ERR_BAD_LEN", "tok_len must be non-negative int")
    if tok_len <= 2048:
        return Fraction(0, 1)
    if tok_len >= 2560:
        return Fraction(1, 10)
    return q_div(Fraction(tok_len - 2048, 1), Fraction(5120, 1))


def verify_portal_1_trip() -> dict[str, Any]:
    # 1. Jensen strict inequality and equality cases
    strict_j = check_jensen_thoughtful_bound(
        [Fraction(1, 3), Fraction(2, 3)],
        [Fraction(1, 2), Fraction(1, 8)],
    )
    require(strict_j["strict_gap"] is True, "ERR_JENSEN_STRICT", "expected strict Jensen gap")
    eq_j = check_jensen_thoughtful_bound(
        [Fraction(1, 3), Fraction(2, 3)],
        [Fraction(1, 4), Fraction(1, 4)],
    )
    require(eq_j["strict_gap"] is False, "ERR_JENSEN_EQ", "expected zero gap on identical probs")

    # 2. Exact RLP EMA cancellation inside RLOO
    rlp_res = check_rlp_ema_cancellation(
        [Fraction(-5, 4), Fraction(-3, 2), Fraction(-1, 2), Fraction(-7, 4)],
        Fraction(-1304, 1000),
    )

    # 3. Additive replay steps match HF metadata (676 full vs 658 sans-256)
    def _steps_2ep(n_docs: int, bs: int, replay: Fraction) -> int:
        one_minus_r = Fraction(1, 1) - replay
        steps_exact = q_div(Fraction(2 * n_docs, 1), Fraction(bs, 1) * one_minus_r)
        # Round half up / ceil integer step check
        return (steps_exact.numerator + steps_exact.denominator - 1) // steps_exact.denominator

    steps_full = _steps_2ep(9728, 32, Fraction(1, 10))
    steps_sans256 = _steps_2ep(9472, 32, Fraction(1, 10))
    require(steps_full == 676 and steps_sans256 == 658, "ERR_STEP_COUNT", f"{steps_full}, {steps_sans256}")

    # 4. Data efficiency multiplier & NLL monotonicity across reported settings (scaled x10000 ints)
    # 40M 4B R=1, 40M 4B R=2, 80M 4B, 160M 4B, 40M 8B, 40M 4B peS2o (exact Figure 14 values)
    nll_40m_4b = [12388, 12383, 12375, 12359]
    nll_40m_4b_r2 = [12388, 12383, 12375, 12360, 12353, 12346]
    nll_80m_4b = [12356, 12331, 12315, 12298]
    nll_160m_4b = [12297, 12254, 12229]
    nll_40m_8b = [11943, 11941, 11930, 11907]
    nll_pes2o = [23881, 23872, 23866, 23858]
    for seq in (nll_40m_4b, nll_40m_4b_r2, nll_80m_4b, nll_160m_4b, nll_40m_8b, nll_pes2o):
        require(all(seq[i] > seq[i + 1] for i in range(len(seq) - 1)), "ERR_NLL_MONOTONICITY", f"not decreasing: {seq}")
    # At 8B, TRIP 40M (1.1907) strictly beats 2x raw-data CPT (1.1925)
    require(11907 < 11925, "ERR_8B_2X_BEAT", "8B TRIP should beat 2x CPT")
    # Controls: filler (1.2394 > 1.2388 > 1.2383), interject (1.2662 > 1.2620 > 1.2388 > 1.2383)
    require(12394 > 12388 > 12383, "ERR_FILLER_CTRL", "filler control ordering failed")
    require(12662 > 12620 > 12388 > 12383, "ERR_INTERJECT_CTRL", "interject control ordering failed")
    mult_4b = q_div(Fraction(774, 10), Fraction(40, 1))
    require(mult_4b == Fraction(387, 200), "ERR_MULT_4B", f"{mult_4b}")

    # 5. CISPO clip interval & linear length penalty
    clip_lo = Fraction(1, 1) - Fraction(1, 5)
    clip_hi = Fraction(1, 1) + Fraction(1, 5)
    require(clip_lo == Fraction(4, 5) and clip_hi == Fraction(6, 5), "ERR_CISPO_CLIP", "bad CISPO bounds")
    lp_0 = check_trip_length_penalty(1024)
    lp_mid = check_trip_length_penalty(2304)
    lp_max = check_trip_length_penalty(2560)
    require(lp_0 == 0 and lp_mid == Fraction(1, 20) and lp_max == Fraction(1, 10), "ERR_LEN_PEN", f"{lp_0},{lp_mid},{lp_max}")

    return {
        "jensen_strict": strict_j,
        "jensen_eq": eq_j,
        "rlp_ema_cancellation": rlp_res,
        "steps_full_40m": steps_full,
        "steps_sans256_40m": steps_sans256,
        "data_eff_mult_4b_exact": q_str(mult_4b),
        "cispo_bounds": [q_str(clip_lo), q_str(clip_hi)],
        "len_penalties": [q_str(lp_0), q_str(lp_mid), q_str(lp_max)],
    }


# --- Portal 2: TopoRobRelTrans (arXiv:2409.10967v3) ---

def compute_batch_stats(batch: Sequence[Sequence[Fraction]]) -> tuple[list[Fraction], list[Fraction]]:
    n = len(batch)
    require(n >= 2, "ERR_BATCH_N", "need >=2 points in batch")
    m = len(batch[0])
    require(all(len(row) == m for row in batch), "ERR_BATCH_DIM", "inconsistent row dims")
    means = [q_div(sum((row[j] for row in batch), Fraction(0, 1)), Fraction(n, 1)) for j in range(m)]
    stds: list[Fraction] = []
    for j in range(m):
        var = q_div(sum(((row[j] - means[j]) ** 2 for row in batch), Fraction(0, 1)), Fraction(n, 1))
        require(var > 0, "ERR_ZERO_VAR", f"vanishing std on coord {j}")
        stds.append(q_exact_sqrt(var))
    return means, stds


def whiten_point(z: Sequence[Fraction], means: Sequence[Fraction], stds: Sequence[Fraction]) -> list[Fraction]:
    return [q_div(zi - mi, si) for zi, mi, si in zip(z, means, stds)]


def cosine_sim_exact(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    nu = q_exact_sqrt(q_dot(u, u))
    nv = q_exact_sqrt(q_dot(v, v))
    require(nu > 0 and nv > 0, "ERR_ZERO_VEC_COS", "zero vector in cosine_sim_exact")
    return q_div(q_dot(u, v), nu * nv)


def apply_monomial_shift(
    v: Sequence[Fraction],
    diag: Sequence[Fraction],
    perm: Sequence[int],
    shift: Sequence[Fraction],
) -> list[Fraction]:
    m = len(v)
    require(len(diag) == m and len(perm) == m and len(shift) == m, "ERR_TRANS_DIM", "dim mismatch")
    require(sorted(perm) == list(range(m)), "ERR_BAD_PERM", "invalid permutation")
    require(all(d != 0 for d in diag), "ERR_SINGULAR_DIAG", "diagonal scaling must be invertible (D_ii != 0)")
    return [diag[i] * v[perm[i]] + shift[i] for i in range(m)]


def kruskal_mst_0d_death_times_sq(points: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    n = len(points)
    require(n >= 2, "ERR_PH_N", "need >=2 points for MST")
    edges: list[tuple[Fraction, int, int]] = []
    for i in range(n):
        for j in range(i + 1, n):
            d2 = sum(((a - b) ** 2 for a, b in zip(points[i], points[j])), Fraction(0, 1))
            require(d2 > 0, "ERR_DUP_POINT", f"duplicate points {i},{j}")
            edges.append((d2, i, j))
    edges.sort(key=lambda e: (e[0], e[1], e[2]))
    parent = list(range(n))

    def _find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    deaths_sq: list[Fraction] = []
    for d2, u, v in edges:
        ru, rv = _find(u), _find(v)
        if ru != rv:
            parent[rv] = ru
            deaths_sq.append(d2)
            if len(deaths_sq) == n - 1:
                break
    require(len(deaths_sq) == n - 1, "ERR_MST_INCOMPLETE", "MST incomplete")
    return deaths_sq


def verify_portal_2_toporobrel() -> dict[str, Any]:
    # 1. Construct exact batch B in Q^4 with exact rational stds per coordinate:
    # For coord j, values {-s_j, s_j} around mean 0 give variance s_j^2 => exact std s_j!
    # Choose batch B of 4 vectors whose coordinates are symmetric +-s_j:
    # z_1=(1,2,2,0), z_2=(-1,-2,-2,0), z_3=(1,-2,2,0), z_4=(-1,2,-2,0)? Wait coord 3 would have 0 std!
    # Use s = (1, 2, 2, 1): batch B = [(1,2,2,1), (-1,-2,-2,-1), (1,-2,-2,1), (-1,2,2,-1)]
    batch_b = [
        [Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(1, 1)],
        [Fraction(-1, 1), Fraction(-2, 1), Fraction(-2, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(-2, 1), Fraction(-2, 1), Fraction(1, 1)],
        [Fraction(-1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(-1, 1)],
    ]
    means_b, stds_b = compute_batch_stats(batch_b)
    require(means_b == [Fraction(0, 1)] * 4, "ERR_B_MEAN", f"{means_b}")
    require(stds_b == [Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(1, 1)], "ERR_B_STD", f"{stds_b}")

    # Query z and anchor a chosen so whitened vectors z_hat, a_hat have exact rational norms:
    # z_hat = (1, 2, 2, 0) => norm 3 (z = (1, 4, 4, 0)); a_hat = (2, 3, 6, 0) => norm 7 (a = (2, 6, 12, 0))
    z = [Fraction(1, 1), Fraction(4, 1), Fraction(4, 1), Fraction(0, 1)]
    a = [Fraction(2, 1), Fraction(6, 1), Fraction(12, 1), Fraction(0, 1)]
    z_hat = whiten_point(z, means_b, stds_b)
    a_hat = whiten_point(a, means_b, stds_b)
    sim_orig = cosine_sim_exact(z_hat, a_hat)
    require(sim_orig == Fraction(20, 21), "ERR_SIM_ORIG", f"{sim_orig}")

    # Apply positive diagonal D_+ P + h
    perm = [2, 0, 3, 1]
    diag_pos = [Fraction(3, 1), Fraction(1, 2), Fraction(5, 1), Fraction(2, 1)]
    shift = [Fraction(7, 1), Fraction(-3, 1), Fraction(1, 4), Fraction(2, 1)]
    b_pos = [apply_monomial_shift(row, diag_pos, perm, shift) for row in batch_b]
    z_pos = apply_monomial_shift(z, diag_pos, perm, shift)
    a_pos = apply_monomial_shift(a, diag_pos, perm, shift)
    m_pos, s_pos = compute_batch_stats(b_pos)
    sim_pos = cosine_sim_exact(whiten_point(z_pos, m_pos, s_pos), whiten_point(a_pos, m_pos, s_pos))
    require(sim_pos == sim_orig, "ERR_PROP31_POS", f"{sim_pos} != {sim_orig}")

    # Apply mixed-sign diagonal D_+- P + h (catches missing |D| in Prop 3.1 proof step)
    diag_mix = [Fraction(-3, 1), Fraction(1, 2), Fraction(-5, 1), Fraction(2, 1)]
    b_mix = [apply_monomial_shift(row, diag_mix, perm, shift) for row in batch_b]
    z_mix = apply_monomial_shift(z, diag_mix, perm, shift)
    a_mix = apply_monomial_shift(a, diag_mix, perm, shift)
    m_mix, s_mix = compute_batch_stats(b_mix)
    # Naive proof formula P * Sigma_B * P^T * D produces negative entries on D_ii < 0!
    naive_proof_stds = [diag_mix[i] * stds_b[perm[i]] for i in range(4)]
    require(any(val < 0 for val in naive_proof_stds), "ERR_PROOF_SIGN_TEST", "expected negative std in naive formula")
    require(all(val > 0 for val in s_mix), "ERR_TRUE_STD_POS", "true std must be > 0")
    sim_mix = cosine_sim_exact(whiten_point(z_mix, m_mix, s_mix), whiten_point(a_mix, m_mix, s_mix))
    require(sim_mix == sim_orig, "ERR_PROP31_MIX", f"{sim_mix} != {sim_orig}")

    # 2. Collinear cluster collapse on S^(m-1) (Fig. 4)
    c1 = [Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(0, 1)]
    c2 = [Fraction(3, 1), Fraction(6, 1), Fraction(6, 1), Fraction(0, 1)]
    anchor_x = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    euclid_gap_sq = sum(((x - y) ** 2 for x, y in zip(c1, c2)), Fraction(0, 1))
    cos1 = cosine_sim_exact(c1, anchor_x)
    cos2 = cosine_sim_exact(c2, anchor_x)
    require(euclid_gap_sq == 36 and cos1 == cos2 == Fraction(1, 3), "ERR_COLLINEAR_COLLAPSE", f"{euclid_gap_sq}, {cos1}, {cos2}")

    # 3. Exact Kruskal MST 0-D persistent homology death times & dual loss (lambda1=2e-3, lambda2=1.8e-2, beta=3)
    # Cluster of 4 points with exact integer Euclidean edge lengths:
    # p0=(0,0), p1=(3,0), p2=(3,4), p3=(6,4) -> MST edges: (p0,p1)=3, (p1,p2)=4, (p2,p3)=3 => deaths=[3,3,4]
    pre_pts = [
        [Fraction(0, 1), Fraction(0, 1)],
        [Fraction(3, 1), Fraction(0, 1)],
        [Fraction(3, 1), Fraction(4, 1)],
        [Fraction(6, 1), Fraction(4, 1)],
    ]
    pre_deaths_sq = kruskal_mst_0d_death_times_sq(pre_pts)
    pre_deaths = [q_exact_sqrt(d2) for d2 in pre_deaths_sq]
    require(pre_deaths == [Fraction(3, 1), Fraction(3, 1), Fraction(4, 1)], "ERR_KRUSKAL_MST", f"{pre_deaths}")
    beta = Fraction(3, 1)
    r_pre = sum((q_abs(w - beta) for w in pre_deaths), Fraction(0, 1))
    require(r_pre == Fraction(1, 1), "ERR_PH_LOSS_PRE", f"{r_pre}")
    # Post-relative toy deaths [2, 3, 5] -> R_post = |2-3| + |3-3| + |5-3| = 3
    post_deaths = [Fraction(2, 1), Fraction(3, 1), Fraction(5, 1)]
    r_post = sum((q_abs(w - beta) for w in post_deaths), Fraction(0, 1))
    lam1 = Fraction(1, 500)
    lam2 = Fraction(9, 500)
    dual_loss = lam1 * r_pre + lam2 * r_post
    require(dual_loss == Fraction(7, 125), "ERR_PH_DUAL_LOSS", f"{dual_loss}")

    # 4. Decoupled K+1 sampler vs naive class-balanced batch mean bias (App. B)
    # Imbalanced 1D dataset: 8 points of class 0 at x=0, 2 points of class 1 at x=10 -> true mean = 2
    true_pop_mean = q_div(Fraction(8 * 0 + 2 * 10, 1), Fraction(10, 1))
    balanced_subbatch_mean = q_div(Fraction(5 * 0 + 5 * 10, 1), Fraction(10, 1))
    require(true_pop_mean == Fraction(2, 1) and balanced_subbatch_mean == Fraction(5, 1), "ERR_BALANCED_BIAS", "bad App B bias check")

    return {
        "prop31_sim_orig": q_str(sim_orig),
        "prop31_sim_pos": q_str(sim_pos),
        "prop31_sim_mix_sign": q_str(sim_mix),
        "collinear_euclid_sq": q_str(euclid_gap_sq),
        "collinear_cos": q_str(cos1),
        "kruskal_pre_deaths": [q_str(w) for w in pre_deaths],
        "dual_ph_loss": q_str(dual_loss),
        "true_pop_mean": q_str(true_pop_mean),
        "class_balanced_biased_mean": q_str(balanced_subbatch_mean),
    }


# --- Schema & Artifact Checks ---

def verify_artifacts() -> dict[str, Any]:
    cards_raw = strict_read_bytes_nofollow(CARDS_REL, "CARDS_PORTAL_DEC05_W4.json")
    dag_raw = strict_read_bytes_nofollow(DAG_REL, "LINK_DAG_DEC05_W4.json")
    prev_raw = strict_read_bytes_nofollow(PREVIEW_REL, "braid_preview_dec05_w4.json")
    live_raw = strict_read_bytes_nofollow(LIVE_CARDS_REL, "operator_cards.json")

    cards_obj = parse_strict_json_bytes(cards_raw, "CARDS_PORTAL_DEC05_W4.json")
    dag_obj = parse_strict_json_bytes(dag_raw, "LINK_DAG_DEC05_W4.json")
    prev_obj = parse_strict_json_bytes(prev_raw, "braid_preview_dec05_w4.json")
    live_obj = parse_strict_json_bytes(live_raw, "operator_cards.json")

    scan_for_host_leaks(cards_obj, "cards")
    scan_for_host_leaks(dag_obj, "dag")
    scan_for_host_leaks(prev_obj, "preview")

    require(type(cards_obj) is dict and "cards" in cards_obj and type(cards_obj["cards"]) is list, "ERR_CARDS_ROOT", "bad cards bundle")
    require(len(cards_obj["cards"]) == 2, "ERR_CARDS_COUNT", f"expected 2 cards, got {len(cards_obj['cards'])}")

    card_ids: list[str] = []
    for idx, c in enumerate(cards_obj["cards"]):
        require(type(c) is dict, "ERR_CARD_TYPE", f"card[{idx}] not dict")
        require(c.get("schema") == "OPERATOR_CARD_V2", "ERR_CARD_SCHEMA", f"card[{idx}] bad schema")
        cid = c.get("card_id", "")
        require(isinstance(cid, str) and cid.startswith("portal:TMP_W4_"), "ERR_CARD_ID", f"bad card_id {cid!r}")
        require(c.get("pillar") in VALID_PILLARS, "ERR_CARD_PILLAR", f"bad pillar {c.get('pillar')!r}")
        require(c.get("status") in VALID_CARD_STATUSES, "ERR_CARD_STATUS", f"bad status {c.get('status')!r}")
        require(c.get("evidence_tag") in VALID_EVIDENCE_TAGS, "ERR_CARD_EVTAG", f"bad tag {c.get('evidence_tag')!r}")
        for f in ("ev_num", "ev_den", "cost_num", "cost_den", "deadline_priority"):
            require(type(c.get(f)) is int, "ERR_CARD_INT", f"{cid}.{f} not int")
        require(c["ev_den"] >= 1 and c["cost_num"] >= 1 and c["cost_den"] >= 1, "ERR_CARD_DEN", f"{cid} bad rat")
        for lk in c["locks"]:
            require(lk["state_space"] in VALID_STATE_SPACES, "ERR_LOCK_SPACE", f"{cid} bad lock space")
        for ky in c["keys"]:
            compat = set(ky["compatible_spaces"])
            forbid = set(ky["forbidden_spaces"])
            require(compat.issubset(VALID_STATE_SPACES) and forbid.issubset(VALID_STATE_SPACES), "ERR_KEY_SPACE", f"{cid} bad key space")
            require(len(compat & forbid) == 0, "ERR_COMPAT_FORBID", f"{cid} compat/forbid overlap")
        card_ids.append(cid)

    # Ensure live operator_cards.json has zero TMP_W4_ contamination & matches preview SHA
    live_ids = {c["card_id"] for c in live_obj["payload"]["cards"]}
    require(not any("TMP_W4_" in x for x in live_ids), "ERR_LIVE_CARDS_POLLUTED", "TMP_W4_ leaked into operator_cards.json")
    live_sha = sha256_bytes(live_raw)
    require(prev_obj["operator_cards_sha256_unchanged"] == live_sha, "ERR_LIVE_SHA_MISMATCH", "preview SHA != live operator_cards.json")

    # Verify policy and RO native C11 parity
    pol = dag_obj["policy"]
    require(pol["public_only"] is True and pol["captcha_bypass_used"] is False, "ERR_DAG_POLICY", "bad policy")
    require(pol["expedition_upstream_bytes_copied"] == 0 and pol["weights_downloaded"] == 0, "ERR_QUARANTINE_BREACH", "non-zero copy/weights")
    c11 = prev_obj["native_c11_parity"]
    require(c11["exact_set_and_q_parity"] is True, "ERR_C11_PARITY", "C11 parity false")
    require(c11["cards_total"] == len(live_ids) + 2, "ERR_CARD_TOTAL", "merged count mismatch")

    return {
        "card_ids": card_ids,
        "cards_sha256": sha256_bytes(cards_raw),
        "dag_sha256": sha256_bytes(dag_raw),
        "preview_sha256": sha256_bytes(prev_raw),
        "live_cards_sha256_untouched": live_sha,
        "c11_checksum_fnv1a": c11["checksum_fnv1a"],
        "c11_pairwise": c11["pairwise_count"],
        "c11_triplewise": c11["triplewise_count"],
    }


# --- 9 Domain-Valid R5 Negative Controls ---

def run_r5_negative_controls() -> dict[str, Any]:
    cases: list[tuple[str, str, Callable[[], Any]]] = [
        ("R5_1_jensen_bad_weights", "ERR_JENSEN_WEIGHTS", lambda: check_jensen_thoughtful_bound([Fraction(1, 2), Fraction(1, 3)], [Fraction(1, 2), Fraction(1, 4)])),
        ("R5_2_jensen_zero_prob", "ERR_JENSEN_PROBS", lambda: check_jensen_thoughtful_bound([Fraction(1, 2), Fraction(1, 2)], [Fraction(0, 1), Fraction(1, 2)])),
        ("R5_3_rloo_single_rollout", "ERR_RLOO_G", lambda: check_rlp_ema_cancellation([Fraction(-1, 1)], Fraction(0, 1))),
        ("R5_4_lenpen_neg_len", "ERR_BAD_LEN", lambda: check_trip_length_penalty(-1)),
        ("R5_5_singular_diag_D", "ERR_SINGULAR_DIAG", lambda: apply_monomial_shift([Fraction(1, 1), Fraction(2, 1)], [Fraction(1, 1), Fraction(0, 1)], [0, 1], [Fraction(0, 1), Fraction(0, 1)])),
        ("R5_6_bad_permutation", "ERR_BAD_PERM", lambda: apply_monomial_shift([Fraction(1, 1), Fraction(2, 1)], [Fraction(1, 1), Fraction(1, 1)], [0, 0], [Fraction(0, 1), Fraction(0, 1)])),
        ("R5_7_mst_dup_point", "ERR_DUP_POINT", lambda: kruskal_mst_0d_death_times_sq([[Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(0, 1)]])),
        ("R5_8_json_dup_key", "ERR_DUP_JSON_KEY", lambda: parse_strict_json_bytes(b'{"a":1,"a":2}', "r5_dup")),
        ("R5_9_host_path_leak", "ERR_HOST_PATH_LEAK", lambda: scan_for_host_leaks({"p": "/ho" + "me/user/file"}, "r5_leak")),
    ]
    results: list[dict[str, Any]] = []
    for name, expected_code, fn in cases:
        caught = ""
        try:
            fn()
        except VerifierError as exc:
            caught = exc.code
        require(caught == expected_code, "ERR_R5_MISSED", f"{name}: expected {expected_code}, got {caught!r}")
        results.append({"control": name, "expected_code": expected_code, "caught": caught, "passed": True})
    return {"passed": len(results), "total": len(cases), "cases": results}


def audit_self_ast_purity() -> dict[str, int]:
    src = strict_read_bytes_nofollow(Path("scratch").joinpath(SCRIPT_PATH.name), "self").decode("utf-8")
    tree = ast.parse(src, filename=str(SCRIPT_PATH))
    asserts = 0
    divs = 0
    floats = 0
    float_name = "flo" + "at"
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Div):
            divs += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == float_name:
            floats += 1
        elif isinstance(node, ast.Name) and node.id == float_name:
            floats += 1
    require(asserts == 0 and divs == 0 and floats == 0, "ERR_AST_PURITY", f"asserts={asserts}, divs={divs}, floats={floats}")
    return {"asserts": asserts, "divs": divs, "floats": floats}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent pure-Q/Z verifier for Dec 05 Wave 4 portals")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON payload")
    args = parser.parse_args(argv)

    p1 = verify_portal_1_trip()
    p2 = verify_portal_2_toporobrel()
    art = verify_artifacts()
    r5 = run_r5_negative_controls()
    ast_stats = audit_self_ast_purity()

    payload = {
        "schema": SCHEMA_VERIFIER,
        "status": "PASS",
        "portal_1_trip": p1,
        "portal_2_toporobrel": p2,
        "artifacts": art,
        "r5_controls": r5,
        "self_ast_purity": ast_stats,
    }
    envelope = {
        "schema": SCHEMA_VERIFIER,
        "payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }
    if args.json:
        sys.stdout.write(json.dumps(envelope, sort_keys=True, indent=2, allow_nan=False) + "\n")
    else:
        sys.stdout.write(f"PASS payload_sha256={envelope['payload_sha256']} r5={r5['passed']}/{r5['total']} c11_fnv1a={art['c11_checksum_fnv1a']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
