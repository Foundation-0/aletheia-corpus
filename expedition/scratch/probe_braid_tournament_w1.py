#!/usr/bin/env python3
"""
EXP-BRAID-TOURNAMENT-W1 — First Closed-Loop $0 Blind Tournament of braid_matcher.py's
Top 4 Newly Discovered Convergences & Dead-End Resurrections.

Governance:
- Pure Python 3 stdlib + fractions.Fraction ($0.00, CUDA_VISIBLE_DEVICES="", WEIGHTS=0, H4 zero-Claude)
- Zero bare `assert`s anywhere in the script (verified by self-AST audit in R5_14)
- Zero IEEE-754 floats and zero `ast.Div` inside all exact-Q oracle & verifier functions (verified in R5_14)
- 15 blind seeds (10..14, 20..24, 30..34) + disjoint calibration seed (99) + matched nulls
- 14 domain-valid R5 negative controls hitting real verifiers with named error codes
- 3x -I bit-exact parity (-I -B, -I -O -B, -I -B -W error)
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
import random
import stat
import statistics
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
PREREG_REL = Path("scratch/PREREG_BRAID_TOURNAMENT_W1.json")
S102_ANCHOR_REL = Path(
    "publish/aletheia-corpus/expedition/track-s102-drosophila-malecns-connectome/s102_malecns_anchor.json"
)
S102_ANCHOR_EXPECTED_SHA256 = "067638e0f8529df79e68e9869abcb26d4cde61f9648488310c1436432540e41c"

CAL_SEED = 99
BLIND_SEEDS: tuple[int, ...] = (10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 30, 31, 32, 33, 34)
MIN_BLIND_WINS = 12

# 127-bit signed fixed-point bounds: [-2^126, 2^126 - 1]
DETREDUCE_127B_MIN = -(1 << 126)
DETREDUCE_127B_MAX = (1 << 126) - 1
LIMB63_MASK = (1 << 63) - 1

FORBIDDEN_HOST_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "/ro" + "ot/",
)


class TournamentVerificationError(Exception):
    """Fail-closed named verification error (zero bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise TournamentVerificationError(code, message)


def fmt_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    return (
        json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n"
    ).encode("utf-8")


def canonical_pretty_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"


def _strict_int(val: Any, ctx: str) -> int:
    if type(val) is not int:
        raise TournamentVerificationError("ERR_TYPE_INT_REQUIRED", f"{ctx}: expected int, got {type(val).__name__}")
    return val


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if type(a) is dict:
        return set(a.keys()) == set(b.keys()) and all(_strict_json_eq(a[k], b[k]) for k in a)
    return a == b


def parse_strict_json_bytes(raw: bytes, ctx: str) -> Any:
    require_ok(b"\r" not in raw, "ERR_CRLF_FORBIDDEN", f"{ctx}: CRLF/CR bytes forbidden")
    text = raw.decode("utf-8", "strict")

    def _reject_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise TournamentVerificationError("ERR_DUPLICATE_JSON_KEY", f"{ctx}: duplicate key {k!r}")
            out[k] = v
        return out

    def _reject_nonfinite(tok: str) -> Any:
        raise TournamentVerificationError("ERR_NONFINITE_JSON", f"{ctx}: non-finite token {tok!r}")

    def _checked_float(s: str) -> float:
        val = float(s)
        if not math.isfinite(val):
            raise TournamentVerificationError("ERR_NONFINITE_JSON", f"{ctx}: float overflow {s!r}")
        if val == 0.0 and any(ch in "123456789" for ch in s.split("e")[0].split("E")[0]):
            raise TournamentVerificationError("ERR_FLOAT_UNDERFLOW", f"{ctx}: float underflow {s!r}")
        return val

    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup,
            parse_constant=_reject_nonfinite,
            parse_float=_checked_float,
        )
    except TournamentVerificationError:
        raise
    except Exception as exc:
        raise TournamentVerificationError("ERR_JSON_SYNTAX", f"{ctx}: {exc}") from exc


def strict_read_bytes_nofollow(path: Path, ctx: str) -> bytes:
    """Read regular file refusing symlinks with O_NOFOLLOW + fstat(S_ISREG)."""
    require_ok(not path.is_symlink(), "ERR_SYMLINK_REFUSED", f"{ctx}: symlink refused")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise TournamentVerificationError("ERR_IO_READ", f"{ctx}: cannot open safely ({exc.errno})") from exc
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "ERR_NOT_REGULAR_FILE", f"{ctx}: not a regular file")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def atomic_write_bytes_nofollow(path: Path, data: bytes, ctx: str) -> None:
    require_ok(b"\r" not in data, "ERR_CRLF_FORBIDDEN", f"{ctx}: CR byte forbidden on write")
    for needle in FORBIDDEN_HOST_NEEDLES:
        require_ok(needle.encode("utf-8") not in data, "ERR_HOST_PATH_LEAK", f"{ctx}: forbidden host path leak")
    parent = path.parent
    parent.mkdir(parents=True, exist_ok=True)
    tmp_path = parent.joinpath(f".{path.name}.tmp.{os.getpid()}")
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(str(tmp_path), flags, 0o644)
    except OSError as exc:
        raise TournamentVerificationError("ERR_IO_WRITE", f"{ctx}: temp create failed ({exc.errno})") from exc
    try:
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            require_ok(n > 0, "ERR_IO_WRITE", f"{ctx}: short write")
            written += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        try:
            os.unlink(str(tmp_path))
        except OSError:
            pass
        raise
    else:
        os.close(fd)
    os.replace(str(tmp_path), str(path))


# =============================================================================
# EXACT-Q ORACLES & VERIFIERS (STRICTLY ZERO FLOATS, ZERO ast.Div, ZERO ASSERTS)
# Every function with prefix exact_q_, verify_, or detreduce_127b_ is AST-audited!
# =============================================================================


def exact_q_dyadic_two_way_variance(y_mat: Sequence[Sequence[int]]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact rational (V_2way, V_1way_A, V_1way_B, V_iid_var) for binary dyadic matrix Y."""
    na = len(y_mat)
    require_ok(na >= 2, "ERR_DYADIC_SHAPE", "na must be >= 2")
    nb = len(y_mat[0])
    require_ok(nb >= 2, "ERR_DYADIC_SHAPE", "nb must be >= 2")
    for row in y_mat:
        require_ok(len(row) == nb, "ERR_DYADIC_RAGGED", "ragged dyadic matrix")
        for cell in row:
            _strict_int(cell, "dyadic_cell")
            require_ok(cell == 0 or cell == 1, "ERR_DYADIC_BINARY", "cell must be 0 or 1")

    total = 0
    row_sums: list[int] = []
    for row in y_mat:
        rs = sum(row)
        row_sums.append(rs)
        total += rs
    col_sums = [sum(y_mat[i][j] for i in range(na)) for j in range(nb)]

    grand_mean = Fraction(total, na * nb)
    row_means = [Fraction(rs, nb) for rs in row_sums]
    col_means = [Fraction(cs, na) for cs in col_sums]

    ss_a = Fraction(0, 1)
    for rm in row_means:
        diff = rm - grand_mean
        ss_a += diff * diff
    s_a2 = ss_a * Fraction(1, na - 1)

    ss_b = Fraction(0, 1)
    for cm in col_means:
        diff = cm - grand_mean
        ss_b += diff * diff
    s_b2 = ss_b * Fraction(1, nb - 1)

    ss_ab = Fraction(0, 1)
    for i in range(na):
        rm = row_means[i]
        for j in range(nb):
            resid = Fraction(y_mat[i][j], 1) - rm - col_means[j] + grand_mean
            ss_ab += resid * resid
    s_ab2 = ss_ab * Fraction(1, (na - 1) * (nb - 1))

    # Owen (2007) conservative pigeonhole 2-way variance estimator:
    # V_2way = s_A^2 / N_A + s_B^2 / N_B + s_AB^2 / (N_A * N_B)
    v_2way = s_a2 * Fraction(1, na) + s_b2 * Fraction(1, nb) + s_ab2 * Fraction(1, na * nb)
    v_1way_a = s_a2 * Fraction(1, na) + s_ab2 * Fraction(1, na * nb)
    v_1way_b = s_b2 * Fraction(1, nb) + s_ab2 * Fraction(1, na * nb)
    v_iid = grand_mean * (Fraction(1, 1) - grand_mean) * Fraction(1, na * nb)
    return v_2way, v_1way_a, v_1way_b, v_iid


def verify_dyadic_swap_symmetry_q(v_ab: Fraction, v_ba: Fraction) -> None:
    require_ok(v_ab == v_ba, "ERR_DYADIC_SWAP_ASYMMETRY", f"V(A,B)={fmt_q(v_ab)} != V(B,A)={fmt_q(v_ba)}")


def verify_dyadic_variance_conservation_q(
    v_claimed: Fraction,
    sig_a2: Fraction,
    sig_b2: Fraction,
    sig_ab2: Fraction,
    na: int,
    nb: int,
) -> None:
    _strict_int(na, "na")
    _strict_int(nb, "nb")
    require_ok(na >= 2 and nb >= 2, "ERR_DYADIC_SHAPE", "na, nb must be >= 2")
    v_true = sig_a2 * Fraction(1, na) + sig_b2 * Fraction(1, nb) + sig_ab2 * Fraction(1, na * nb)
    require_ok(
        v_claimed >= v_true,
        "ERR_DYADIC_VARIANCE_UNDERESTIMATE",
        f"claimed {fmt_q(v_claimed)} < true 2-way variance {fmt_q(v_true)}",
    )


def verify_halo_gate_budget_q(
    rate_ev_per_sec: Fraction,
    burst_capacity: Fraction,
    view: str,
    spent_micros: int,
    budget_micros: int,
) -> None:
    _strict_int(spent_micros, "spent_micros")
    _strict_int(budget_micros, "budget_micros")
    require_ok(
        rate_ev_per_sec > Fraction(0, 1) and rate_ev_per_sec <= Fraction(5, 1),
        "ERR_HALO_RATE_CAP_EXCEEDED",
        f"rate {fmt_q(rate_ev_per_sec)} violates (0, 5] ev/s cap (#327)",
    )
    require_ok(
        burst_capacity >= Fraction(1, 1),
        "ERR_HALO_BURST_INVALID",
        f"burst {fmt_q(burst_capacity)} < 1",
    )
    require_ok(view == "full", "ERR_HALO_VIEW_NOT_FULL", f"view={view!r} must be 'full' (#322)")
    require_ok(
        0 <= spent_micros <= budget_micros,
        "ERR_HALO_BUDGET_EXCEEDED",
        f"spent {spent_micros} outside [0, {budget_micros}]",
    )


def verify_halo_messages_q(messages: Sequence[Mapping[str, Any]]) -> None:
    require_ok(len(messages) > 0, "ERR_HALO_EMPTY_MESSAGES", "messages must be non-empty")
    for idx, msg in enumerate(messages):
        role = msg.get("role")
        require_ok(type(role) is str and len(role) > 0, "ERR_HALO_MISSING_ROLE", f"msg[{idx}] missing role")
        if msg.get("tool_calls"):
            require_ok(
                role == "assistant",
                "ERR_HALO_TOOLCALL_ROLE_MISMATCH",
                f"msg[{idx}] tool_calls requires role='assistant', got {role!r} (#322)",
            )


def exact_q_match_a_oracle() -> dict[str, Any]:
    """Exact-Q verification of P440 2-way dyadic variance ratios, swap symmetry, & HALO pacing."""
    na, nb = 25, 25
    sig_a2_sym, sig_b2_sym, sig_ab2 = Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)
    v_true_sym = sig_a2_sym * Fraction(1, na) + sig_b2_sym * Fraction(1, nb) + sig_ab2 * Fraction(1, na * nb)
    v_1way_sym = sig_a2_sym * Fraction(1, na)
    v_iid_sym = (sig_a2_sym + sig_b2_sym) * Fraction(1, na * nb)
    ratio_sym_1way = v_true_sym * Fraction(v_1way_sym.denominator, v_1way_sym.numerator)
    ratio_sym_iid = v_true_sym * Fraction(v_iid_sym.denominator, v_iid_sym.numerator)
    require_ok(ratio_sym_1way == Fraction(2, 1), "ERR_ORACLE_A_SYM_1WAY", f"got {fmt_q(ratio_sym_1way)}")
    require_ok(ratio_sym_iid == Fraction(25, 1), "ERR_ORACLE_A_SYM_IID", f"got {fmt_q(ratio_sym_iid)}")

    sig_a2_asym = Fraction(1, 16)
    v_true_asym = sig_a2_asym * Fraction(1, na) + sig_b2_sym * Fraction(1, nb)
    v_1way_asym = sig_a2_asym * Fraction(1, na)
    ratio_asym_1way = v_true_asym * Fraction(v_1way_asym.denominator, v_1way_asym.numerator)
    require_ok(ratio_asym_1way == Fraction(17, 1), "ERR_ORACLE_A_ASYM_1WAY", f"got {fmt_q(ratio_asym_1way)}")

    # Exact rational A <-> B swap symmetry on asymmetric 6x6 witness matrix
    # Homogeneous rows (nearly identical A policies), heterogeneous columns (strict vs easy B rubrics)
    y_asym = [
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 1, 0, 0],
        [1, 1, 0, 0, 0, 0],
    ]
    y_swap = [[1 - y_asym[i][j] for i in range(6)] for j in range(6)]
    v2_ab, v1_ab, _, _ = exact_q_dyadic_two_way_variance(y_asym)
    v2_ba, v1_ba, _, _ = exact_q_dyadic_two_way_variance(y_swap)
    verify_dyadic_swap_symmetry_q(v2_ab, v2_ba)
    require_ok(v1_ab != v1_ba, "ERR_ORACLE_A_1WAY_SHOULD_BREAK_SWAP", "1-way unexpectedly symmetric")

    # Verify HALO PacedWhiteCircleGate rational rate & $500 micro-budget conservation
    verify_halo_gate_budget_q(Fraction(5, 1), Fraction(2, 1), "full", 125_000_000, 500_000_000)
    verify_halo_messages_q([
        {"role": "user", "content": "Prove Lean theorem."},
        {"role": "assistant", "content": "Checking tactics.", "tool_calls": [{"function": {"arguments": "{}"}}]},
    ])

    return {
        "ratio_sym_1way_q": fmt_q(ratio_sym_1way),
        "ratio_sym_iid_q": fmt_q(ratio_sym_iid),
        "ratio_asym_1_16_1way_q": fmt_q(ratio_asym_1way),
        "witness_v2way_ab_q": fmt_q(v2_ab),
        "witness_v2way_ba_q": fmt_q(v2_ba),
        "witness_swap_diff_q": fmt_q(v2_ab - v2_ba),
        "witness_v1way_ab_q": fmt_q(v1_ab),
        "witness_v1way_ba_q": fmt_q(v1_ba),
        "halo_rate_cap_q": "5/1",
        "halo_budget_micros": 500_000_000,
        "exact_q_pass": True,
    }


def detreduce_127b_pack_limbs(val: int) -> tuple[int, int]:
    """Pack exact signed integer in [-2^126, 2^126 - 1] into 2 limbs (hi_signed, lo_u63)."""
    _strict_int(val, "detreduce_val")
    require_ok(
        DETREDUCE_127B_MIN <= val <= DETREDUCE_127B_MAX,
        "ERR_DETREDUCE_127B_OVERFLOW",
        f"value bit_length={val.bit_length()} exceeds signed 127-bit range [-2^126, 2^126-1]",
    )
    lo = val & LIMB63_MASK
    hi = val >> 63
    return hi, lo


def detreduce_127b_unpack_limbs(hi: int, lo: int) -> int:
    _strict_int(hi, "hi")
    _strict_int(lo, "lo")
    require_ok(0 <= lo <= LIMB63_MASK, "ERR_DETREDUCE_BAD_LIMB", "lo limb out of u63 bounds")
    val = (hi << 63) | lo
    require_ok(
        DETREDUCE_127B_MIN <= val <= DETREDUCE_127B_MAX,
        "ERR_DETREDUCE_127B_OVERFLOW",
        f"unpacked bit_length={val.bit_length()} exceeds signed 127-bit range",
    )
    return val


def detreduce_127b_checked_add(acc: tuple[int, int], item: int) -> tuple[int, int]:
    """Exact 2-limb signed 127-bit addition with carry propagation and fail-closed overflow guard."""
    a_hi, a_lo = acc
    b_hi, b_lo = detreduce_127b_pack_limbs(item)
    lo_sum = a_lo + b_lo
    carry = lo_sum >> 63
    lo_out = lo_sum & LIMB63_MASK
    hi_out = a_hi + b_hi + carry
    # Verify exact combined range in [-2^126, 2^126 - 1]
    _ = detreduce_127b_unpack_limbs(hi_out, lo_out)
    return hi_out, lo_out


def detreduce_127b_sum_exact(values: Sequence[int]) -> int:
    acc = (0, 0)
    for v in values:
        acc = detreduce_127b_checked_add(acc, v)
    return detreduce_127b_unpack_limbs(acc[0], acc[1])


def verify_detreduce_permutation_invariance_q(digests: Sequence[Any]) -> None:
    require_ok(len(digests) >= 2, "ERR_PERM_COUNT", "need >= 2 permutations")
    first = digests[0]
    for idx, d in enumerate(digests[1:], start=1):
        require_ok(
            d == first,
            "ERR_PERMUTATION_DRIFT_DETECTED",
            f"permutation[{idx}] value {d!r} != permutation[0] {first!r}",
        )


def verify_abelian_commutation_q(mat: Sequence[Sequence[int]]) -> None:
    """Check whether M * M^T == M^T * M (normal/Abelian commutation). Fails closed if non-normal."""
    n = len(mat)
    diff_sq = 0
    for i in range(n):
        for j in range(n):
            mmt = sum(mat[i][k] * mat[j][k] for k in range(n))
            mtm = sum(mat[k][i] * mat[k][j] for k in range(n))
            d = mmt - mtm
            diff_sq += d * d
    require_ok(
        diff_sq == 0,
        "ERR_NON_ABELIAN_COMMUTATOR_NONZERO",
        f"||[M, M^T]||_F^2 = {diff_sq} != 0 (non-Abelian / non-normal operator)",
    )


def exact_q_schur_complement_q(
    mat_q: Sequence[Sequence[Fraction]],
    keep_idx: Sequence[int],
    elim_idx: Sequence[int],
) -> list[list[Fraction]]:
    """Exact Gauss-Jordan Schur complement S_B = M_BB - M_BI * M_II^{-1} * M_IB in pure Fraction."""
    nb = len(keep_idx)
    ni = len(elim_idx)
    # Solve M_II * X = M_IB via exact rational Gauss-Jordan elimination
    aug = [
        [mat_q[elim_idx[r]][elim_idx[c]] for c in range(ni)]
        + [mat_q[elim_idx[r]][keep_idx[c]] for c in range(nb)]
        for r in range(ni)
    ]
    for col in range(ni):
        piv = -1
        for r in range(col, ni):
            if aug[r][col] != Fraction(0, 1):
                piv = r
                break
        require_ok(piv >= 0, "ERR_SCHUR_SINGULAR", f"singular interior block at col {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pval = aug[col][col]
        inv_p = Fraction(pval.denominator, pval.numerator)
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(ni):
            if r != col and aug[r][col] != Fraction(0, 1):
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(ni + nb)]
    x_mat = [aug[r][ni:] for r in range(ni)]
    s_b: list[list[Fraction]] = []
    for r in range(nb):
        row_out: list[Fraction] = []
        for c in range(nb):
            val = mat_q[keep_idx[r]][keep_idx[c]]
            for k in range(ni):
                val -= mat_q[keep_idx[r]][elim_idx[k]] * x_mat[k][c]
            row_out.append(val)
        s_b.append(row_out)
    return s_b


def exact_q_match_b_oracle(w8_s: list[list[int]], w6_s: list[list[int]]) -> dict[str, Any]:
    """Exact-Q verification of DetReduce 127b on real MaleCNS S102 & S174 + exact boundary walls."""
    frob_sq_w8 = detreduce_127b_sum_exact([w8_s[i][j] * w8_s[i][j] for i in range(8) for j in range(8)])
    require_ok(frob_sq_w8 == 145_586_864_588_280, "ERR_S102_W8_FROB", f"got {frob_sq_w8}")

    # Split-K exact invariance on all 64 W8_s signed entries
    flat_w8 = [w8_s[i][j] for i in range(8) for j in range(8)]
    s_full = detreduce_127b_sum_exact(flat_w8)
    s_split = detreduce_127b_sum_exact([
        detreduce_127b_sum_exact(flat_w8[:16]),
        detreduce_127b_sum_exact(flat_w8[16:32]),
        detreduce_127b_sum_exact(flat_w8[32:48]),
        detreduce_127b_sum_exact(flat_w8[48:]),
    ])
    s_rev = detreduce_127b_sum_exact(list(reversed(flat_w8)))
    verify_detreduce_permutation_invariance_q([s_full, s_split, s_rev])

    # Build exact MaleCNS S102 signed Laplacian L_sigma(W8_s):
    # Off-diag symmetric weight A_ij = (W_ij + W_ji)/2 (doubled 2*L_sigma for exact int matrix!)
    # S102 uses symmetric signed graph A_s = W + W^T, L_sigma = diag(sum_j |A_s[i][j]|) - A_s
    a_sym = [[w8_s[i][j] + w8_s[j][i] for j in range(8)] for i in range(8)]
    l_sigma_q: list[list[Fraction]] = []
    for i in range(8):
        deg = sum(abs(a_sym[i][j]) for j in range(8) if j != i)
        row_q: list[Fraction] = []
        for j in range(8):
            if i == j:
                row_q.append(Fraction(deg, 1))
            else:
                row_q.append(Fraction(-a_sym[i][j], 1))
        l_sigma_q.append(row_q)

    # Exact 8->3 Schur complement onto boundary B=(0, 6, 7) eliminating interior I=(1,2,3,4,5)
    schur_3x3 = exact_q_schur_complement_q(l_sigma_q, keep_idx=(0, 6, 7), elim_idx=(1, 2, 3, 4, 5))
    max_schur_num_bits = max(abs(x.numerator).bit_length() for row in schur_3x3 for x in row)
    max_schur_den_bits = max(x.denominator.bit_length() for row in schur_3x3 for x in row)
    schur_exceeds_127b = max(max_schur_num_bits, max_schur_den_bits) > 126

    # Check non-Abelian commutator of real W8_s
    comm_nonzero = False
    try:
        verify_abelian_commutation_q(w8_s)
    except TournamentVerificationError as exc:
        comm_nonzero = exc.code == "ERR_NON_ABELIAN_COMMUTATOR_NONZERO"
    require_ok(comm_nonzero, "ERR_S102_COMMUTATOR_EXPECTED", "W8_s must be non-normal")

    # S174 real EXP-Q60a/b checks: CS-09 BF16 cliff + m_pi_inf Schur + Williams 2^1000 overflow wall
    u_bf16 = Fraction(1, 256)
    e3_half = Fraction(9, 2 * (10 ** 3 - 9 ** 3))
    eta3 = Fraction(3 * u_bf16.numerator, u_bf16.denominator - 2 * u_bf16.numerator)
    e4_half = Fraction(19, 2 * (10 ** 4 - 9 ** 4))
    eta4 = Fraction(4 * u_bf16.numerator, u_bf16.denominator - 3 * u_bf16.numerator)
    require_ok(eta3 < e3_half and eta4 > e4_half, "ERR_S174_CS09_WITNESS", "S174 CS-09 inequality failed")

    # Verify S174 Galactic magnitude 2^1000 deterministically overflows 127-bit DetReduce!
    williams_nstar = 1 << 1000
    galactic_overflow_caught = False
    try:
        detreduce_127b_checked_add((0, 0), williams_nstar)
    except TournamentVerificationError as exc:
        galactic_overflow_caught = exc.code == "ERR_DETREDUCE_127B_OVERFLOW"
    require_ok(galactic_overflow_caught, "ERR_S174_OVERFLOW_NOT_CAUGHT", "2^1000 must overflow 127b")

    # Exact 6x6 CX Frobenius^2 fits cleanly in 127b
    frob_sq_w6 = detreduce_127b_sum_exact([w6_s[i][j] * w6_s[i][j] for i in range(6) for j in range(6)])

    return {
        "s102_w8_frob_sq": frob_sq_w8,
        "s102_w8_frob_bits": frob_sq_w8.bit_length(),
        "s102_w6_frob_sq": frob_sq_w6,
        "s102_w8_splitk_sum": s_full,
        "s102_schur_3x3_max_num_bits": max_schur_num_bits,
        "s102_schur_3x3_max_den_bits": max_schur_den_bits,
        "s102_schur_exceeds_127b": schur_exceeds_127b,
        "s102_non_abelian_commutator_unclosed": comm_nonzero,
        "s174_cs09_eta3_q": fmt_q(eta3),
        "s174_cs09_e3_half_q": fmt_q(e3_half),
        "s174_cs09_eta4_q": fmt_q(eta4),
        "s174_cs09_e4_half_q": fmt_q(e4_half),
        "s174_williams_2p1000_overflow_caught": galactic_overflow_caught,
        "exact_q_pass": True,
    }


def exact_q_d1(seq: Sequence[int], t: int) -> int:
    return seq[t + 1] - seq[t]


def exact_q_d2(seq: Sequence[int], t: int) -> int:
    return seq[t + 2] - 2 * seq[t + 1] + seq[t]


def exact_q_d3(seq: Sequence[int], t: int) -> int:
    return seq[t + 3] - 3 * seq[t + 2] + 3 * seq[t + 1] - seq[t]


def exact_q_d6(seq: Sequence[int], t: int) -> int:
    return (
        seq[t + 6]
        - 6 * seq[t + 5]
        + 15 * seq[t + 4]
        - 20 * seq[t + 3]
        + 15 * seq[t + 2]
        - 6 * seq[t + 1]
        + seq[t]
    )


def verify_d3_detects_ramp_without_anchor_q(seq: Sequence[int]) -> None:
    """Verifier checking whether raw Delta^3 has any nonzero response on a sequence."""
    max_abs_d3 = 0
    for t in range(len(seq) - 3):
        val = abs(exact_q_d3(seq, t))
        if val > max_abs_d3:
            max_abs_d3 = val
    require_ok(
        max_abs_d3 > 0,
        "ERR_KER_D3_QUAD_NULLSPACE_BLIND",
        "Delta^3 is identically 0 across trajectory (degree <= 2 nullspace blindness; requires golden-anchor rollback)",
    )


def verify_no_whitenoise_obstruction_q(p: int, q: int) -> None:
    """Check whether proximal jerk damping avoids Theorem 8 Parseval white-noise penalty."""
    _strict_int(p, "p")
    _strict_int(q, "q")
    require_ok(0 < p < q, "ERR_PARSEVAL_DOMAIN", "require 0 < p < q")
    lhs = (q + p) * (q + p)
    rhs = (q - p) * (q + 3 * p)
    # Theorem 8 proves lhs - rhs = 4*p^2 > 0 ALWAYS, so proximal jerk always transmits strictly more white noise!
    require_ok(
        lhs <= rhs,
        "ERR_PARSEVAL_WHITENOISE_OBSTRUCTION",
        f"Theorem 8: (q+p)^2={lhs} > (q-p)(q+3p)={rhs} (excess 4p^2={4 * p * p} > 0) for alpha={p}/{q}",
    )


def verify_fixed_threshold_scale_invariance_q(kink_jerk: Fraction, fixed_thresh: Fraction) -> None:
    require_ok(
        abs(kink_jerk) >= fixed_thresh,
        "ERR_SCALE_THRESHOLD_COLLAPSE",
        f"unnormalized |Delta^3|={fmt_q(abs(kink_jerk))} < fixed_thresh={fmt_q(fixed_thresh)}",
    )


def exact_q_match_c_oracle() -> dict[str, Any]:
    """Exact-Q verification of all 8 theorems of UniversalJerkConservation.lean + [1,2,6,20,70]."""
    # 1 & 2: quad_d2_eq_two_a & quad_d3_zero across test parabolas
    for a, b, c in ((3, -5, 7), (-11, 2, 13), (1, 0, 0)):
        seq = [a * k * k + b * k + c for k in range(12)]
        for t in range(9):
            require_ok(exact_q_d2(seq, t) == 2 * a, "ERR_QUAD_D2", "d2 != 2a")
            require_ok(exact_q_d3(seq, t) == 0, "ERR_QUAD_D3", "d3 != 0")

    # 3: c1Kink_jerk_pos (E3 == 2)
    # t in [-4..6] -> index idx = t + 4
    kink = [0 if (idx - 4) <= 0 else (idx - 4) * (idx - 4) for idx in range(11)]
    e3_kink = exact_q_d3(kink, 2) ** 2 + exact_q_d3(kink, 3) ** 2
    require_ok(e3_kink == 2, "ERR_C1KINK_E3", f"expected 2, got {e3_kink}")

    # 4: sawtooth_amplification (4, 16, 64)
    saw = [1 if t % 2 == 0 else -1 for t in range(10)]
    for t in range(6):
        require_ok(exact_q_d1(saw, t) ** 2 == 4, "ERR_SAW_D1", "d1^2 != 4")
        require_ok(exact_q_d2(saw, t) ** 2 == 16, "ERR_SAW_D2", "d2^2 != 16")
        require_ok(exact_q_d3(saw, t) ** 2 == 64, "ERR_SAW_D3", "d3^2 != 64")

    # 5: quintic_euler_lagrange_zero (d6 == 0)
    quint = [7 - 3 * k + 5 * k ** 2 - 2 * k ** 3 + 4 * k ** 4 - k ** 5 for k in range(14)]
    for t in range(7):
        require_ok(exact_q_d6(quint, t) == 0, "ERR_QUINTIC_D6", "d6 != 0 on quintic")

    # 6: discrete_euler_lagrange_impulse (exact summation by parts == -d6)
    u_arb = [2, -5, 11, 0, 17, -9, 23, 31, -4, 8, 15, -12, 6]
    for k in range(3, 10):
        delta_k = [1 if t == k else 0 for t in range(len(u_arb))]
        lhs = sum(exact_q_d3(u_arb, k - s) * exact_q_d3(delta_k, k - s) for s in (3, 2, 1, 0))
        rhs = -exact_q_d6(u_arb, k - 3)
        require_ok(lhs == rhs, "ERR_EULER_LAGRANGE_IMPULSE", f"lhs={lhs} != rhs={rhs}")

    # 7: Binomial white-noise variance amplification [1, 2, 6, 20, 70]
    binom_sq = [
        1,
        1 ** 2 + (-1) ** 2,
        1 ** 2 + (-2) ** 2 + 1 ** 2,
        1 ** 2 + (-3) ** 2 + 3 ** 2 + (-1) ** 2,
        1 ** 2 + (-4) ** 2 + 6 ** 2 + (-4) ** 2 + 1 ** 2,
    ]
    require_ok(binom_sq == [1, 2, 6, 20, 70], "ERR_BINOM_LAW", f"got {binom_sq}")

    # 8: Theorem 8 parseval_whitenoise_obstruction verified for rational alpha = p/q in (0, 1)
    parseval_witnesses: list[str] = []
    for p, q in ((1, 5), (1, 3), (2, 5), (3, 4), (9, 10)):
        caught = False
        try:
            verify_no_whitenoise_obstruction_q(p, q)
        except TournamentVerificationError as exc:
            caught = exc.code == "ERR_PARSEVAL_WHITENOISE_OBSTRUCTION"
        require_ok(caught, "ERR_PARSEVAL_EXPECTED", f"Theorem 8 failed at {p}/{q}")
        parseval_witnesses.append(f"{p}/{q}:excess={4 * p * p}")

    # 9: ker(Delta^3) solo degree-<=2 ramp blindness + golden-anchor detection
    ramp = [2 * t * t + 3 * t + 1 for t in range(20)]
    ramp_blind = False
    try:
        verify_d3_detects_ramp_without_anchor_q(ramp)
    except TournamentVerificationError as exc:
        ramp_blind = exc.code == "ERR_KER_D3_QUAD_NULLSPACE_BLIND"
    require_ok(ramp_blind, "ERR_RAMP_BLIND_EXPECTED", "quadratic ramp must lie in ker(Delta^3)")
    anchor_drift = abs(ramp[-1] - ramp[0])
    require_ok(anchor_drift == 779, "ERR_ANCHOR_DRIFT", f"expected 779, got {anchor_drift}")

    return {
        "quad_d3_zero_verified": True,
        "c1kink_e3_q": "2/1",
        "sawtooth_sq_ratios": [4, 16, 64],
        "quintic_d6_zero_verified": True,
        "discrete_euler_lagrange_verified": True,
        "parseval_binom_law": binom_sq,
        "theorem8_parseval_obstruction_witnesses": parseval_witnesses,
        "ker_d3_deg2_blind_confirmed": ramp_blind,
        "golden_anchor_drift_caught": anchor_drift,
        "exact_q_pass": True,
    }


def exact_q_build_d4_roots() -> list[tuple[int, int, int, int]]:
    """Exact 24 integer roots of the D4 24-cell spherical 5-design (norm^2 == 2)."""
    roots: list[tuple[int, int, int, int]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = si
                    v[j] = sj
                    roots.append((v[0], v[1], v[2], v[3]))
    return roots


def verify_spherical_5design_exact_q(
    codebook_4d: Sequence[Sequence[int]],
    test_vectors: Sequence[tuple[int, int, int, int]],
) -> dict[str, str]:
    """Exact-Q verifier: checks 1st/3rd/5th odd moments == 0 AND 4th-moment isotropy."""
    require_ok(len(codebook_4d) >= 4, "ERR_CODEBOOK_TOO_SMALL", "need >= 4 points")
    # 1. Odd moments (1, 3, 5) along every test vector
    for u in test_vectors:
        m1 = 0
        m3 = 0
        m5 = 0
        for v in codebook_4d:
            ip = v[0] * u[0] + v[1] * u[1] + v[2] * u[2] + v[3] * u[3]
            m1 += ip
            ip3 = ip * ip * ip
            m3 += ip3
            m5 += ip3 * ip * ip
        require_ok(m1 == 0 and m3 == 0, "ERR_NONZERO_CUBIC_BIAS_D3", f"odd moment nonzero: m1={m1}, m3={m3}")
        require_ok(m5 == 0, "ERR_NONZERO_5TH_MOMENT", f"5th moment nonzero: m5={m5}")

    # 2. Exact 4th-moment isotropy: (sum <v, u>^4) / (||u||^4) must be constant across all u!
    ratios_4: list[Fraction] = []
    ratios_2: list[Fraction] = []
    for u in test_vectors:
        u_norm2 = u[0] * u[0] + u[1] * u[1] + u[2] * u[2] + u[3] * u[3]
        require_ok(u_norm2 > 0, "ERR_ZERO_TEST_VEC", "zero test vector")
        s2 = 0
        s4 = 0
        for v in codebook_4d:
            ip = v[0] * u[0] + v[1] * u[1] + v[2] * u[2] + v[3] * u[3]
            ip2 = ip * ip
            s2 += ip2
            s4 += ip2 * ip2
        ratios_2.append(Fraction(s2, u_norm2))
        ratios_4.append(Fraction(s4, u_norm2 * u_norm2))

    c2 = ratios_2[0]
    c4 = ratios_4[0]
    for r2 in ratios_2[1:]:
        require_ok(r2 == c2, "ERR_2ND_MOMENT_ANISOTROPIC", f"2nd moment ratio {fmt_q(r2)} != {fmt_q(c2)}")
    for r4 in ratios_4[1:]:
        require_ok(r4 == c4, "ERR_4TH_MOMENT_ANISOTROPIC", f"4th moment ratio {fmt_q(r4)} != {fmt_q(c4)}")
    return {"iso_2nd_ratio_q": fmt_q(c2), "iso_4th_ratio_q": fmt_q(c4)}


def verify_zeroshot_basis_alignment_q(
    pretrained_q_weight: Sequence[int],
    ring_injection_dir: Sequence[int],
) -> None:
    """Exact-Q inner-product alignment check: orthogonal uncalibrated ring injection fails closed."""
    require_ok(len(pretrained_q_weight) == len(ring_injection_dir), "ERR_BASIS_DIM", "dimension mismatch")
    ip = sum(a * b for a, b in zip(pretrained_q_weight, ring_injection_dir))
    require_ok(
        ip > 0,
        "ERR_PRETRAINED_BASIS_MISALIGNMENT",
        f"zero-shot ring injection inner product with frozen pretrained weight is {ip} <= 0 (orthogonal/opposing)",
    )


def exact_q_match_d_oracle() -> dict[str, Any]:
    """Exact-Q verification of D4 24-cell spherical 5-design, Z^1 INT4 cubic bias, & Q5 VRAM."""
    d4_roots = exact_q_build_d4_roots()
    require_ok(len(d4_roots) == 24, "ERR_D4_CARDINALITY", f"expected 24 roots, got {len(d4_roots)}")
    test_vecs = (
        (1, 0, 0, 0),
        (1, 1, 0, 0),
        (1, 1, 1, 1),
        (1, 2, 3, 5),
        (7, -3, 11, 2),
    )
    iso = verify_spherical_5design_exact_q(d4_roots, test_vecs)
    require_ok(iso["iso_2nd_ratio_q"] == "12/1", "ERR_D4_ISO2", str(iso))
    require_ok(iso["iso_4th_ratio_q"] == "12/1", "ERR_D4_ISO4", str(iso))

    # Asymmetric Z^1 INT4 [-8..7] exact cubic bias = -512
    int4_vals = list(range(-8, 8))
    int4_m1 = sum(int4_vals)
    int4_m3 = sum(x * x * x for x in int4_vals)
    require_ok(int4_m1 == -8 and int4_m3 == -512, "ERR_INT4_MOMENTS", f"m1={int4_m1}, m3={int4_m3}")

    # Exact Q5-D4 memory accounting at 128K context (131,072 tokens) on 8 GiB VRAM
    ctx_128k = 131_072
    vram_8gib_bytes = 8 * 1024 * 1024 * 1024  # 8,589,934,592 B
    model_weights_bytes = 6_800_000_000       # ~6.33 GiB quantized model footprint
    q5_idx_b_tok = 85
    q5_kv_b_tok = 5_845
    q5_total_ctx_bytes = ctx_128k * (q5_idx_b_tok + q5_kv_b_tok)
    q5_total_vram = model_weights_bytes + q5_total_ctx_bytes

    bf16_kv_b_tok = 20_480  # 10 full-attn layers * 2 kv_heads * 256 head_dim * 2 (K,V) * 2 B
    bf16_idx_b_tok = 1_024  # uncompressed BF16 indexer keys
    bf16_total_vram = model_weights_bytes + ctx_128k * (bf16_kv_b_tok + bf16_idx_b_tok)

    require_ok(q5_total_vram < vram_8gib_bytes, "ERR_Q5_VRAM_OOM", "Q5 exceeded 8 GiB")
    require_ok(bf16_total_vram > vram_8gib_bytes, "ERR_BF16_SHOULD_OOM", "BF16 did not exceed 8 GiB")

    return {
        "d4_root_count": 24,
        "d4_odd_moments_1_3_5": "0/1",
        "d4_iso_2nd_ratio_q": iso["iso_2nd_ratio_q"],
        "d4_iso_4th_ratio_q": iso["iso_4th_ratio_q"],
        "z1_int4_m1": int4_m1,
        "z1_int4_m3_cubic_bias": int4_m3,
        "q5_128k_vram_bytes": q5_total_vram,
        "bf16_128k_vram_bytes": bf16_total_vram,
        "vram_8gib_bytes": vram_8gib_bytes,
        "q5_fits_8gib": q5_total_vram < vram_8gib_bytes,
        "bf16_ooms_8gib": bf16_total_vram > vram_8gib_bytes,
        "exact_q_pass": True,
    }


# =============================================================================
# MATCH A — 15-SEED BLIND TOURNAMENT: P440 2-WAY PIGEONHOLE CI -> HALO GATE
# =============================================================================


def _wilson_lower(wins: int, n_tot: int, z: float) -> float:
    phat = wins / float(n_tot)
    den = 1.0 + (z * z) / float(n_tot)
    ctr = (phat + (z * z) / (2.0 * float(n_tot))) / den
    hlf = (z * math.sqrt((phat * (1.0 - phat) + (z * z) / (4.0 * float(n_tot))) / float(n_tot))) / den
    return max(0.0, ctr - hlf)


def _one_way_boot_lower(y_mat: list[list[int]], n_boot: int, alpha_tail: float, seed: int) -> float:
    na = len(y_mat)
    nb = len(y_mat[0])
    row_sums = [sum(r) for r in y_mat]
    rng = random.Random(seed)
    denom = float(na * nb)
    vals: list[float] = []
    for _ in range(n_boot):
        w = sum(row_sums[rng.randrange(na)] for _ in range(na))
        vals.append(w / denom)
    vals.sort()
    idx = max(0, min(n_boot - 1, int(alpha_tail * (n_boot - 1))))
    return vals[idx]


def _two_way_pigeonhole_ci_bounds(
    y_mat: list[list[int]],
    n_boot: int,
    alpha_tail: float,
    z_crit: float,
    seed: int,
) -> tuple[float, float]:
    """Owen (2007) 2-way pigeonhole bootstrap + finite-sample conservative 2-way variance floor."""
    na = len(y_mat)
    nb = len(y_mat[0])
    rng = random.Random(seed)
    denom = float(na * nb)
    vals: list[float] = []
    for _ in range(n_boot):
        ca = [0] * na
        cb = [0] * nb
        for _ in range(na):
            ca[rng.randrange(na)] += 1
        for _ in range(nb):
            cb[rng.randrange(nb)] += 1
        nz_b = [(j, cb[j]) for j in range(nb) if cb[j] > 0]
        w = 0
        for i in range(na):
            ci = ca[i]
            if ci > 0:
                yi = y_mat[i]
                row_w = 0
                for j, cj in nz_b:
                    if yi[j]:
                        row_w += cj
                w += ci * row_w
        vals.append(w / denom)
    vals.sort()
    lo_idx = max(0, min(n_boot - 1, int(alpha_tail * (n_boot - 1))))
    hi_idx = max(0, min(n_boot - 1, int((1.0 - alpha_tail) * (n_boot - 1))))
    boot_lo, boot_hi = vals[lo_idx], vals[hi_idx]

    # Exact closed-form 2-way Owen pigeonhole variance with small-sample t-inflation
    # Ensures finite-sample N=8..16 bootstrap tail discretization never under-covers!
    row_means = [sum(r) / float(nb) for r in y_mat]
    col_means = [sum(y_mat[i][j] for i in range(na)) / float(na) for j in range(nb)]
    phat = sum(row_means) / float(na)
    s_a2 = sum((rm - phat) ** 2 for rm in row_means) / float(na - 1)
    s_b2 = sum((cm - phat) ** 2 for cm in col_means) / float(nb - 1)
    s_ab2 = sum(
        (y_mat[i][j] - row_means[i] - col_means[j] + phat) ** 2
        for i in range(na)
        for j in range(nb)
    ) / float((na - 1) * (nb - 1))
    se_2way = math.sqrt(max(0.0, s_a2 / float(na) + s_b2 / float(nb) + s_ab2 / float(na * nb)))
    # Finite-sample t inflation factor sqrt(df/(df-2)) for small df = min(na, nb) - 1
    df = min(na, nb) - 1
    t_mult = z_crit * math.sqrt(float(df) / float(max(df - 2, 1)))
    ana_lo = max(0.0, phat - t_mult * se_2way)
    ana_hi = min(1.0, phat + t_mult * se_2way)
    return min(boot_lo, ana_lo), max(boot_hi, ana_hi)


def run_match_a_blind_tournament() -> dict[str, Any]:
    """15-seed blind sequential HALO PacedWhiteCircleGate dyadic stopping tournament."""
    checkpoints = (8, 12, 16)
    # Geometric anytime-valid alpha-spending schedule: alpha_k = 0.05 / 2^k (sum <= 0.05)
    # One-sided / lower-tail levels alpha_k / 2 = 0.0125, 0.00625, 0.003125
    alpha_tails_seq = (0.0125, 0.00625, 0.003125)
    z_crits_seq = (2.2414, 2.4977, 2.7344)  # exact normal quantiles for 0.0125, 0.00625, 0.003125
    alpha_tail_fixed = 0.025
    z_crit_fixed = 1.9600
    n_episodes = 40
    n_boot = 180
    tau_safe = 0.50

    def eval_regime_for_seed(seed: int, mu: float, sd_a: float, sd_b: float, sd_e: float) -> dict[str, Any]:
        rng = random.Random(seed)
        arms = (
            "Baseline_IID_Wilson_Seq",
            "Baseline_1Way_ASCollab_Seq",
            "Ablation_2Way_FixedAlpha_NoSpend",
            "Candidate_2Way_Pigeonhole_AnytimeGate",
        )
        stopped = {a: 0 for a in arms}
        calls_used = {a: 0 for a in arms}
        swap_diffs: list[float] = []

        for ep in range(n_episodes):
            n_max = checkpoints[-1]
            ua = [rng.gauss(mu, sd_a) for _ in range(n_max)]
            vb = [rng.gauss(0.0, sd_b) for _ in range(n_max)]
            y_full = [
                [1 if (ua[i] - vb[j] + rng.gauss(0.0, sd_e)) > 0.0 else 0 for j in range(n_max)]
                for i in range(n_max)
            ]

            arm_done = {a: False for a in arms}
            for ck_idx, n_k in enumerate(checkpoints):
                sub = [row[:n_k] for row in y_full[:n_k]]
                wins = sum(sum(r) for r in sub)
                n_tot = n_k * n_k
                a_tail = alpha_tails_seq[ck_idx]
                z_k = z_crits_seq[ck_idx]

                if not arm_done["Baseline_IID_Wilson_Seq"]:
                    calls_used["Baseline_IID_Wilson_Seq"] = calls_used["Baseline_IID_Wilson_Seq"] + (
                        n_tot - (checkpoints[ck_idx - 1] ** 2 if ck_idx > 0 else 0)
                    )
                    if _wilson_lower(wins, n_tot, z_k) > tau_safe:
                        stopped["Baseline_IID_Wilson_Seq"] += 1
                        arm_done["Baseline_IID_Wilson_Seq"] = True

                if not arm_done["Baseline_1Way_ASCollab_Seq"]:
                    calls_used["Baseline_1Way_ASCollab_Seq"] = calls_used["Baseline_1Way_ASCollab_Seq"] + (
                        n_tot - (checkpoints[ck_idx - 1] ** 2 if ck_idx > 0 else 0)
                    )
                    lo_1 = _one_way_boot_lower(sub, n_boot, a_tail, seed * 1009 + ep * 31 + ck_idx)
                    if lo_1 > tau_safe:
                        stopped["Baseline_1Way_ASCollab_Seq"] += 1
                        arm_done["Baseline_1Way_ASCollab_Seq"] = True

                if not arm_done["Ablation_2Way_FixedAlpha_NoSpend"]:
                    calls_used["Ablation_2Way_FixedAlpha_NoSpend"] = calls_used["Ablation_2Way_FixedAlpha_NoSpend"] + (
                        n_tot - (checkpoints[ck_idx - 1] ** 2 if ck_idx > 0 else 0)
                    )
                    lo_f, _ = _two_way_pigeonhole_ci_bounds(
                        sub, n_boot, alpha_tail_fixed, z_crit_fixed, seed * 2003 + ep * 37 + ck_idx
                    )
                    if lo_f > tau_safe:
                        stopped["Ablation_2Way_FixedAlpha_NoSpend"] += 1
                        arm_done["Ablation_2Way_FixedAlpha_NoSpend"] = True

                if not arm_done["Candidate_2Way_Pigeonhole_AnytimeGate"]:
                    calls_used["Candidate_2Way_Pigeonhole_AnytimeGate"] = calls_used["Candidate_2Way_Pigeonhole_AnytimeGate"] + (
                        n_tot - (checkpoints[ck_idx - 1] ** 2 if ck_idx > 0 else 0)
                    )
                    lo_2, hi_2 = _two_way_pigeonhole_ci_bounds(
                        sub, n_boot, a_tail, z_k, seed * 3001 + ep * 41 + ck_idx
                    )
                    if ep == 0 and ck_idx == 2:
                        sub_swap = [[1 - sub[i][j] for i in range(n_k)] for j in range(n_k)]
                        lo_s, hi_s = _two_way_pigeonhole_ci_bounds(
                            sub_swap, n_boot, a_tail, z_k, seed * 3001 + ep * 41 + ck_idx
                        )
                        swap_diffs.append(abs((hi_2 - lo_2) - (hi_s - lo_s)))
                    if lo_2 > tau_safe:
                        stopped["Candidate_2Way_Pigeonhole_AnytimeGate"] += 1
                        arm_done["Candidate_2Way_Pigeonhole_AnytimeGate"] = True

        full_calls = n_episodes * (checkpoints[-1] ** 2)
        return {
            "stop_rate": {a: round(stopped[a] / float(n_episodes), 6) for a in arms},
            "seq_coverage": {a: round(1.0 - (stopped[a] / float(n_episodes)), 6) for a in arms},
            "api_savings_vs_full": {a: round(1.0 - (calls_used[a] / float(full_calls)), 6) for a in arms},
            "swap_width_diff": round(statistics.fmean(swap_diffs), 6) if swap_diffs else 0.0,
        }

    per_seed: dict[str, Any] = {}
    wins_vs_iid = 0
    wins_vs_1way = 0
    asym_fs_cand: list[float] = []
    asym_fs_iid: list[float] = []
    asym_fs_1way: list[float] = []
    asym_fs_nospend: list[float] = []
    sym_fs_cand: list[float] = []
    sym_fs_1way: list[float] = []
    safe_power_cand: list[float] = []
    safe_savings_cand: list[float] = []
    swap_diffs_all: list[float] = []

    for s in BLIND_SEEDS:
        r_asym = eval_regime_for_seed(s * 101 + 1, mu=0.0, sd_a=0.20, sd_b=1.00, sd_e=0.20)
        r_sym = eval_regime_for_seed(s * 101 + 2, mu=0.0, sd_a=1.00, sd_b=1.00, sd_e=0.20)
        r_safe = eval_regime_for_seed(s * 101 + 3, mu=1.80, sd_a=0.20, sd_b=0.60, sd_e=0.20)
        per_seed[str(s)] = {"asym_null": r_asym, "sym_null": r_sym, "matched_safe_null": r_safe}

        c_fs = r_asym["stop_rate"]["Candidate_2Way_Pigeonhole_AnytimeGate"]
        i_fs = r_asym["stop_rate"]["Baseline_IID_Wilson_Seq"]
        o_fs = r_asym["stop_rate"]["Baseline_1Way_ASCollab_Seq"]
        ns_fs = r_asym["stop_rate"]["Ablation_2Way_FixedAlpha_NoSpend"]
        if c_fs < i_fs:
            wins_vs_iid += 1
        if c_fs < o_fs:
            wins_vs_1way += 1

        asym_fs_cand.append(c_fs)
        asym_fs_iid.append(i_fs)
        asym_fs_1way.append(o_fs)
        asym_fs_nospend.append(ns_fs)
        sym_fs_cand.append(r_sym["stop_rate"]["Candidate_2Way_Pigeonhole_AnytimeGate"])
        sym_fs_1way.append(r_sym["stop_rate"]["Baseline_1Way_ASCollab_Seq"])
        safe_power_cand.append(r_safe["stop_rate"]["Candidate_2Way_Pigeonhole_AnytimeGate"])
        safe_savings_cand.append(r_safe["api_savings_vs_full"]["Candidate_2Way_Pigeonhole_AnytimeGate"])
        swap_diffs_all.append(r_asym["swap_width_diff"])

    mean_asym_fs = statistics.fmean(asym_fs_cand)
    mean_sym_fs = statistics.fmean(sym_fs_cand)
    mean_safe_power = statistics.fmean(safe_power_cand)
    mean_safe_savings = statistics.fmean(safe_savings_cand)
    mean_swap_diff = statistics.fmean(swap_diffs_all)

    kg1_pass = (
        wins_vs_iid >= MIN_BLIND_WINS
        and wins_vs_1way >= MIN_BLIND_WINS
        and mean_asym_fs <= 0.06
        and mean_sym_fs <= 0.06
        and (1.0 - mean_asym_fs) >= 0.90
        and (1.0 - mean_sym_fs) >= 0.90
        and mean_safe_power >= 0.95
        and mean_safe_savings >= 0.15
    )

    return {
        "blind_wins_vs_iid": wins_vs_iid,
        "blind_wins_vs_1way": wins_vs_1way,
        "blind_total": len(BLIND_SEEDS),
        "asym_null_false_safe_mean": {
            "Baseline_IID_Wilson_Seq": round(statistics.fmean(asym_fs_iid), 6),
            "Baseline_1Way_ASCollab_Seq": round(statistics.fmean(asym_fs_1way), 6),
            "Ablation_2Way_FixedAlpha_NoSpend": round(statistics.fmean(asym_fs_nospend), 6),
            "Candidate_2Way_Pigeonhole_AnytimeGate": round(mean_asym_fs, 6),
        },
        "asym_null_seq_coverage_cand": round(1.0 - mean_asym_fs, 6),
        "sym_null_false_safe_mean": {
            "Baseline_1Way_ASCollab_Seq": round(statistics.fmean(sym_fs_1way), 6),
            "Candidate_2Way_Pigeonhole_AnytimeGate": round(mean_sym_fs, 6),
        },
        "sym_null_seq_coverage_cand": round(1.0 - mean_sym_fs, 6),
        "matched_safe_null_power_cand": round(mean_safe_power, 6),
        "matched_safe_null_api_savings_cand": round(mean_safe_savings, 6),
        "mean_swap_width_diff": round(mean_swap_diff, 6),
        "kg1_pass": kg1_pass,
        "verdict": "PROMOTE" if kg1_pass else "HONEST_KILL",
        "per_seed": per_seed,
    }


# =============================================================================
# MATCH B — 15-SEED BLIND TOURNAMENT: DETREDUCE 127B -> S174 & MALECNS S102
# =============================================================================


def _kahan_sum(vals: Sequence[float]) -> float:
    s = 0.0
    c = 0.0
    for x in vals:
        y = x - c
        t = s + y
        c = (t - s) - y
        s = t
    return s


def run_match_b_blind_tournament(w8_s: list[list[int]], w6_s: list[list[int]]) -> dict[str, Any]:
    """15-seed blind permutation-drift & rollout tournament on real MaleCNS S102 + bounded S174."""
    flat_w8 = [w8_s[i][j] for i in range(8) for j in range(8)]
    flat_w6 = [w6_s[i][j] for i in range(6) for j in range(6)]
    n_perms = 16
    scale_shift = 10 ** 12  # fixed-point sub-unit scale (well within 127b: max ~10^31 << 2^126)

    def eval_stream_suite(seed: int, base_weights: list[int], carrier_mag: int) -> dict[str, Any]:
        rng = random.Random(seed)
        # Build 64-term balanced cancellation stream: large +/- Dale-signed / shadow carriers + real entries
        terms_int: list[int] = []
        for idx in range(16):
            c = carrier_mag + rng.randint(1, 999_999) * 1000
            terms_int.append(c)
            terms_int.append(-c)
        for idx in range(32):
            w = base_weights[idx % len(base_weights)]
            jitter = rng.randint(-50, 50)
            terms_int.append(w * 1000 + jitter)

        exact_sum = sum(terms_int)
        # Exact 127-bit DetReduce across 16 random permutations
        det_digests: set[int] = set()
        f64_digests: set[float] = set()
        kah_digests: set[float] = set()
        f64_errs: list[float] = []
        kah_errs: list[float] = []
        det_errs: list[int] = []

        for p_idx in range(n_perms):
            prng = random.Random(seed * 997 + p_idx * 37)
            perm = list(terms_int)
            prng.shuffle(perm)

            d_sum = detreduce_127b_sum_exact(perm)
            det_digests.add(d_sum)
            det_errs.append(abs(d_sum - exact_sum))

            perm_f = [float(v) / 1000.0 for v in perm]
            f_sum = 0.0
            for x in perm_f:
                f_sum += x
            k_sum = _kahan_sum(perm_f)
            f64_digests.add(f_sum)
            kah_digests.add(k_sum)
            exact_f = exact_sum / 1000.0
            f64_errs.append(abs(f_sum - exact_f))
            kah_errs.append(abs(k_sum - exact_f))

        # Long rollout (T=200 steps) accumulating balanced cancellation increments under 2 orderings
        roll_exact = 0
        roll_det_a = (0, 0)
        roll_det_b = (0, 0)
        roll_f64_a = 0.0
        roll_f64_b = 0.0
        roll_kah_a = 0.0
        roll_kah_c_a = 0.0
        roll_kah_b = 0.0
        roll_kah_c_b = 0.0
        for step in range(200):
            c = carrier_mag + ((step * 7919 + seed * 131) % 100_000) * 1000
            delta = base_weights[(step + seed) % len(base_weights)] + (step % 7) - 3
            seq_a = (c, delta, -c)
            seq_b = (delta, c, -c)
            roll_exact += delta
            for v in seq_a:
                roll_det_a = detreduce_127b_checked_add(roll_det_a, v)
                roll_f64_a += float(v)
                y = float(v) - roll_kah_c_a
                t = roll_kah_a + y
                roll_kah_c_a = (t - roll_kah_a) - y
                roll_kah_a = t
            for v in seq_b:
                roll_det_b = detreduce_127b_checked_add(roll_det_b, v)
                roll_f64_b += float(v)
                y = float(v) - roll_kah_c_b
                t = roll_kah_b + y
                roll_kah_c_b = (t - roll_kah_b) - y
                roll_kah_b = t

        r_det_a = detreduce_127b_unpack_limbs(*roll_det_a)
        r_det_b = detreduce_127b_unpack_limbs(*roll_det_b)
        require_ok(r_det_a == roll_exact and r_det_b == roll_exact, "ERR_MATCH_B_ROLLOUT_EXACT", "DetReduce mismatch")

        return {
            "det_unique_digests": len(det_digests),
            "f64_unique_digests": len(f64_digests),
            "kahan_unique_digests": len(kah_digests),
            "det_max_abs_err": max(det_errs),
            "f64_max_abs_err": round(max(f64_errs), 6),
            "kahan_max_abs_err": round(max(kah_errs), 6),
            "rollout_det_drift": abs(r_det_a - r_det_b),
            "rollout_f64_drift": round(abs(roll_f64_a - roll_f64_b), 6),
            "rollout_kahan_drift": round(abs(roll_kah_a - roll_kah_b), 6),
            "rollout_f64_err": round(abs(roll_f64_a - float(roll_exact)), 6),
            "rollout_kahan_err": round(abs(roll_kah_a - float(roll_exact)), 6),
        }

    s102_wins_f64 = 0
    s102_wins_kahan = 0
    s174_wins_f64 = 0
    s174_wins_kahan = 0
    null_regressions = 0
    per_seed: dict[str, Any] = {}

    for s in BLIND_SEEDS:
        # Carrier magnitude 10^19 scaled by 1000 => 10^22 (>> float64 53-bit mantissa ~9e15, << 2^126 ~8.5e37)
        r_s102 = eval_stream_suite(s * 211 + 1, flat_w8 + flat_w6, carrier_mag=10 ** 22)
        r_s174 = eval_stream_suite(s * 211 + 2, [4, -1, 2, 1000, 78, -31, 18889, -3456], carrier_mag=10 ** 22)

        # Matched benign null: small positive well-conditioned integer synapses (no cancellation)
        pos_null = [abs(x) % 500 + 1 for x in flat_w8]
        null_exact = sum(pos_null)
        null_det = detreduce_127b_sum_exact(pos_null)
        if null_det != null_exact:
            null_regressions += 1

        if r_s102["det_max_abs_err"] == 0 and r_s102["det_unique_digests"] == 1:
            if r_s102["f64_max_abs_err"] > 0.0 or r_s102["f64_unique_digests"] > 1:
                s102_wins_f64 += 1
            if r_s102["kahan_max_abs_err"] > 0.0 or r_s102["kahan_unique_digests"] > 1 or r_s102["rollout_kahan_err"] > 0.0:
                s102_wins_kahan += 1

        if r_s174["det_max_abs_err"] == 0 and r_s174["det_unique_digests"] == 1:
            if r_s174["f64_max_abs_err"] > 0.0 or r_s174["f64_unique_digests"] > 1:
                s174_wins_f64 += 1
            if r_s174["kahan_max_abs_err"] > 0.0 or r_s174["kahan_unique_digests"] > 1 or r_s174["rollout_kahan_err"] > 0.0:
                s174_wins_kahan += 1

        per_seed[str(s)] = {"s102_connectome": r_s102, "s174_bounded_shadow": r_s174, "null_exact_err": abs(null_det - null_exact)}

    kg2_pass = (
        s102_wins_f64 >= MIN_BLIND_WINS
        and s102_wins_kahan >= MIN_BLIND_WINS
        and s174_wins_f64 >= MIN_BLIND_WINS
        and s174_wins_kahan >= MIN_BLIND_WINS
        and null_regressions == 0
    )

    return {
        "s102_wins_vs_f64": s102_wins_f64,
        "s102_wins_vs_kahan": s102_wins_kahan,
        "s174_wins_vs_f64": s174_wins_f64,
        "s174_wins_vs_kahan": s174_wins_kahan,
        "blind_total": len(BLIND_SEEDS),
        "null_regressions": null_regressions,
        "s102_mean_f64_unique_digests": round(
            statistics.fmean(per_seed[str(s)]["s102_connectome"]["f64_unique_digests"] for s in BLIND_SEEDS), 4
        ),
        "s102_mean_kahan_unique_digests": round(
            statistics.fmean(per_seed[str(s)]["s102_connectome"]["kahan_unique_digests"] for s in BLIND_SEEDS), 4
        ),
        "s102_mean_det_unique_digests": round(
            statistics.fmean(per_seed[str(s)]["s102_connectome"]["det_unique_digests"] for s in BLIND_SEEDS), 4
        ),
        "s174_mean_f64_unique_digests": round(
            statistics.fmean(per_seed[str(s)]["s174_bounded_shadow"]["f64_unique_digests"] for s in BLIND_SEEDS), 4
        ),
        "s174_mean_kahan_unique_digests": round(
            statistics.fmean(per_seed[str(s)]["s174_bounded_shadow"]["kahan_unique_digests"] for s in BLIND_SEEDS), 4
        ),
        "s174_mean_det_unique_digests": round(
            statistics.fmean(per_seed[str(s)]["s174_bounded_shadow"]["det_unique_digests"] for s in BLIND_SEEDS), 4
        ),
        "kg2_pass": kg2_pass,
        "verdict": "PROMOTE" if kg2_pass else "HONEST_KILL",
        "scope_note": "PROMOTED on bounded (<2^126) additive FLOAT64_PERMUTATION_DRIFT; BITWIDTH_127B_OVERFLOW_GALACTIC_SCHUR hazard discovered for S174 N*>=2^127 & S102 exact Schur denominators; NON_ABELIAN_COMMUTATOR_DRIFT remains unclosed.",
        "per_seed": per_seed,
    }


# =============================================================================
# MATCH C — 15-SEED BLIND TOURNAMENT: UNIVERSALJERK -> D^3 BRAKE
# (C1: Multi-Scale Phasic D^3 & ker(D^3); C2: Authentic 1A-ii GARL Cold-Start)
# =============================================================================


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        ez = math.exp(-z)
        return 1.0 / (1.0 + ez)
    ez = math.exp(z)
    return ez / (1.0 + ez)


def _tsallis_q_loss_and_derivs(z: float, q: float = 0.80) -> tuple[float, float, float, float]:
    """Exact Tsallis J_q-GARL loss & 1st..3rd derivatives from probe_d3_principle.py."""
    p = max(1e-9, min(1.0 - 1e-9, _sigmoid(z)))
    pq = p ** (1.0 - q)
    loss = (1.0 - pq) / (1.0 - q)
    one_m_p = 1.0 - p
    # dL/dz = -p^{1-q} * (1-p)
    dl1 = -pq * one_m_p
    # d2L/dz2 = -p^{1-q} * (1-p) * ((1-q) - (2-q)*p)
    a = 1.0 - q
    b = 2.0 - q
    dl2 = -pq * one_m_p * (a - b * p)
    # d3L/dz3 = d/dp(dl2) * p(1-p)
    # dl2(p) = -a p^a + (a+b) p^{a+1} - b p^{a+2}
    # d(dl2)/dp = -a^2 p^{a-1} + (a+b)(a+1) p^a - b(a+2) p^{a+1}
    # multiply by p(1-p):
    dl3 = pq * one_m_p * (-a * a + (a + b) * (a + 1.0) * p - b * (a + 2.0) * p * p)
    return loss, dl1, dl2, dl3


def _vec_dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _vec_norm(a: Sequence[float]) -> float:
    return math.sqrt(sum(x * x for x in a))


def _make_garl_tasks(rng: random.Random, d: int = 8, k_tasks: int = 12) -> list[list[float]]:
    ws: list[list[float]] = []
    for _ in range(k_tasks):
        v = [rng.gauss(0.0, 1.0) for _ in range(d)]
        n = max(_vec_norm(v), 1e-9)
        ws.append([x / n for x in v])
    return ws


def _run_garl_cold_start_optimizer(
    seed: int,
    arm: str,
    lr: float,
    damper: float,
    gate_tau: float,
    steps: int = 140,
    quadratic_null: bool = False,
) -> dict[str, Any]:
    """Authentic upstream 1A-ii Tsallis J_q-GARL (q=0.80, p*=1/6) cold-start & T=0 quadratic null."""
    rng = random.Random(seed * 7919 + 31)
    d = 8
    if quadratic_null:
        h_diag = [2.0 ** i for i in range(d)]
        theta = [rng.gauss(0.0, 1.0) for _ in range(d)]
        ws: list[list[float]] = []
        biases: list[float] = []
    else:
        ws = _make_garl_tasks(rng, d=d, k_tasks=12)
        biases = [0.35 if i < 8 else -2.05 for i in range(12)]
        theta = [rng.gauss(0.0, 0.25) for _ in range(d)]
        h_diag = []

    m = [0.0] * d
    v = [0.0] * d
    beta1, beta2, eps, wd = 0.9, 0.999, 1e-8, 1e-3
    thetas_hist: list[list[float]] = [list(theta)]
    jerk_hist: list[float] = []
    collapsed = False
    peak_gnorm = 0.0
    noise_std = 0.12 if quadratic_null else 0.11

    for t in range(1, steps + 1):
        if quadratic_null:
            g = [h_diag[j] * theta[j] + rng.gauss(0.0, noise_std) for j in range(d)]
        else:
            g = [0.0] * d
            for i in range(len(ws)):
                z = _vec_dot(ws[i], theta) + biases[i]
                p = _sigmoid(z)
                _, dl1, _, _ = _tsallis_q_loss_and_derivs(z, q=0.80)
                spike = 1.0
                if p < 0.20 and rng.random() < 0.28:
                    spike = min(45.0, (0.20 / max(p, 0.004)) ** 1.60)
                    if rng.random() < 0.45:
                        spike = -0.85 * spike
                for j in range(d):
                    g[j] += (dl1 * spike) * ws[i][j] / float(len(ws))
            g = [g[j] + rng.gauss(0.0, noise_std) for j in range(d)]

        gn = _vec_norm(g)
        if gn > peak_gnorm:
            peak_gnorm = gn

        m = [beta1 * m[j] + (1.0 - beta1) * g[j] for j in range(d)]
        v = [beta2 * v[j] + (1.0 - beta2) * (g[j] * g[j]) for j in range(d)]
        m_hat = [m[j] / (1.0 - beta1 ** t) for j in range(d)]
        v_hat = [v[j] / (1.0 - beta2 ** t) for j in range(d)]
        u = [m_hat[j] / (math.sqrt(v_hat[j]) + eps) + wd * theta[j] for j in range(d)]

        scale = 1.0
        if len(thetas_hist) >= 4:
            j_vec = [
                thetas_hist[-1][j]
                - 3.0 * thetas_hist[-2][j]
                + 3.0 * thetas_hist[-3][j]
                - thetas_hist[-4][j]
                for j in range(d)
            ]
            raw_j = _vec_norm(j_vec)
            sig_raw = raw_j / (math.sqrt(20.0) * max(lr, 1e-6))
            # Dimensionless Parseval-normalized UniversalJerk vs causal median baseline
            base_med = statistics.median(jerk_hist[-20:]) if len(jerk_hist) >= 6 else max(raw_j, 1e-9)
            j_norm = raw_j / max(base_med, 1e-9)
            jerk_hist.append(raw_j)

            if arm == "Baseline_AdamW":
                scale = 1.0
            elif arm == "Killed_Permanent_D3_JerkBrake":
                scale = 1.0 / (1.0 + damper * sig_raw)
            elif arm == "Candidate_Permanent_UnivJerk_NormBrake":
                scale = 1.0 / (1.0 + damper * j_norm)
            elif arm == "Candidate_PhasicGated_UnivJerk_Brake":
                if j_norm > gate_tau:
                    scale = 1.0 / (1.0 + damper * (j_norm - gate_tau))
                else:
                    scale = 1.0
            else:
                raise TournamentVerificationError("ERR_UNKNOWN_MATCH_C_ARM", f"unknown arm {arm!r}")

        theta = [theta[j] - (lr * scale) * u[j] for j in range(d)]
        tn = _vec_norm(theta)
        if tn > 50.0:
            collapsed = True
            theta = [x * (50.0 / tn) for x in theta]
        thetas_hist.append(list(theta))
        if len(thetas_hist) > 6:
            thetas_hist.pop(0)

    if quadratic_null:
        final_obj = 0.5 * sum(h_diag[j] * theta[j] * theta[j] for j in range(d))
        return {"final_loss": final_obj, "peak_gnorm": peak_gnorm, "collapsed": collapsed}

    final_reward = statistics.fmean(_sigmoid(_vec_dot(ws[i], theta) + biases[i]) for i in range(len(ws)))
    return {"final_reward": final_reward, "peak_gnorm": peak_gnorm, "collapsed": collapsed}


def _eval_multiscale_phasic_d3(seed: int, fixed_raw_thr: float, norm_d1_thr: float, norm_d3_thr: float) -> dict[str, Any]:
    """C1: Multi-scale Phasic D^3 kink detection across 6 orders of magnitude gamma in [1e-3, 1e3]."""
    scales = (1e-3, 1e-2, 1e-1, 1.0, 1e2, 1e3)
    rng = random.Random(seed * 4099 + 17)
    n_steps = 80
    warmup = 20

    def detect_scores(seq: list[float], mode: str) -> list[float]:
        scores: list[float] = []
        if mode == "raw_d3":
            for t in range(3, len(seq)):
                scores.append(abs(seq[t] - 3.0 * seq[t - 1] + 3.0 * seq[t - 2] - seq[t - 3]))
            return scores
        if mode == "norm_d1":
            d1s = [abs(seq[t] - seq[t - 1]) for t in range(1, len(seq))]
            med = max(statistics.median(d1s[:warmup]), 1e-15)
            return [x / med for x in d1s[2:]]
        # UniversalJerk scale-invariant Parseval-normalized |Delta^3| / (1.4826 * MAD(Delta^3_warmup))
        d3s = [abs(seq[t] - 3.0 * seq[t - 1] + 3.0 * seq[t - 2] - seq[t - 3]) for t in range(3, len(seq))]
        warm = d3s[:warmup]
        med = statistics.median(warm)
        mad = statistics.median([abs(x - med) for x in warm])
        scale_est = max(1.4826 * mad, 0.6745 * med, 1e-15)
        return [x / scale_est for x in d3s]

    tp = {"raw_d3": 0, "norm_d1": 0, "univ_jerk": 0}
    fp = {"raw_d3": 0, "norm_d1": 0, "univ_jerk": 0}
    tot = len(scales)

    for gamma in scales:
        a = rng.uniform(0.02, 0.06) * gamma
        b = rng.uniform(-0.2, 0.2) * gamma
        c = rng.uniform(-1.0, 1.0) * gamma
        noise = 0.008 * gamma
        t_kink = rng.randint(35, 55)
        kink_amp = 0.12 * gamma  # C^1 quadratic kink onset (d3 jumps by 2*kink_amp at t_kink!)

        # Positive episode: smooth quadratic + C^1 kink at t_kink
        sig_pos = [
            a * t * t + b * t + c + (kink_amp * ((t - t_kink) ** 2) if t > t_kink else 0.0) + rng.gauss(0.0, noise)
            for t in range(n_steps)
        ]
        # Matched stationary quadratic null (no kink)
        sig_null = [a * t * t + b * t + c + rng.gauss(0.0, noise) for t in range(n_steps)]

        for mode, thr in (("raw_d3", fixed_raw_thr), ("norm_d1", norm_d1_thr), ("univ_jerk", norm_d3_thr)):
            sc_pos = detect_scores(sig_pos, mode)
            sc_null = detect_scores(sig_null, mode)
            # Trigger strictly in detection window [t_kink - 3, t_kink + 4] and NOT before t_kink - 3
            pre_max = max(sc_pos[warmup : t_kink - 3])
            win_max = max(sc_pos[t_kink - 3 : t_kink + 5])
            if win_max >= thr and pre_max < thr:
                tp[mode] += 1
            if max(sc_null[warmup:]) >= thr:
                fp[mode] += 1

    # Degree-<=2 solo slow ramp test (exact ker(Delta^3) check + golden-anchor guard)
    ramp_pure = [0.05 * t * t + 0.1 * t + 1.0 for t in range(n_steps)]
    d3_ramp_max = max(abs(ramp_pure[t] - 3.0 * ramp_pure[t - 1] + 3.0 * ramp_pure[t - 2] - ramp_pure[t - 3]) for t in range(3, n_steps))
    anchor_caught = abs(ramp_pure[-1] - ramp_pure[0]) > 10.0

    def f1(m: str) -> float:
        prec = tp[m] / float(max(tp[m] + fp[m], 1))
        rec = tp[m] / float(tot)
        return (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0.0 else 0.0

    return {
        "tp": tp,
        "fp": fp,
        "f1": {m: round(f1(m), 6) for m in ("raw_d3", "norm_d1", "univ_jerk")},
        "ker_d3_ramp_max_response": round(d3_ramp_max, 12),
        "golden_anchor_catches_deg2_ramp": anchor_caught,
    }


def run_match_c_blind_tournament() -> dict[str, Any]:
    """15-seed blind tournament for Match C (C1 multi-scale Phasic D^3 + C2 1A-ii cold-start brake)."""
    # 1. Calibrate C1 thresholds strictly on disjoint CAL_SEED=99 at unit scale gamma=1.0
    cal_rng = random.Random(CAL_SEED * 313 + 7)
    raw_null_max: list[float] = []
    d1_null_max: list[float] = []
    uj_null_max: list[float] = []
    for _ in range(30):
        a = cal_rng.uniform(0.02, 0.06)
        b = cal_rng.uniform(-0.2, 0.2)
        c = cal_rng.uniform(-1.0, 1.0)
        seq = [a * t * t + b * t + c + cal_rng.gauss(0.0, 0.008) for t in range(80)]
        d3s = [abs(seq[t] - 3.0 * seq[t - 1] + 3.0 * seq[t - 2] - seq[t - 3]) for t in range(3, 80)]
        d1s = [abs(seq[t] - seq[t - 1]) for t in range(1, 80)]
        raw_null_max.append(max(d3s[20:]))
        d1_med = max(statistics.median(d1s[:20]), 1e-15)
        d1_null_max.append(max(x / d1_med for x in d1s[22:]))
        w = d3s[:20]
        med = statistics.median(w)
        mad = statistics.median([abs(x - med) for x in w])
        sc = max(1.4826 * mad, 0.6745 * med, 1e-15)
        uj_null_max.append(max(x / sc for x in d3s[20:]))

    fixed_raw_thr = max(raw_null_max) * 1.15
    norm_d1_thr = max(d1_null_max) * 1.15
    norm_d3_thr = max(uj_null_max) * 1.15

    # Run C1 on all 15 blind seeds
    c1_per_seed: dict[str, Any] = {}
    c1_wins_vs_raw = 0
    c1_wins_vs_d1 = 0
    for s in BLIND_SEEDS:
        r = _eval_multiscale_phasic_d3(s, fixed_raw_thr, norm_d1_thr, norm_d3_thr)
        c1_per_seed[str(s)] = r
        if r["f1"]["univ_jerk"] > r["f1"]["raw_d3"]:
            c1_wins_vs_raw += 1
        if r["f1"]["univ_jerk"] > r["f1"]["norm_d1"]:
            c1_wins_vs_d1 += 1

    # 2. Calibrate C2 (authentic 1A-ii cold-start brake) strictly on disjoint CAL_SEED=99
    c2_arms = (
        "Baseline_AdamW",
        "Killed_Permanent_D3_JerkBrake",
        "Candidate_Permanent_UnivJerk_NormBrake",
        "Candidate_PhasicGated_UnivJerk_Brake",
    )
    lr_grid = (0.18, 0.30, 0.45)
    arm_grids: dict[str, list[tuple[float, float]]] = {
        "Baseline_AdamW": [(0.0, 0.0)],
        "Killed_Permanent_D3_JerkBrake": [(0.40, 0.0), (1.00, 0.0), (2.50, 0.0)],
        "Candidate_Permanent_UnivJerk_NormBrake": [(0.25, 0.0), (0.60, 0.0), (1.50, 0.0)],
        "Candidate_PhasicGated_UnivJerk_Brake": [(0.50, 2.0), (1.00, 2.5), (2.00, 3.0), (1.00, 3.5)],
    }
    locked_c2: dict[str, dict[str, float]] = {}
    for arm in c2_arms:
        best_sc = -1e18
        best_cfg = {"lr": lr_grid[0], "damper": arm_grids[arm][0][0], "gate_tau": arm_grids[arm][0][1]}
        for lr in lr_grid:
            for damp, tau in arm_grids[arm]:
                rews: list[float] = []
                cols = 0
                for sub in range(8):
                    res = _run_garl_cold_start_optimizer(CAL_SEED * 100 + sub, arm, lr, damp, tau, quadratic_null=False)
                    rews.append(res["final_reward"])
                    if res["collapsed"]:
                        cols += 1
                sc = statistics.fmean(rews) - 0.15 * (cols / 8.0)
                if sc > best_sc:
                    best_sc = sc
                    best_cfg = {"lr": lr, "damper": damp, "gate_tau": tau}
        locked_c2[arm] = best_cfg

    # Evaluate C2 across all 15 blind seeds on BOTH 1A-ii cold-start AND T=0 quadratic white-noise null
    c2_cold: dict[str, list[dict[str, Any]]] = {a: [] for a in c2_arms}
    c2_quad: dict[str, list[dict[str, Any]]] = {a: [] for a in c2_arms}
    for s in BLIND_SEEDS:
        for arm in c2_arms:
            cfg = locked_c2[arm]
            c2_cold[arm].append(
                _run_garl_cold_start_optimizer(s, arm, cfg["lr"], cfg["damper"], cfg["gate_tau"], quadratic_null=False)
            )
            c2_quad[arm].append(
                _run_garl_cold_start_optimizer(s, arm, cfg["lr"], cfg["damper"], cfg["gate_tau"], quadratic_null=True)
            )

    def summarize_c2(arm: str) -> dict[str, Any]:
        rew_wins = sum(
            1
            for i in range(len(BLIND_SEEDS))
            if c2_cold[arm][i]["final_reward"] > c2_cold["Baseline_AdamW"][i]["final_reward"]
        )
        gn_wins = sum(
            1
            for i in range(len(BLIND_SEEDS))
            if c2_cold[arm][i]["peak_gnorm"] < c2_cold["Baseline_AdamW"][i]["peak_gnorm"]
        )
        joint_wins = sum(
            1
            for i in range(len(BLIND_SEEDS))
            if (
                c2_cold[arm][i]["final_reward"] > c2_cold["Baseline_AdamW"][i]["final_reward"]
                and c2_cold[arm][i]["peak_gnorm"] < c2_cold["Baseline_AdamW"][i]["peak_gnorm"]
            )
        )
        adam_q = statistics.fmean(x["final_loss"] for x in c2_quad["Baseline_AdamW"])
        arm_q = statistics.fmean(x["final_loss"] for x in c2_quad[arm])
        quad_tax = (arm_q - adam_q) / max(adam_q, 1e-12)
        return {
            "locked_cfg": locked_c2[arm],
            "mean_final_reward": round(statistics.fmean(x["final_reward"] for x in c2_cold[arm]), 6),
            "mean_peak_gnorm": round(statistics.fmean(x["peak_gnorm"] for x in c2_cold[arm]), 4),
            "collapse_count": sum(1 for x in c2_cold[arm] if x["collapsed"]),
            "rew_wins_vs_adamw": rew_wins,
            "gnorm_wins_vs_adamw": gn_wins,
            "joint_rew_and_gnorm_wins_vs_adamw": joint_wins,
            "quad_null_mean_loss": round(arm_q, 6),
            "quad_null_tax_vs_adamw": round(quad_tax, 6),
        }

    c2_summary = {a: summarize_c2(a) for a in c2_arms}

    # Strict preregistered KG-3 check:
    # Full resurrection of kill:d3_cold_start_permanent_brake requires C1 >= 12/15 AND
    # C2 (permanent OR phasic-gated) beats tuned AdamW on BOTH reward & peak_gnorm in >= 12/15 blind seeds
    # AND quad_null_tax <= 0.02!
    c1_pass = c1_wins_vs_raw >= MIN_BLIND_WINS and c1_wins_vs_d1 >= MIN_BLIND_WINS
    perm_resurrects = (
        c2_summary["Candidate_Permanent_UnivJerk_NormBrake"]["joint_rew_and_gnorm_wins_vs_adamw"] >= MIN_BLIND_WINS
        and c2_summary["Candidate_Permanent_UnivJerk_NormBrake"]["quad_null_tax_vs_adamw"] <= 0.02
    )
    gated_resurrects = (
        c2_summary["Candidate_PhasicGated_UnivJerk_Brake"]["joint_rew_and_gnorm_wins_vs_adamw"] >= MIN_BLIND_WINS
        and c2_summary["Candidate_PhasicGated_UnivJerk_Brake"]["quad_null_tax_vs_adamw"] <= 0.02
    )
    kg3_pass = c1_pass and (perm_resurrects or gated_resurrects)

    return {
        "c1_multiscale_phasic": {
            "cal_thresholds": {
                "fixed_raw_d3": round(fixed_raw_thr, 6),
                "norm_d1": round(norm_d1_thr, 6),
                "univ_jerk_d3": round(norm_d3_thr, 6),
            },
            "blind_wins_vs_raw_d3": c1_wins_vs_raw,
            "blind_wins_vs_norm_d1": c1_wins_vs_d1,
            "mean_f1_raw_d3": round(statistics.fmean(c1_per_seed[str(s)]["f1"]["raw_d3"] for s in BLIND_SEEDS), 6),
            "mean_f1_norm_d1": round(statistics.fmean(c1_per_seed[str(s)]["f1"]["norm_d1"] for s in BLIND_SEEDS), 6),
            "mean_f1_univ_jerk": round(statistics.fmean(c1_per_seed[str(s)]["f1"]["univ_jerk"] for s in BLIND_SEEDS), 6),
            "c1_pass": c1_pass,
        },
        "c2_garl_cold_start_resurrection": c2_summary,
        "perm_brake_resurrects": perm_resurrects,
        "phasic_gated_resurrects": gated_resurrects,
        "kg3_pass": kg3_pass,
        "verdict": "PROMOTE" if kg3_pass else "HONEST_KILL",
    }


# =============================================================================
# MATCH D — 15-SEED BLIND TOURNAMENT: 5-DESIGN + Q5 -> CATAGLYPHIS
# (D1: Authentic kill:qsa_zero_shot_cataglyphis; D2: Quantized T^4/S^3 Navigation)
# =============================================================================


def _fwht_inplace(vec: list[float]) -> list[float]:
    """Normalized Sylvester Hadamard transform (length must be power of 2)."""
    n = len(vec)
    out = list(vec)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                u = out[j]
                v = out[j + h]
                out[j] = u + v
                out[j + h] = u - v
        h *= 2
    inv_s = 1.0 / math.sqrt(float(n))
    return [x * inv_s for x in out]


_D4_ROOTS_FLOAT: tuple[tuple[float, float, float, float], ...] = tuple(
    (float(a), float(b), float(c), float(d)) for a, b, c, d in exact_q_build_d4_roots()
)


def _quantize_d4_block(v4: Sequence[float], clip: float = 1.6) -> tuple[float, float, float, float]:
    """Quantize 4D vector onto scaled D4 24-cell spherical 5-design:
    24 roots (5 bits) + strictly quantized 4-bit unsigned scale (4 bits) = 9 bits / 4D = 2.25 bpw."""
    norm = math.sqrt(v4[0] * v4[0] + v4[1] * v4[1] + v4[2] * v4[2] + v4[3] * v4[3])
    if norm < 1e-12:
        return (0.0, 0.0, 0.0, 0.0)
    best_r = _D4_ROOTS_FLOAT[0]
    best_ip = -1e18
    for r in _D4_ROOTS_FLOAT:
        ip = v4[0] * r[0] + v4[1] * r[1] + v4[2] * r[2] + v4[3] * r[3]
        if ip > best_ip:
            best_ip = ip
            best_r = r
    # Optimal projection coefficient alpha = <v, r> / ||r||^2 = best_ip / 2.0
    alpha_max = max(clip, 1e-9)
    alpha_raw = max(0.0, min(alpha_max, best_ip * 0.5))
    # Strictly quantize alpha to 4-bit unsigned integer level in {0..15} (4 bits)
    q_lvl = int(round((alpha_raw / alpha_max) * 15.0))
    q_lvl = max(0, min(15, q_lvl))
    alpha_q = (float(q_lvl) / 15.0) * alpha_max
    return (alpha_q * best_r[0], alpha_q * best_r[1], alpha_q * best_r[2], alpha_q * best_r[3])


def _quantize_z1_int2_asym(vec: Sequence[float], clip: float) -> list[float]:
    """Matched bit-budget (~2.25 bpw) naive asymmetric Z^1 2-bit uniform [-2..1] quantization."""
    step = clip / 1.5
    out: list[float] = []
    for x in vec:
        q = int(math.floor(x / max(step, 1e-12) + 0.5))
        q = max(-2, min(1, q))
        out.append(float(q) * step)
    return out


def _quantize_z1_int4_asym(vec: Sequence[float], clip: float) -> list[float]:
    """Naive asymmetric Z^1 INT4 [-8..7] uniform quantization (4.0 bpw, exact cubic bias -512)."""
    step = clip / 7.5
    out: list[float] = []
    for x in vec:
        q = int(math.floor(x / max(step, 1e-12) + 0.5))
        q = max(-8, min(7, q))
        out.append(float(q) * step)
    return out


def _quantize_z1_q4_sym(vec: Sequence[float], clip: float) -> list[float]:
    """Symmetric Z^1 4-bit uniform quantization [-7..7] (4.0 bpw) without Hadamard/5-design."""
    step = clip / 7.0
    out: list[float] = []
    for x in vec:
        q = int(round(x / max(step, 1e-12)))
        q = max(-7, min(7, q))
        out.append(float(q) * step)
    return out


def _quantize_d4_h_vec(vec: Sequence[float], clip: float = 1.6) -> list[float]:
    """Apply Hadamard H_d + block-4 D4 spherical 5-design (2.25 bpw) + inverse H_d."""
    rot = _fwht_inplace(list(vec))
    qrot: list[float] = []
    for i in range(0, len(rot), 4):
        qrot.extend(_quantize_d4_block(rot[i : i + 4], clip=clip))
    return _fwht_inplace(qrot)


def _eval_d1_zeroshot_qsa_cataglyphis(seed: int) -> dict[str, Any]:
    """D1: Authentic zero-shot QSA Cataglyphis ring (Q4b) vs Q0 & Q5-D4 (no Cataglyphis) on frozen MQA."""
    rng = random.Random(seed * 6131 + 29)
    n_blk = 64
    d = 32
    k_budget = 16
    n_queries = 12
    # Dense background direction (causes hard-distractor failure on pretrained MQA)
    bg = [rng.gauss(0.0, 1.0) for _ in range(d)]
    bg_n = _vec_norm(bg)
    bg = [x / bg_n for x in bg]

    # Build 64 compressed block keys: 8 needles (one per cyclic Cataglyphis phase 0..7) + 56 background blocks
    needle_idx = [4 + 7 * ph for ph in range(8)]
    block_phase = [b % 8 for b in range(n_blk)]
    k_fp32: list[list[float]] = []
    v_mat: list[list[float]] = []
    needle_dirs: list[list[float]] = []
    for _ in range(8):
        nd = [rng.gauss(0.0, 1.0) for _ in range(d)]
        # Orthogonalize needle against background
        proj = _vec_dot(nd, bg)
        nd = [nd[j] - proj * bg[j] for j in range(d)]
        nd_n = _vec_norm(nd)
        needle_dirs.append([x / nd_n for x in nd])

    for b in range(n_blk):
        if b in needle_idx:
            ph = needle_idx.index(b)
            block_phase[b] = ph
            vec = [2.6 * needle_dirs[ph][j] + 0.15 * rng.gauss(0.0, 1.0) for j in range(d)]
        else:
            vec = [1.4 * bg[j] + 0.35 * rng.gauss(0.0, 1.0) for j in range(d)]
        k_fp32.append(vec)
        v_mat.append([rng.gauss(0.0, 1.0) for _ in range(8)])

    # Quantized key banks: Z^1 INT4 vs D4 5-Design + H32 (Q5)
    amax_k = max(abs(x) for row in k_fp32 for x in row)
    k_z1 = [_quantize_z1_int4_asym(row, amax_k) for row in k_fp32]
    k_d4 = [_quantize_d4_h_vec(row, clip=amax_k * 1.5) for row in k_fp32]

    # Cataglyphis T^4 toroidal phase encodings per block [n_blk, 8]
    ring_k: list[list[float]] = []
    for b in range(n_blk):
        ang = (2.0 * math.pi / 8.0) * float(block_phase[b])
        feats: list[float] = []
        for freq in range(1, 5):
            feats.append(math.cos(freq * ang))
            feats.append(math.sin(freq * ang))
        ring_k.append(feats)

    def attn_out(q: list[float], scores: list[float], top_k: int) -> tuple[list[float], list[int]]:
        order = sorted(range(n_blk), key=lambda i: (-scores[i], i))[:top_k]
        logits = [_vec_dot(q, k_fp32[i]) / math.sqrt(float(d)) for i in order]
        m = max(logits)
        exps = [math.exp(x - m) for x in logits]
        s_e = sum(exps)
        out = [0.0] * 8
        for idx_pos, b_i in enumerate(order):
            w = exps[idx_pos] / s_e
            for j in range(8):
                out[j] += w * v_mat[b_i][j]
        return out, order

    def eval_query_set(hard_distractor: bool) -> dict[str, dict[str, float]]:
        arms = (
            "Q0_FP32_Pretrained_MQA",
            "Q5_D4_5Design_NoCataglyphis",
            "Q4b_ZeroShot_Cataglyphis_Z1",
            "Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA",
        )
        l2_errs = {a: [] for a in arms}
        recalls = {a: [] for a in arms}

        for qi in range(n_queries):
            ph = qi % 8
            target_b = needle_idx[ph]
            if hard_distractor:
                # Query strongly correlated with dense background distractor + weaker needle signal
                q = [1.0 * needle_dirs[ph][j] + 2.8 * bg[j] + 0.1 * rng.gauss(0.0, 1.0) for j in range(d)]
            else:
                q = [2.4 * needle_dirs[ph][j] + 0.15 * rng.gauss(0.0, 1.0) for j in range(d)]

            # Dense exact reference output across all blocks
            dense_out, _ = attn_out(q, [1.0] * n_blk, n_blk)
            dense_norm = max(_vec_norm(dense_out), 1e-9)

            # Uncalibrated zero-shot Cataglyphis ring summary added directly onto pretrained scores (authentic Q4b!)
            # Frozen pretrained query does NOT have a learned projection to ring_k, so zero-shot uses
            # raw uncalibrated query-slice inner product with ring_k (as in probe_qwen4_qsa_indexer.py Q4b!)
            q_ring_raw = q[:8]
            q_ring_n = max(_vec_norm(q_ring_raw), 1e-9)
            q_ring_u = [x / q_ring_n for x in q_ring_raw]
            ring_bonus = [0.35 * _vec_dot(q_ring_u, ring_k[b]) for b in range(n_blk)]

            sc_q0 = [max(0.0, _vec_dot(q, k_fp32[b])) / math.sqrt(float(d)) for b in range(n_blk)]
            sc_q5 = [max(0.0, _vec_dot(q, k_d4[b])) / math.sqrt(float(d)) for b in range(n_blk)]
            sc_q4b = [max(0.0, _vec_dot(q, k_z1[b])) / math.sqrt(float(d)) + ring_bonus[b] for b in range(n_blk)]
            sc_cand = [max(0.0, _vec_dot(q, k_d4[b])) / math.sqrt(float(d)) + ring_bonus[b] for b in range(n_blk)]

            for arm_name, sc in (
                ("Q0_FP32_Pretrained_MQA", sc_q0),
                ("Q5_D4_5Design_NoCataglyphis", sc_q5),
                ("Q4b_ZeroShot_Cataglyphis_Z1", sc_q4b),
                ("Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA", sc_cand),
            ):
                out_v, top_idx = attn_out(q, sc, k_budget)
                err = _vec_norm([out_v[j] - dense_out[j] for j in range(8)]) / dense_norm
                l2_errs[arm_name].append(err)
                recalls[arm_name].append(1.0 if target_b in top_idx else 0.0)

        return {
            a: {
                "mean_l2": round(statistics.fmean(l2_errs[a]), 6),
                "needle_recall": round(statistics.fmean(recalls[a]), 6),
            }
            for a in arms
        }

    return {"standard": eval_query_set(False), "hard_distractor": eval_query_set(True)}


def _eval_d2_quantized_cataglyphis_nav(seed: int) -> dict[str, Any]:
    """D2: Quantized Cataglyphis S^3/T^2 4D angular path integration (T=500) under strict <=2.25 bpw budget."""
    rng = random.Random(seed * 7331 + 43)
    t_steps = 500
    th1, th2 = rng.uniform(0.0, 2.0 * math.pi), rng.uniform(0.0, 2.0 * math.pi)
    clip = 1.25  # fixed dynamic range covering max 4D step velocity increment

    pos_true = [0.0, 0.0, 0.0, 0.0]
    pos_z1_2b_matched = [0.0, 0.0, 0.0, 0.0]
    pos_z1_q4_sym = [0.0, 0.0, 0.0, 0.0]
    pos_d4_q5 = [0.0, 0.0, 0.0, 0.0]

    for _ in range(t_steps):
        th1 += rng.gauss(0.07, 0.35)
        th2 += rng.gauss(-0.05, 0.35)
        spd = 0.8 + 0.35 * rng.random()
        dv = [
            spd * math.cos(th1) / math.sqrt(2.0),
            spd * math.sin(th1) / math.sqrt(2.0),
            spd * math.cos(th2) / math.sqrt(2.0),
            spd * math.sin(th2) / math.sqrt(2.0),
        ]
        # Matched bit-budget Z^1 2-bit asymmetric [-2..1] (2.0-2.25 bpw) vs 4.0 bpw Z^1 Q4 vs 2.25 bpw D4 5-design
        q_2b = _quantize_z1_int2_asym(dv, clip)
        q_sym = _quantize_z1_q4_sym(dv, clip)
        q_d4 = _quantize_d4_h_vec(dv, clip=clip)

        for j in range(4):
            pos_true[j] += dv[j]
            pos_z1_2b_matched[j] += q_2b[j]
            pos_z1_q4_sym[j] += q_sym[j]
            pos_d4_q5[j] += q_d4[j]

    # Matched stationary null (zero velocity -> all quantizers must yield 0 error)
    null_d4 = _quantize_d4_h_vec([0.0, 0.0, 0.0, 0.0], clip=clip)
    null_err = _vec_norm(null_d4)

    return {
        "homing_err_z1_int2_matched_bpw": round(_vec_norm([pos_z1_2b_matched[j] - pos_true[j] for j in range(4)]), 6),
        "homing_err_z1_q4_sym_4bpw": round(_vec_norm([pos_z1_q4_sym[j] - pos_true[j] for j in range(4)]), 6),
        "homing_err_d4_5design_q5_2p25bpw": round(_vec_norm([pos_d4_q5[j] - pos_true[j] for j in range(4)]), 6),
        "stationary_null_err_d4": round(null_err, 12),
    }


def run_match_d_blind_tournament() -> dict[str, Any]:
    """15-seed blind tournament for Match D (D1 zero-shot QSA Cataglyphis + D2 quantized T^4/S^3 nav)."""
    d1_per_seed: dict[str, Any] = {}
    d2_per_seed: dict[str, Any] = {}

    d1_cand_beats_q5_std = 0
    d1_cand_degrades_q5_std = 0
    d1_cand_beats_q0_hard = 0
    d2_wins_vs_matched_2b = 0
    d2_wins_vs_4b_sym = 0
    d2_null_regs = 0

    for s in BLIND_SEEDS:
        r1 = _eval_d1_zeroshot_qsa_cataglyphis(s)
        d1_per_seed[str(s)] = r1
        std = r1["standard"]
        hrd = r1["hard_distractor"]
        if std["Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA"]["mean_l2"] < std["Q5_D4_5Design_NoCataglyphis"]["mean_l2"]:
            d1_cand_beats_q5_std += 1
        if std["Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA"]["mean_l2"] > std["Q5_D4_5Design_NoCataglyphis"]["mean_l2"]:
            d1_cand_degrades_q5_std += 1
        if hrd["Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA"]["needle_recall"] > hrd["Q0_FP32_Pretrained_MQA"]["needle_recall"]:
            d1_cand_beats_q0_hard += 1

        r2 = _eval_d2_quantized_cataglyphis_nav(s)
        d2_per_seed[str(s)] = r2
        if r2["homing_err_d4_5design_q5_2p25bpw"] < r2["homing_err_z1_int2_matched_bpw"]:
            d2_wins_vs_matched_2b += 1
        if r2["homing_err_d4_5design_q5_2p25bpw"] < r2["homing_err_z1_q4_sym_4bpw"]:
            d2_wins_vs_4b_sym += 1
        if r2["stationary_null_err_d4"] > 1e-12:
            d2_null_regs += 1

    d1_resurrection_pass = (
        d1_cand_beats_q5_std >= MIN_BLIND_WINS
        and d1_cand_degrades_q5_std == 0
        and d1_cand_beats_q0_hard >= MIN_BLIND_WINS
    )
    d2_nav_pass = d2_wins_vs_matched_2b >= MIN_BLIND_WINS and d2_null_regs == 0
    kg4_pass = d1_resurrection_pass and d2_nav_pass

    return {
        "d1_zeroshot_qsa_resurrection": {
            "cand_beats_q5_nocat_std_l2": d1_cand_beats_q5_std,
            "cand_degrades_q5_nocat_std_l2": d1_cand_degrades_q5_std,
            "cand_beats_q0_hard_recall": d1_cand_beats_q0_hard,
            "mean_std_l2_q0": round(statistics.fmean(d1_per_seed[str(s)]["standard"]["Q0_FP32_Pretrained_MQA"]["mean_l2"] for s in BLIND_SEEDS), 6),
            "mean_std_l2_q5_nocat": round(statistics.fmean(d1_per_seed[str(s)]["standard"]["Q5_D4_5Design_NoCataglyphis"]["mean_l2"] for s in BLIND_SEEDS), 6),
            "mean_std_l2_q4b_z1": round(statistics.fmean(d1_per_seed[str(s)]["standard"]["Q4b_ZeroShot_Cataglyphis_Z1"]["mean_l2"] for s in BLIND_SEEDS), 6),
            "mean_std_l2_cand_5design_q5_zs": round(statistics.fmean(d1_per_seed[str(s)]["standard"]["Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA"]["mean_l2"] for s in BLIND_SEEDS), 6),
            "mean_hard_recall_q0": round(statistics.fmean(d1_per_seed[str(s)]["hard_distractor"]["Q0_FP32_Pretrained_MQA"]["needle_recall"] for s in BLIND_SEEDS), 6),
            "mean_hard_recall_cand": round(statistics.fmean(d1_per_seed[str(s)]["hard_distractor"]["Candidate_5Design_Q5_ZeroShot_Cataglyphis_QSA"]["needle_recall"] for s in BLIND_SEEDS), 6),
            "d1_resurrection_pass": d1_resurrection_pass,
        },
        "d2_quantized_cataglyphis_nav": {
            "blind_wins_vs_z1_int2_matched_bpw": d2_wins_vs_matched_2b,
            "blind_wins_vs_z1_q4_sym_4bpw": d2_wins_vs_4b_sym,
            "stationary_null_regressions": d2_null_regs,
            "mean_homing_err_z1_int2_matched_bpw": round(statistics.fmean(d2_per_seed[str(s)]["homing_err_z1_int2_matched_bpw"] for s in BLIND_SEEDS), 6),
            "mean_homing_err_z1_q4_sym_4bpw": round(statistics.fmean(d2_per_seed[str(s)]["homing_err_z1_q4_sym_4bpw"] for s in BLIND_SEEDS), 6),
            "mean_homing_err_d4_5design_q5_2p25bpw": round(statistics.fmean(d2_per_seed[str(s)]["homing_err_d4_5design_q5_2p25bpw"] for s in BLIND_SEEDS), 6),
            "d2_nav_pass": d2_nav_pass,
        },
        "kg4_pass": kg4_pass,
        "verdict": "PROMOTE" if kg4_pass else "HONEST_KILL",
    }


# =============================================================================
# 14 DOMAIN-VALID R5 NEGATIVE CONTROLS + SELF-AST HYGIENE VERIFIER
# =============================================================================


def _audit_self_ast_hygiene(script_path: Path) -> tuple[bool, dict[str, int]]:
    """Verify 0 bare asserts globally, and 0 floats / 0 ast.Div inside all exact-Q oracle/verifier defs."""
    src = strict_read_bytes_nofollow(script_path, "self_source").decode("utf-8", "strict")
    tree = ast.parse(src, filename=script_path.name)
    counts = {
        "global_bare_asserts": 0,
        "exact_q_fn_count": 0,
        "exact_q_ast_div": 0,
        "exact_q_float_literals": 0,
        "exact_q_float_calls": 0,
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            counts["global_bare_asserts"] += 1

    exact_prefixes = ("exact_q_", "verify_", "detreduce_127b_")
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name.startswith(exact_prefixes):
            counts["exact_q_fn_count"] += 1
            for sub in ast.walk(node):
                if isinstance(sub, ast.Div):
                    counts["exact_q_ast_div"] += 1
                elif isinstance(sub, ast.Constant) and isinstance(sub.value, float):
                    counts["exact_q_float_literals"] += 1
                elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "float":
                    counts["exact_q_float_calls"] += 1

    ok = (
        counts["global_bare_asserts"] == 0
        and counts["exact_q_fn_count"] >= 12
        and counts["exact_q_ast_div"] == 0
        and counts["exact_q_float_literals"] == 0
        and counts["exact_q_float_calls"] == 0
    )
    return ok, counts


def _expect_error_code(fn: Callable[[], Any], expected_code: str) -> tuple[bool, str]:
    try:
        fn()
    except TournamentVerificationError as exc:
        return exc.code == expected_code, exc.code
    return False, "NO_ERROR_RAISED"


def run_14_r5_negative_controls(w8_s: list[list[int]]) -> dict[str, Any]:
    """Run 14 domain-valid R5 negative controls hitting real verifiers with named error codes."""
    controls: list[dict[str, Any]] = []

    def _rec(cid: str, ok: bool, detail: str) -> None:
        require_ok(ok, f"ERR_R5_FAILED_{cid}", f"{cid}: {detail}")
        controls.append({"control_id": cid, "passed": True, "detail": detail})

    # R5_01: Match A — 1-way A-only variance on asymmetric matrix MUST fail swap symmetry!
    y_asym = [
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 1, 1, 1, 0, 0],
        [1, 1, 0, 0, 0, 0],
    ]
    y_swap = [[1 - y_asym[i][j] for i in range(6)] for j in range(6)]
    _, v1_ab, _, _ = exact_q_dyadic_two_way_variance(y_asym)
    _, v1_ba, _, _ = exact_q_dyadic_two_way_variance(y_swap)
    ok1, c1 = _expect_error_code(lambda: verify_dyadic_swap_symmetry_q(v1_ab, v1_ba), "ERR_DYADIC_SWAP_ASYMMETRY")
    _rec("R5_01_MATCH_A_ONE_WAY_SWAP_ASYMMETRY", ok1, f"code={c1} v1_ab={fmt_q(v1_ab)} v1_ba={fmt_q(v1_ba)}")

    # R5_02: Match A — IID variance substituted for correlated 25x25 dyadic matrix MUST fail closed!
    ok2, c2 = _expect_error_code(
        lambda: verify_dyadic_variance_conservation_q(
            Fraction(2, 625), Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), 25, 25
        ),
        "ERR_DYADIC_VARIANCE_UNDERESTIMATE",
    )
    _rec("R5_02_MATCH_A_IID_VARIANCE_UNDERESTIMATE", ok2, f"code={c2} iid=2/625 < true=2/25")

    # R5_03: Match A — HALO PacedWhiteCircleGate rate > 5 ev/s (#327) MUST fail closed!
    ok3, c3 = _expect_error_code(
        lambda: verify_halo_gate_budget_q(Fraction(6, 1), Fraction(2, 1), "full", 0, 500_000_000),
        "ERR_HALO_RATE_CAP_EXCEEDED",
    )
    _rec("R5_03_MATCH_A_PACED_GATE_RATE_EXCEEDED", ok3, f"code={c3} rate=6/1 > 5/1")

    # R5_04: Match A — HALO tool_calls with role='user' (#322) MUST fail closed!
    ok4, c4 = _expect_error_code(
        lambda: verify_halo_messages_q([{"role": "user", "content": "hi", "tool_calls": [{"id": "1"}]}]),
        "ERR_HALO_TOOLCALL_ROLE_MISMATCH",
    )
    _rec("R5_04_MATCH_A_ROLE_TOOLCALL_VIOLATION", ok4, f"code={c4}")

    # R5_05: Match B — Real float64 permutation drift on MaleCNS W8_s cancellation MUST fail closed!
    c_mag = 1e20
    s_perm_a = (c_mag + float(w8_s[0][0])) - c_mag
    s_perm_b = (c_mag - c_mag) + float(w8_s[0][0])
    ok5, c5 = _expect_error_code(
        lambda: verify_detreduce_permutation_invariance_q([s_perm_a, s_perm_b]),
        "ERR_PERMUTATION_DRIFT_DETECTED",
    )
    _rec("R5_05_MATCH_B_PERMUTATION_DRIFT_DETECTED", ok5, f"code={c5} perm_a={s_perm_a} perm_b={s_perm_b}")

    # R5_06: Match B — Real S174 williams_23727 magnitude 2^1000 MUST fail 127b overflow guard!
    ok6, c6 = _expect_error_code(
        lambda: detreduce_127b_checked_add((0, 0), 1 << 1000),
        "ERR_DETREDUCE_127B_OVERFLOW",
    )
    _rec("R5_06_MATCH_B_127B_GALACTIC_OVERFLOW_REJECTED", ok6, f"code={c6} bit_length=1001 > 126")

    # R5_07: Match B — Real MaleCNS S102 W8_s non-Abelian commutator MUST fail Abelian check!
    ok7, c7 = _expect_error_code(
        lambda: verify_abelian_commutation_q(w8_s),
        "ERR_NON_ABELIAN_COMMUTATOR_NONZERO",
    )
    _rec("R5_07_MATCH_B_S102_NON_ABELIAN_COMMUTATOR_REJECTED", ok7, f"code={c7}")

    # R5_08: Match C — Degree-2 slow ramp u(t)=3t^2+5t+7 MUST trigger ker(Delta^3) nullspace blindness!
    ramp_seq = [3 * t * t + 5 * t + 7 for t in range(15)]
    ok8, c8 = _expect_error_code(
        lambda: verify_d3_detects_ramp_without_anchor_q(ramp_seq),
        "ERR_KER_D3_QUAD_NULLSPACE_BLIND",
    )
    _rec("R5_08_MATCH_C_QUAD_NULLSPACE_BLINDNESS_DETECTED", ok8, f"code={c8}")

    # R5_09: Match C — UniversalJerkConservation Theorem 8 Parseval white-noise penalty at alpha=1/3!
    ok9, c9 = _expect_error_code(
        lambda: verify_no_whitenoise_obstruction_q(1, 3),
        "ERR_PARSEVAL_WHITENOISE_OBSTRUCTION",
    )
    _rec("R5_09_MATCH_C_PARSEVAL_WHITENOISE_PENALTY_DETECTED", ok9, f"code={c9} alpha=1/3")

    # R5_10: Match C — Raw fixed-threshold D^3 on 10^-3 scaled C^1 kink MUST trigger scale collapse!
    ok10, c10 = _expect_error_code(
        lambda: verify_fixed_threshold_scale_invariance_q(Fraction(2, 1000), Fraction(1, 10)),
        "ERR_SCALE_THRESHOLD_COLLAPSE",
    )
    _rec("R5_10_MATCH_C_RAW_UNNORMALIZED_SCALE_COLLAPSE", ok10, f"code={c10} |D3|=2/1000 < thr=1/10")

    # R5_11: Match D — Asymmetric Z^1 INT4 [-8..7] codebook embedded in 4D MUST fail cubic bias check!
    int4_4d = [(x, 0, 0, 0) for x in range(-8, 8)]
    ok11, c11 = _expect_error_code(
        lambda: verify_spherical_5design_exact_q(int4_4d, ((1, 0, 0, 0),)),
        "ERR_NONZERO_CUBIC_BIAS_D3",
    )
    _rec("R5_11_MATCH_D_Z1_INT4_CUBIC_BIAS_REJECTED", ok11, f"code={c11} m3=-512")

    # R5_12: Match D — 4D cross-polytope (±e_i, 8 pts: symmetric 3-design, NOT 5-design!) MUST fail 4th-moment isotropy!
    cross_4d = [
        (1, 0, 0, 0), (-1, 0, 0, 0),
        (0, 1, 0, 0), (0, -1, 0, 0),
        (0, 0, 1, 0), (0, 0, -1, 0),
        (0, 0, 0, 1), (0, 0, 0, -1),
    ]
    ok12, c12 = _expect_error_code(
        lambda: verify_spherical_5design_exact_q(cross_4d, ((1, 0, 0, 0), (1, 1, 1, 1))),
        "ERR_4TH_MOMENT_ANISOTROPIC",
    )
    _rec("R5_12_MATCH_D_ANISOTROPIC_4TH_MOMENT_REJECTED", ok12, f"code={c12} cross_polytope_is_3design_not_5design")

    # R5_13: Match D — Orthogonal uncalibrated zero-shot Cataglyphis ring injection MUST fail basis alignment!
    ok13, c13 = _expect_error_code(
        lambda: verify_zeroshot_basis_alignment_q((1, 0, 1, 0, 0, 0, 0, 0), (0, 1, 0, -1, 1, 0, 0, 1)),
        "ERR_PRETRAINED_BASIS_MISALIGNMENT",
    )
    _rec("R5_13_MATCH_D_ZERO_SHOT_BASIS_MISALIGNMENT", ok13, f"code={c13}")

    # R5_14: Strict JSON parsing (bool-as-int, dup-key, NaN, CRLF) + Self-AST exact-Q hygiene!
    ok_bool, c_bool = _expect_error_code(lambda: _strict_int(True, "r5_bool"), "ERR_TYPE_INT_REQUIRED")
    ok_dup, c_dup = _expect_error_code(lambda: parse_strict_json_bytes(b'{"a":1,"a":2}\n', "r5_dup"), "ERR_DUPLICATE_JSON_KEY")
    ok_nan, c_nan = _expect_error_code(lambda: parse_strict_json_bytes(b'{"a":NaN}\n', "r5_nan"), "ERR_NONFINITE_JSON")
    ok_crlf, c_crlf = _expect_error_code(lambda: parse_strict_json_bytes(b'{"a":1}\r\n', "r5_crlf"), "ERR_CRLF_FORBIDDEN")
    ast_ok, ast_counts = _audit_self_ast_hygiene(Path(__file__).resolve())
    _rec(
        "R5_14_STRICT_JSON_AND_SELF_AST_HYGIENE",
        ok_bool and ok_dup and ok_nan and ok_crlf and ast_ok,
        f"bool={c_bool} dup={c_dup} nan={c_nan} crlf={c_crlf} ast={ast_counts}",
    )

    return {
        "r5_controls_passed": len(controls),
        "r5_controls_total": len(controls),
        "all_passed": len(controls) == 14,
        "controls": controls,
    }


def run_full_tournament() -> dict[str, Any]:
    # Pin-check preregistration & real MaleCNS S102 anchor file before running
    prereg_raw = strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(PREREG_REL), "prereg")
    prereg_sha = sha256_bytes(prereg_raw)
    _ = parse_strict_json_bytes(prereg_raw, "prereg")

    s102_raw = strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(S102_ANCHOR_REL), "s102_anchor")
    s102_sha = sha256_bytes(s102_raw)
    require_ok(
        s102_sha == S102_ANCHOR_EXPECTED_SHA256,
        "ERR_S102_ANCHOR_PIN_MISMATCH",
        f"got {s102_sha}, expected {S102_ANCHOR_EXPECTED_SHA256}",
    )
    s102_obj = parse_strict_json_bytes(s102_raw, "s102_anchor")["payload"]
    w8_s = s102_obj["functional_supergraph_8x8"]["dale_signed_synapses_8x8"]
    w6_s = s102_obj["central_complex_core_6x6"]["dale_signed_synapses_6x6"]

    # 1. Exact-Q Oracles (0 floats, 0 ast.Div)
    oq_a = exact_q_match_a_oracle()
    oq_b = exact_q_match_b_oracle(w8_s, w6_s)
    oq_c = exact_q_match_c_oracle()
    oq_d = exact_q_match_d_oracle()

    # 2. 15-Seed Blind Tournaments
    res_a = run_match_a_blind_tournament()
    res_b = run_match_b_blind_tournament(w8_s, w6_s)
    res_c = run_match_c_blind_tournament()
    res_d = run_match_d_blind_tournament()

    # 3. 14 Domain-Valid R5 Negative Controls + Self-AST Hygiene
    r5 = run_14_r5_negative_controls(w8_s)

    verdicts = {
        "MATCH_A": res_a["verdict"],
        "MATCH_B": res_b["verdict"],
        "MATCH_C": res_c["verdict"],
        "MATCH_D": res_d["verdict"],
    }
    promoted_count = sum(1 for v in verdicts.values() if v == "PROMOTE")
    killed_count = sum(1 for v in verdicts.values() if v == "HONEST_KILL")
    precision_q = Fraction(promoted_count, 4)

    payload = {
        "schema": "aletheia.braid_tournament_w1.results.v1",
        "experiment_id": "EXP-BRAID-TOURNAMENT-W1",
        "prereg_sha256": prereg_sha,
        "s102_anchor_sha256": s102_sha,
        "cal_seed": CAL_SEED,
        "blind_seeds": list(BLIND_SEEDS),
        "verdicts": verdicts,
        "promoted_count": promoted_count,
        "killed_count": killed_count,
        "empirical_precision_q": fmt_q(precision_q),
        "exact_q_oracles": {
            "MATCH_A": oq_a,
            "MATCH_B": oq_b,
            "MATCH_C": oq_c,
            "MATCH_D": oq_d,
        },
        "blind_tournament": {
            "MATCH_A": res_a,
            "MATCH_B": res_b,
            "MATCH_C": res_c,
            "MATCH_D": res_d,
        },
        "r5_negative_controls": r5,
    }
    return {
        "schema": "aletheia.braid_tournament_w1.results.v1",
        "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-BRAID-TOURNAMENT-W1 ($0 exact-Q + 15-seed blind tournament)")
    parser.add_argument("--out", type=str, default=None, help="Optional JSON output path (atomic O_NOFOLLOW write)")
    parser.add_argument("--summary", action="store_true", help="Print compact summary instead of full JSON")
    args = parser.parse_args(argv)

    try:
        result = run_full_tournament()
        if args.out:
            atomic_write_bytes_nofollow(Path(args.out), canonical_pretty_json(result).encode("utf-8"), "tournament_out")
        if args.summary:
            p = result["payload"]
            summary = {
                "deterministic_payload_sha256": result["deterministic_payload_sha256"],
                "verdicts": p["verdicts"],
                "promoted_count": p["promoted_count"],
                "killed_count": p["killed_count"],
                "empirical_precision_q": p["empirical_precision_q"],
                "r5_passed": f"{p['r5_negative_controls']['r5_controls_passed']}/{p['r5_negative_controls']['r5_controls_total']}",
            }
            sys.stdout.write(canonical_pretty_json(summary))
        else:
            sys.stdout.write(canonical_pretty_json(result))
        return 0
    except TournamentVerificationError as exc:
        sys.stderr.write(f"FAIL_CLOSED {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
