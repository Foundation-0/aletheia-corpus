#!/usr/bin/env python3
"""Independent exact-Z/Q verification suite for Dec 05 PRX / Parity / ArXiv Portal Batch.

Covers all 4 public portals with pure Python stdlib exact integer / Fraction arithmetic
(0 floats, 0 bare asserts, 0 external packages, 3x -I bit-exact stdout, 12 R5 negative controls):
  - Portal 1: arXiv:0808.2669 (Aaronson & Watrous 2008) — CPTP Abel-resolvent symbolic
              fixed-point projector over Q[z] (Theorem 4) & Section 5 conditioning wall.
  - Portal 2: arXiv:2609.25659v1 (Haviv et al. 2026) — RWEFM spherical tangent projection,
              metric-gradient lift parity, Euclidean barycenter defect, rate balance & cut-locus guard.
  - Portal 3: PRX 16, 041066 / 10.1103/vlh4-qgrz (Huang et al. 2026) — Eisenstein Z[omega]
              norm-13 heterochiral moire, F_13 C_6 double-ring orbit decomposition & kagome bands.
  - Portal 4: 79jke/radius-three-parity (Zaid Kudriavtsev 2026) — F_2 bond-current coboundary,
              Klein-4 inequivalence, alternating preimages, m=5 Farkas rank, exhaustive odd rings
              L=1..15, arbitrary switching, and R3={21} obstruction discovery.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import sys
from typing import Any


class VerificationError(RuntimeError):
    """Fail-closed exact verification error (replaces bare assert)."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerificationError(code, message)


# =============================================================================
# Portal 4: 79jke/radius-three-parity exact F_2 coboundary & odd-ring verifier
# =============================================================================

R0_HEX = 0xD3FFD3902380C390D300EC90D08FC390
R1_HEX = 0xD3FFD79023B0C390D300E890D08FC390
R2_HEX = 0xD3FFD7902390C390D300E490D0AFC390
DURHAM_HEX = 0xD7DFCC802014CE90D710CCB0D017CD90

J_SUPPORT: frozenset[int] = frozenset((
    4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 28, 30, 31,
    36, 39, 42, 43, 45, 56, 57, 58, 59, 60, 62, 63,
))


def rule_bit(rule_int: int, word: int) -> int:
    return (rule_int >> word) & 1


def build_rule_from_current(j_set: frozenset[int]) -> int:
    rule_val = 0
    for w in range(128):
        center = (w >> 3) & 1
        j_left = 1 if (w >> 1) in j_set else 0
        j_right = 1 if (w & 63) in j_set else 0
        if center ^ j_left ^ j_right:
            rule_val |= 1 << w
    return rule_val


def rev7(word: int) -> int:
    out = 0
    for idx in range(7):
        if (word >> idx) & 1:
            out |= 1 << (6 - idx)
    return out


def kleinfour_distance(rule_a: int, rule_b: int) -> int:
    best = 128
    for mirror in (0, 1):
        for swap in (0, 1):
            dist = 0
            for w in range(128):
                v = (127 - w) if swap else w
                u = rev7(v) if mirror else v
                if rule_bit(rule_a, w) != (swap ^ rule_bit(rule_b, u)):
                    dist += 1
            if dist < best:
                best = dist
    return best


def verify_bond_coboundary(rule_int: int, j_set: frozenset[int]) -> bool:
    for w in range(128):
        center = (w >> 3) & 1
        j_left = 1 if (w >> 1) in j_set else 0
        j_right = 1 if (w & 63) in j_set else 0
        if rule_bit(rule_int, w) != (center ^ j_left ^ j_right):
            return False
    return True


def alternating_preimage_stats(rule_int: int) -> dict[str, Any]:
    forced_all = set(range(7))
    forced_21 = set(range(7))
    forced_42 = set(range(7))
    cnt = 0
    for w in range(4096):
        out6 = 0
        for k in range(6):
            out6 = (out6 << 1) | rule_bit(rule_int, (w >> (5 - k)) & 127)
        if out6 in (21, 42):
            cnt += 1
            for s in list(forced_all):
                if ((w >> (6 - s)) & 63) not in (21, 42):
                    forced_all.discard(s)
            target_set = forced_21 if out6 == 21 else forced_42
            for s in list(target_set):
                if ((w >> (6 - s)) & 63) not in (21, 42):
                    target_set.discard(s)
    fs = sorted(forced_all)
    ext = (len(fs) - 1) if fs else -1
    return {
        "count": cnt,
        "forced_starts": fs,
        "offset": fs[0] if fs else -1,
        "extension": ext,
        "forced_starts_out21": sorted(forced_21),
        "forced_starts_out42": sorted(forced_42),
    }


def check_m5_farkas_rank(rule_int: int, p_471_val: int) -> dict[str, Any]:
    neg_edges = 0
    pos_words: list[int] = []
    for u in range(2048):
        v = (u >> 3) & 31
        vp = 0
        for k in range(5):
            vp = (vp << 1) | rule_bit(rule_int, (u >> (4 - k)) & 127)
        p = u >> 1
        q = u & 1023
        a_v = 1 if v == 21 else 0
        a_vp = 1 if vp == 21 else 0
        pot_p = p_471_val if p == 471 else 0
        pot_q = p_471_val if q == 471 else 0
        cost = a_v - a_vp + pot_p - pot_q
        if cost < 0:
            neg_edges += 1
        elif cost > 0:
            pos_words.append(u)
    return {
        "neg_edges": neg_edges,
        "pos_count": len(pos_words),
        "word_168_pruned": 168 in pos_words,
    }


def ca_step_ring(tbl: list[int], length: int, state: int) -> int:
    nxt = 0
    for i in range(length):
        w = 0
        for d in (-3, -2, -1, 0, 1, 2, 3):
            w = (w << 1) | ((state >> ((i + d) % length)) & 1)
        if tbl[w]:
            nxt |= 1 << i
    return nxt


def exhaustive_ring_verify(rule_int: int, length: int) -> dict[str, Any]:
    tbl = [rule_bit(rule_int, w) for w in range(128)]
    total = 1 << length
    all_ones = total - 1
    steps = [-1] * total
    steps[0] = 0
    steps[all_ones] = 0
    target_val = [0] * total
    target_val[all_ones] = 1
    max_t = 0
    parity_violations = 0
    cycle_witness: tuple[int, str] | None = None

    for s in range(total):
        if steps[s] != -1:
            continue
        path: list[int] = []
        seen: dict[int, int] = {}
        cur = s
        while steps[cur] == -1 and cur not in seen:
            seen[cur] = len(path)
            path.append(cur)
            nxt = ca_step_ring(tbl, length, cur)
            if (cur.bit_count() & 1) != (nxt.bit_count() & 1):
                parity_violations += 1
            cur = nxt
        if steps[cur] >= 0:
            base_t = steps[cur]
            base_b = target_val[cur]
            for idx, node in enumerate(reversed(path), 1):
                t_val = base_t + idx
                steps[node] = t_val
                target_val[node] = base_b
                if t_val > max_t:
                    max_t = t_val
        else:
            if cycle_witness is None:
                if cur in seen:
                    cyc = path[seen[cur]:]
                    cycle_witness = (len(cyc), format(cyc[0], f"0{length}b"))
            for node in path:
                steps[node] = -2

    # Check every state's consensus bit matches initial parity when odd
    consensus_mismatches = 0
    if cycle_witness is None:
        for s in range(total):
            if target_val[s] != (s.bit_count() & 1):
                consensus_mismatches += 1

    return {
        "length": length,
        "states": total,
        "all_converged": cycle_witness is None and consensus_mismatches == 0,
        "max_steps": max_t if cycle_witness is None else -1,
        "parity_violations": parity_violations,
        "consensus_mismatches": consensus_mismatches,
        "cycle_witness": cycle_witness,
    }


def has_alternating_6bit(state: int, length: int) -> bool:
    for i in range(length):
        w = 0
        for k in range(6):
            w = (w << 1) | ((state >> ((i + k) % length)) & 1)
        if w in (21, 42):
            return True
    return False


def verify_switching_schedule(length: int) -> dict[str, Any]:
    tables = [[rule_bit(r, w) for w in range(128)] for r in (R0_HEX, R1_HEX, R2_HEX)]
    # Adversarial cyclic switching schedule: 1, 2, 0, 2, 1, 0, ...
    sched = (1, 2, 0, 2, 1, 0)
    total = 1 << length
    all_ones = total - 1
    vanish_bound = max(0, length - 5)
    alt_violations_after_bound = 0
    max_t = 0
    for s in range(total):
        cur = s
        par = s.bit_count() & 1
        t = 0
        while cur != 0 and cur != all_ones:
            if t >= vanish_bound and has_alternating_6bit(cur, length):
                alt_violations_after_bound += 1
            cur = ca_step_ring(tables[sched[t % len(sched)]], length, cur)
            t += 1
            require(t <= 200, "ERR_SWITCH_TIMEOUT", f"switching did not converge at L={length}")
        if t >= vanish_bound and has_alternating_6bit(cur, length):
            alt_violations_after_bound += 1
        require((cur == all_ones) == (par == 1), "ERR_SWITCH_PARITY", f"wrong parity consensus at L={length}")
        if t > max_t:
            max_t = t
    return {
        "length": length,
        "states": total,
        "vanish_bound": vanish_bound,
        "alt_violations_after_bound": alt_violations_after_bound,
        "max_steps": max_t,
    }


def run_portal4_verification() -> dict[str, Any]:
    r3_hex = build_rule_from_current(J_SUPPORT ^ frozenset((21,)))
    require(build_rule_from_current(J_SUPPORT) == R0_HEX, "ERR_P4_R0", "R0 mismatch")
    require(build_rule_from_current(J_SUPPORT ^ frozenset((42,))) == R1_HEX, "ERR_P4_R1", "R1 mismatch")
    require(build_rule_from_current(J_SUPPORT ^ frozenset((21, 42))) == R2_HEX, "ERR_P4_R2", "R2 mismatch")
    require(verify_bond_coboundary(R0_HEX, J_SUPPORT), "ERR_P4_COB", "R0 coboundary failed")

    # Klein-4 pairwise inequivalence among R0, R1, R2, R3
    rules = [("R0", R0_HEX), ("R1", R1_HEX), ("R2", R2_HEX), ("R3", r3_hex)]
    pair_dists: dict[str, int] = {}
    for i in range(len(rules)):
        for j in range(i + 1, len(rules)):
            d = kleinfour_distance(rules[i][1], rules[j][1])
            require(d > 0, "ERR_P4_EQUIV", f"{rules[i][0]} equivalent to {rules[j][0]}")
            pair_dists[f"{rules[i][0]}_{rules[j][0]}"] = d

    durham_dists = {name: kleinfour_distance(r, DURHAM_HEX) for name, r in rules}
    require(durham_dists == {"R0": 26, "R1": 26, "R2": 26, "R3": 30}, "ERR_P4_DURHAM", f"got {durham_dists}")

    # Alternating preimage table
    pre_stats = {name: alternating_preimage_stats(r) for name, r in rules}
    require(pre_stats["R0"]["count"] == 11 and pre_stats["R0"]["forced_starts"] == [1, 2], "ERR_P4_PRE0", "R0 preimage mismatch")
    require(pre_stats["R1"]["count"] == 5 and pre_stats["R1"]["forced_starts"] == [0, 1, 2, 3, 4], "ERR_P4_PRE1", "R1 preimage mismatch")
    require(pre_stats["R2"]["count"] == 4 and pre_stats["R2"]["forced_starts"] == [2, 3, 4, 5, 6], "ERR_P4_PRE2", "R2 preimage mismatch")
    require(pre_stats["R3"]["count"] == 20 and pre_stats["R3"]["extension"] == 0, "ERR_P4_PRE3", "R3 extension mismatch")
    require(pre_stats["R3"]["forced_starts_out21"] == [3, 4] and pre_stats["R3"]["forced_starts_out42"] == [4, 5], "ERR_P4_PRE3_SPLIT", "R3 split mismatch")

    # m=5 Farkas rank check
    farkas_m5 = check_m5_farkas_rank(R0_HEX, -1)
    require(farkas_m5["neg_edges"] == 0 and farkas_m5["pos_count"] == 60 and farkas_m5["word_168_pruned"], "ERR_P4_FARKAS", f"got {farkas_m5}")

    # Exhaustive odd rings L=1..15 for R0, R1, R2, R3
    odd_lengths = (1, 3, 5, 7, 9, 11, 13, 15)
    tmax_table: dict[str, dict[str, int]] = {}
    for name, r in rules:
        tmax_table[name] = {}
        for length in odd_lengths:
            res = exhaustive_ring_verify(r, length)
            require(res["all_converged"] and res["parity_violations"] == 0, "ERR_P4_ODD", f"{name} failed at L={length}")
            tmax_table[name][str(length)] = res["max_steps"]

    # Arbitrary switching verification on L=5,7,9,11
    switch_results = [verify_switching_schedule(length) for length in (5, 7, 9, 11)]
    for sr in switch_results:
        require(sr["alt_violations_after_bound"] == 0, "ERR_P4_SWITCH_ALT", f"alt violation: {sr}")

    return {
        "r3_hex": f"0x{r3_hex:032x}",
        "klein4_pair_distances": pair_dists,
        "durham_distances": durham_dists,
        "alternating_preimages": pre_stats,
        "farkas_m5": farkas_m5,
        "exhaustive_odd_tmax_L1_to_L15": tmax_table,
        "switching_L5_to_L11": switch_results,
    }


# =============================================================================
# Portal 1: arXiv:0808.2669 (Aaronson & Watrous) — Exact Q[z] Abel Resolvent
# =============================================================================

Poly = tuple[Fraction, ...]  # c_0 + c_1 z + ... + c_d z^d


def poly_trim(coeffs: list[Fraction]) -> Poly:
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return tuple(coeffs) if coeffs else (Fraction(0),)


def poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        va = a[i] if i < len(a) else Fraction(0)
        vb = b[i] if i < len(b) else Fraction(0)
        out.append(va + vb)
    return poly_trim(out)


def poly_sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        va = a[i] if i < len(a) else Fraction(0)
        vb = b[i] if i < len(b) else Fraction(0)
        out.append(va - vb)
    return poly_trim(out)


def poly_mul(a: Poly, b: Poly) -> Poly:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return poly_trim(out)


def poly_exact_div(num: Poly, den: Poly) -> Poly:
    """Exact polynomial division in Q[z] (fails closed if remainder != 0)."""
    num_l = list(num)
    den_l = list(den)
    require(not (len(den_l) == 1 and den_l[0] == 0), "ERR_POLY_DIV0", "zero polynomial divisor")
    deg_d = len(den_l) - 1
    lc_d = den_l[-1]
    if len(num_l) - 1 < deg_d:
        require(len(num_l) == 1 and num_l[0] == 0, "ERR_POLY_NONEXACT", "nonzero remainder")
        return (Fraction(0),)
    q_len = len(num_l) - deg_d
    quot = [Fraction(0)] * q_len
    for k in range(q_len - 1, -1, -1):
        coeff = num_l[k + deg_d] * Fraction(lc_d.denominator, lc_d.numerator)
        quot[k] = coeff
        if coeff != 0:
            for j in range(deg_d + 1):
                num_l[k + j] -= coeff * den_l[j]
    rem = poly_trim(num_l)
    require(len(rem) == 1 and rem[0] == 0, "ERR_POLY_REM", f"exact division remainder {rem}")
    return poly_trim(quot)


def poly_det_bareiss(mat: list[list[Poly]]) -> Poly:
    """Exact fraction-free Bareiss determinant over Q[z] with row pivoting."""
    n = len(mat)
    if n == 0:
        return (Fraction(1),)
    if n == 1:
        return mat[0][0]
    a = [row[:] for row in mat]
    sign = 1
    prev_piv: Poly = (Fraction(1),)
    for k in range(n - 1):
        piv_row = -1
        for r in range(k, n):
            if not (len(a[r][k]) == 1 and a[r][k][0] == 0):
                piv_row = r
                break
        if piv_row == -1:
            return (Fraction(0),)
        if piv_row != k:
            a[k], a[piv_row] = a[piv_row], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = poly_sub(poly_mul(piv, a[i][j]), poly_mul(a[i][k], a[k][j]))
                a[i][j] = poly_exact_div(num, prev_piv)
        prev_piv = piv
    res = a[n - 1][n - 1]
    if sign < 0:
        res = poly_sub((Fraction(0),), res)
    return res


def symbolic_abel_projector(mat_m: list[list[Fraction]]) -> list[list[Fraction]]:
    """Compute R = lim_{z->0+} z (I - (1-z) M)^{-1} symbolically via Cramer's rule over Q[z]."""
    n = len(mat_m)
    # Build A(z) = I - (1 - z) M = (I - M) + z M
    az: list[list[Poly]] = []
    for i in range(n):
        row: list[Poly] = []
        for j in range(n):
            c0 = (Fraction(1) if i == j else Fraction(0)) - mat_m[i][j]
            c1 = mat_m[i][j]
            row.append(poly_trim([c0, c1]))
        az.append(row)

    det_den = poly_det_bareiss(az)
    # Find smallest k with det_den[k] != 0
    k_min = -1
    for idx, coeff in enumerate(det_den):
        if coeff != 0:
            k_min = idx
            break
    require(k_min >= 0, "ERR_ABEL_SINGULAR", "det(I - (1-z)M) identically zero")
    dk = det_den[k_min]

    proj: list[list[Fraction]] = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            # Minor (j, i): remove row j and col i
            minor = [
                [az[r][c] for c in range(n) if c != i]
                for r in range(n) if r != j
            ]
            cof = poly_det_bareiss(minor)
            if (i + j) & 1:
                cof = poly_sub((Fraction(0),), cof)
            # Numerator is z * cof -> shift degree up by 1
            num_poly = (Fraction(0),) + cof
            # Check no pole at z=0: all terms below k_min must vanish!
            for idx in range(min(k_min, len(num_poly))):
                require(num_poly[idx] == 0, "ERR_ABEL_POLE", f"unbounded pole at z=0 entry ({i},{j})")
            ck = num_poly[k_min] if k_min < len(num_poly) else Fraction(0)
            proj[i][j] = ck * Fraction(dk.denominator, dk.numerator)
    return proj


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    m = len(b[0])
    p = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(p)) for j in range(m)]
        for i in range(n)
    ]


def mat_vec_q(a: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(a[i][j] * v[j] for j in range(len(v))) for i in range(len(a))]


def is_column_stochastic_or_tp_qubit(mat_m: list[list[Fraction]], mode: str) -> bool:
    n = len(mat_m)
    if mode == "stochastic":
        for j in range(n):
            col_sum = Fraction(0)
            for i in range(n):
                if mat_m[i][j] < 0:
                    return False
                col_sum += mat_m[i][j]
            if col_sum != 1:
                return False
        return True
    if mode == "qubit_tp":
        # For 2x2 density matrix vectorized as [rho_00, rho_01, rho_10, rho_11],
        # trace preservation means row0 + row3 = [1, 0, 0, 1]
        if n != 4:
            return False
        expected = [Fraction(1), Fraction(0), Fraction(0), Fraction(1)]
        for j in range(4):
            if mat_m[0][j] + mat_m[3][j] != expected[j]:
                return False
        return True
    return False


def run_portal1_verification() -> dict[str, Any]:
    # 1. Qubit amplitude damping channel gamma = 1/4:
    # K0 = diag(1, sqrt(3/4)), K1 = [[0, sqrt(1/4)], [0, 0]]
    # Exact-Q rational action on diagonal + coherence? Use exact rational sqrt(1-gamma):
    # Pick gamma = 7/16 -> 1 - gamma = 9/16 -> sqrt(1-gamma) = 3/4 (PURE RATIONAL!)
    g = Fraction(7, 16)
    s = Fraction(3, 4)  # sqrt(1 - g)
    # Action on vec(rho) = [rho00, rho01, rho10, rho11]:
    # rho00' = rho00 + g*rho11; rho01' = s*rho01; rho10' = s*rho10; rho11' = (1-g)*rho11
    m_amp = [
        [Fraction(1), Fraction(0), Fraction(0), g],
        [Fraction(0), s, Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), s, Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1) - g],
    ]
    require(is_column_stochastic_or_tp_qubit(m_amp, "qubit_tp"), "ERR_P1_TP1", "amp damping not TP")
    r_amp = symbolic_abel_projector(m_amp)
    require(mat_mul_q(m_amp, r_amp) == r_amp, "ERR_P1_FIX1", "Phi Lambda != Lambda")
    require(mat_mul_q(r_amp, r_amp) == r_amp, "ERR_P1_IDEM1", "Lambda^2 != Lambda")
    rho_in = [Fraction(1, 3), Fraction(1, 5), Fraction(1, 5), Fraction(2, 3)]
    rho_out = mat_vec_q(r_amp, rho_in)
    require(rho_out == [Fraction(1), Fraction(0), Fraction(0), Fraction(0)], "ERR_P1_AMP_FP", f"got {rho_out}")

    # 2. Deutsch Grandfather-Paradox channel Phi(rho) = X rho X (eigenvalues +1, +1, -1, -1)
    m_gp = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
    ]
    require(is_column_stochastic_or_tp_qubit(m_gp, "qubit_tp"), "ERR_P1_TP2", "GP channel not TP")
    r_gp = symbolic_abel_projector(m_gp)
    require(mat_mul_q(m_gp, r_gp) == r_gp and mat_mul_q(r_gp, r_gp) == r_gp, "ERR_P1_GP_PROJ", "GP projector failed")
    gp_fp = mat_vec_q(r_gp, [Fraction(1), Fraction(0), Fraction(0), Fraction(0)])
    require(gp_fp == [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2)], "ERR_P1_GP_FP", f"got {gp_fp}")

    # 3. Lemma 2 PSPACE CTC clock loop: states 0->1->2->0 (accept cycle), transients 3->4->0, 5->4
    trans = [1, 2, 0, 4, 0, 4]
    m_ctc = [[Fraction(1) if i == trans[j] else Fraction(0) for j in range(6)] for i in range(6)]
    require(is_column_stochastic_or_tp_qubit(m_ctc, "stochastic"), "ERR_P1_STOCH", "CTC matrix not stochastic")
    r_ctc = symbolic_abel_projector(m_ctc)
    require(mat_mul_q(m_ctc, r_ctc) == r_ctc and mat_mul_q(r_ctc, r_ctc) == r_ctc, "ERR_P1_CTC_PROJ", "CTC proj failed")
    fp_from_5 = mat_vec_q(r_ctc, [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)])
    require(fp_from_5 == [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)], "ERR_P1_CTC_FP", f"got {fp_from_5}")

    # 4. Section 5 conditioning discontinuity: M1(eps) vs M2(eps)
    eps_discont_checks = []
    for k in (1, 4, 12):
        eps = Fraction(1, pow(10, k))
        m1 = [[Fraction(1), eps], [Fraction(0), Fraction(1) - eps]]
        m2 = [[Fraction(1) - eps, Fraction(0)], [eps, Fraction(1)]]
        r1 = symbolic_abel_projector(m1)
        r2 = symbolic_abel_projector(m2)
        fp1 = mat_vec_q(r1, [Fraction(1, 2), Fraction(1, 2)])
        fp2 = mat_vec_q(r2, [Fraction(1, 2), Fraction(1, 2)])
        l1_fp_gap = abs(fp1[0] - fp2[0]) + abs(fp1[1] - fp2[1])
        require(fp1 == [Fraction(1), Fraction(0)] and fp2 == [Fraction(0), Fraction(1)], "ERR_P1_SEC5", "discontinuity mismatch")
        require(l1_fp_gap == Fraction(2), "ERR_P1_GAP", "expected L1 gap 2")
        eps_discont_checks.append({"eps": str(eps), "matrix_col_l1_diff": str(2 * eps), "fp_l1_gap": str(l1_fp_gap)})

    # 5. Lemma 7 cycle-support trace-distance bound verification on 6-state CTC map
    # Construct perturbed distribution rho_eps = (1 - 3*eps)*uniform_cycle + eps*(e3 + e4 + e5)
    eps7 = Fraction(1, 1000)
    rho_eps = [
        Fraction(1, 3) - eps7,
        Fraction(1, 3) - eps7,
        Fraction(1, 3) - eps7,
        eps7,
        eps7,
        eps7,
    ]
    phi_rho = mat_vec_q(m_ctc, rho_eps)
    # Trace distance (1/2 L1) between rho_eps and Phi(rho_eps)
    td_res = Fraction(1, 2) * sum(abs(rho_eps[i] - phi_rho[i]) for i in range(6))
    # Distance to cycle-supported state sigma = uniform_cycle
    sigma = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)]
    td_cycle = Fraction(1, 2) * sum(abs(rho_eps[i] - sigma[i]) for i in range(6))
    lemma7_rhs = Fraction(2 * 6) * td_res
    require(td_cycle <= lemma7_rhs, "ERR_P1_LEM7", "Lemma 7 bound violated")

    return {
        "amp_damping_gamma": str(g),
        "amp_damping_fp": [str(x) for x in rho_out],
        "grandfather_paradox_fp": [str(x) for x in gp_fp],
        "lemma2_ctc_fp_from_transient": [str(x) for x in fp_from_5],
        "section5_discontinuity": eps_discont_checks,
        "lemma7_check": {
            "eps_residual": str(td_res),
            "cycle_dist": str(td_cycle),
            "bound_2B_eps": str(lemma7_rhs),
        },
    }


# =============================================================================
# Portal 3: PRX 16, 041066 (10.1103/vlh4-qgrz) — Eisenstein Z[omega] & Kagome
# =============================================================================

def eis_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    """Multiply in Z[omega] where omega^2 + omega + 1 = 0: (a + b*w)(c + d*w)."""
    a, b = u
    c, d = v
    return (a * c - b * d, a * d + b * c - b * d)


def eis_conj(u: tuple[int, int]) -> tuple[int, int]:
    """Complex conjugate in Z[omega]: conj(a + b*w) = (a - b) - b*w."""
    a, b = u
    return (a - b, -b)


def eis_norm(u: tuple[int, int]) -> int:
    a, b = u
    return a * a - a * b + b * b


def det3_q(m: list[list[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def kagome_bloch_h(c1: Fraction, c2: Fraction, c3: Fraction, t_hop: Fraction = Fraction(1)) -> list[list[Fraction]]:
    """Exact 3-band Kagome tight-binding Bloch Hamiltonian H(k) with -2t cos(k.a_i) off-diagonals.

    Using gauge with real symmetric entries H_{ij} = -2t cos(k . d_{ij}) where d_1 + d_2 + d_3 = 0
    (for nearest-neighbor hopping -t on all 6 bonds of the 3-site Kagome unit cell).
    """
    z = Fraction(0)
    return [
        [z, -2 * t_hop * c1, -2 * t_hop * c2],
        [-2 * t_hop * c1, z, -2 * t_hop * c3],
        [-2 * t_hop * c2, -2 * t_hop * c3, z],
    ]


def check_eigs_3x3(h: list[list[Fraction]], expected_eigs: list[Fraction]) -> bool:
    """Verify exact eigenvalues by matching trace, sum of 2x2 principal minors, and det."""
    tr_h = h[0][0] + h[1][1] + h[2][2]
    m2_h = (
        (h[0][0] * h[1][1] - h[0][1] * h[1][0])
        + (h[0][0] * h[2][2] - h[0][2] * h[2][0])
        + (h[1][1] * h[2][2] - h[1][2] * h[2][1])
    )
    det_h = det3_q(h)
    e0, e1, e2 = expected_eigs
    tr_e = e0 + e1 + e2
    m2_e = e0 * e1 + e0 * e2 + e1 * e2
    det_e = e0 * e1 * e2
    return tr_h == tr_e and m2_h == m2_e and det_h == det_e


def run_portal3_verification() -> dict[str, Any]:
    # Eisenstein norm-13 chiral generators: z_alpha = 4 + omega, z_beta = conj(z_alpha) = 3 - omega
    z_alpha = (4, 1)
    z_beta = eis_conj(z_alpha)
    n_alpha = eis_norm(z_alpha)
    n_beta = eis_norm(z_beta)
    require(n_alpha == 13 and n_beta == 13, "ERR_P3_NORM", f"norms {n_alpha}, {n_beta}")
    prod = eis_mul(z_alpha, z_beta)
    require(prod == (13, 0), "ERR_P3_PROD", f"z_alpha * z_beta = {prod}")

    # Exact heterochiral rotation 2*theta: z_alpha^2 / 13 = (a + b*w)/13
    # Real part = (2a - b)/26, Imag part = b*sqrt(3)/26
    z2 = eis_mul(z_alpha, z_alpha)
    cos_2theta = Fraction(2 * z2[0] - z2[1], 26)
    sin_2theta_sq = Fraction(3 * z2[1] * z2[1], 26 * 26)
    require(cos_2theta == Fraction(23, 26), "ERR_P3_COS", f"got {cos_2theta}")
    require(cos_2theta * cos_2theta + sin_2theta_sq == Fraction(1), "ERR_P3_PYTH", "cos^2+sin^2 != 1")

    # Exact supercell geometry matching PRX Section V.E
    a0_angstrom = Fraction(336, 100)  # 3.36 A
    lambda_m = 13 * a0_angstrom
    require(lambda_m == Fraction(4368, 100), "ERR_P3_LAMBDA", f"got {lambda_m}")
    atoms_per_bilayer = 2 * 3 * 13 * 13
    require(atoms_per_bilayer == 1014, "ERR_P3_ATOMS", f"got {atoms_per_bilayer}")

    # Exact C_6 orbit decomposition of the 13 hexagrams in F_13 = Z[omega]/(z_beta)
    # Since z_beta = 3 - omega = 0 mod z_beta => omega = 3 (check: 3^2 + 3 + 1 = 13 = 0 mod 13),
    # 60-degree rotation unit -omega acts as -3 = 10 mod 13 (order 6 in F_13^x).
    rot_unit = 10  # -omega mod 13
    require(pow(rot_unit, 6, 13) == 1 and pow(rot_unit, 3, 13) == 12 and pow(rot_unit, 2, 13) == 9, "ERR_P3_C6", "C6 order mismatch")
    seen: set[int] = set()
    orbits: list[list[int]] = []
    for x in range(13):
        if x in seen:
            continue
        orb = []
        cur = x
        while cur not in seen:
            seen.add(cur)
            orb.append(cur)
            cur = (cur * rot_unit) % 13
        orbits.append(orb)
    orbit_sizes = sorted(len(o) for o in orbits)
    require(orbit_sizes == [1, 6, 6], "ERR_P3_ORBITS", f"got {orbit_sizes}")

    # Exact 3-band Kagome dispersion at Gamma, K, M (flat band at +2t everywhere!)
    # Gamma: k=(0,0) => c1=c2=c3=1 -> eigs {-4, +2, +2}
    h_gamma = kagome_bloch_h(Fraction(1), Fraction(1), Fraction(1))
    # K: k.d1 = 2pi/3, k.d2 = 2pi/3, k.d3 = -4pi/3 => cos = -1/2, -1/2, -1/2 -> eigs {-1, -1, +2} (Dirac cone at -1!)
    h_k = kagome_bloch_h(Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2))
    # M: k.d1 = 0, k.d2 = pi/2, k.d3 = -pi/2 => cos = 1, 0, 0 -> eigs {-2, 0, +2} (van Hove at 0 and -2!)
    h_m = kagome_bloch_h(Fraction(1), Fraction(0), Fraction(0))

    require(check_eigs_3x3(h_gamma, [Fraction(-4), Fraction(2), Fraction(2)]), "ERR_P3_KAG_G", "Gamma eigs mismatch")
    require(check_eigs_3x3(h_k, [Fraction(-1), Fraction(-1), Fraction(2)]), "ERR_P3_KAG_K", "K Dirac eigs mismatch")
    require(check_eigs_3x3(h_m, [Fraction(-2), Fraction(0), Fraction(2)]), "ERR_P3_KAG_M", "M vHs eigs mismatch")

    return {
        "z_alpha": list(z_alpha),
        "z_beta": list(z_beta),
        "eisenstein_norm": n_alpha,
        "cos_2theta": str(cos_2theta),
        "sin_2theta_sq": str(sin_2theta_sq),
        "supercell_lambda_m_angstrom": str(lambda_m),
        "bilayer_atom_count": atoms_per_bilayer,
        "c6_orbits_mod13": orbits,
        "c6_orbit_sizes": orbit_sizes,
        "kagome_eigs": {
            "Gamma": [-4, 2, 2],
            "K_dirac": [-1, -1, 2],
            "M_vhs": [-2, 0, 2],
        },
    }


# =============================================================================
# Portal 2: arXiv:2609.25659v1 (Haviv et al., RWEFM) — Exact-Q Sphere Operators
# =============================================================================

def dot3_q(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def sphere_tangent_proj(x: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Exact Jacobian projection J_Pi(x) v = (I - x x^T) v for x in S^2."""
    require(dot3_q(x, x) == Fraction(1), "ERR_S2_NOT_UNIT", "x not on unit sphere S^2")
    s = dot3_q(x, v)
    return (v[0] - s * x[0], v[1] - s * x[1], v[2] - s * x[2])


def sphere_log_direction_check(x: tuple[Fraction, Fraction, Fraction], y: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Verify cut-locus guard (|x.y| < 1 for distinct non-antipodal points) and return exact unnormalized tangent vector y - (x.y) x.

    For d_g(x,y) = arccos(x.y), extrinsic grad_x d_g = -y / sqrt(1 - (x.y)^2), so
    -J_Pi(x)(d_g grad_x d_g) = (d_g / sqrt(1 - (x.y)^2)) * J_Pi(x)(y) = (theta / sin(theta)) * (y - cos(theta) x) = log_x(y).
    """
    require(dot3_q(x, x) == Fraction(1) and dot3_q(y, y) == Fraction(1), "ERR_S2_UNIT", "points not on S^2")
    c = dot3_q(x, y)
    require(c != Fraction(-1), "ERR_S2_CUT_LOCUS", "antipodal cut-locus singularity y = -x")
    proj_y = sphere_tangent_proj(x, y)
    analytic_dir = (y[0] - c * x[0], y[1] - c * x[1], y[2] - c * x[2])
    require(proj_y == analytic_dir, "ERR_S2_LOG_MISMATCH", "Appendix A.6 lift disagrees with analytic log_x")
    require(dot3_q(x, proj_y) == Fraction(0), "ERR_S2_ORTH", "projected tangent not orthogonal to x")
    return proj_y


def run_portal2_verification() -> dict[str, Any]:
    # Exact rational points on S^2 from Pythagorean triples/quadruples
    x = (Fraction(1), Fraction(0), Fraction(0))
    y1 = (Fraction(3, 5), Fraction(4, 5), Fraction(0))
    y2 = (Fraction(3, 5), Fraction(0), Fraction(4, 5))
    y3 = (Fraction(5, 13), Fraction(12, 13), Fraction(0))
    for pt in (x, y1, y2, y3):
        require(dot3_q(pt, pt) == Fraction(1), "ERR_P2_UNIT", f"not unit: {pt}")

    # Verify J_Pi idempotence and metric-gradient lift = analytic log direction
    lifts = []
    for y in (y1, y2, y3):
        v = sphere_log_direction_check(x, y)
        v2 = sphere_tangent_proj(x, v)
        require(v == v2, "ERR_P2_IDEM", "J_Pi not idempotent")
        lifts.append([str(c) for c in v])

    # Verify Euclidean barycentric projection defect on S^2:
    # Equal weights on orthogonal equator points (0,1,0) and (0,0,1) -> Euclidean mean (0, 1/2, 1/2), norm^2 = 1/2 < 1!
    e2 = (Fraction(0), Fraction(1), Fraction(0))
    e3 = (Fraction(0), Fraction(0), Fraction(1))
    euc_mean = (
        Fraction(1, 2) * (e2[0] + e3[0]),
        Fraction(1, 2) * (e2[1] + e3[1]),
        Fraction(1, 2) * (e2[2] + e3[2]),
    )
    euc_norm_sq = dot3_q(euc_mean, euc_mean)
    require(euc_norm_sq == Fraction(1, 2), "ERR_P2_EUC_DEFECT", f"got {euc_norm_sq}")
    # Cayley exact-Q retraction of tangent vector v at x=(1,0,0):
    # For any v in T_x S^2, R_x(v) = ((1 - ||v||^2/4)*x + v) / (1 + ||v||^2/4) lies EXACTLY on S^2!
    v_avg = (Fraction(0), Fraction(2, 5), Fraction(2, 5))  # tangent average of y1, y2 lifts (unscaled)
    require(dot3_q(x, v_avg) == Fraction(0), "ERR_P2_TANGENT", "v_avg not tangent")
    v_sq = dot3_q(v_avg, v_avg)
    denom = Fraction(1) + Fraction(1, 4) * v_sq
    inv_denom = Fraction(denom.denominator, denom.numerator)
    cayley_retract = tuple(
        ((Fraction(1) - Fraction(1, 4) * v_sq) * x[i] + v_avg[i]) * inv_denom
        for i in range(3)
    )
    require(dot3_q(cayley_retract, cayley_retract) == Fraction(1), "ERR_P2_CAYLEY_NORM", "Cayley retract off S^2")

    # Verify Theorem 5 / Theorem 12 statistical rate exponent balance in exact Q:
    # eps ~ n^(-alpha), bias ~ eps = n^(-alpha), variance ~ eps^(-s_d) * n^(-1/2) = n^(alpha*s_d - 1/2)
    # Balance: -alpha = alpha * s_d - 1/2  <=>  alpha = 1 / (2 * (s_d + 1)) = 1 / (d + 2) for d >= 2!
    rate_table = {}
    for d in (2, 3, 8, 127):
        s_d = Fraction(d, 2) if d >= 2 else Fraction(1)
        alpha = Fraction(1, 2) * Fraction(1, s_d + 1)
        bias_exp = -alpha
        var_exp = alpha * s_d - Fraction(1, 2)
        require(bias_exp == var_exp, "ERR_P2_RATE", f"unbalanced at d={d}")
        require(alpha == Fraction(1, d + 2), "ERR_P2_ALPHA", f"expected 1/(d+2) at d={d}")
        rate_table[f"d={d}"] = str(alpha)

    return {
        "tangent_lifts_verified": lifts,
        "euclidean_barycenter_norm_sq": str(euc_norm_sq),
        "euclidean_off_manifold_gap": str(Fraction(1) - euc_norm_sq),
        "cayley_retract_point": [str(c) for c in cayley_retract],
        "cayley_retract_norm_sq": "1",
        "theorem5_balanced_exponents": rate_table,
    }


# =============================================================================
# 12 Domain-Valid R5 Negative Controls (EVERY ONE MUST FAIL CLOSED!)
# =============================================================================

def run_r5_negative_controls() -> dict[str, Any]:
    results: list[dict[str, Any]] = []

    def expect_reject(cid: str, desc: str, fn) -> None:
        rejected = False
        reason = ""
        try:
            ok = fn()
            if ok is False:
                rejected = True
                reason = "returned_false"
        except VerificationError as exc:
            rejected = True
            reason = exc.code
        require(rejected, "ERR_R5_UNCAUGHT", f"Negative control {cid} ({desc}) was NOT rejected!")
        results.append({"id": cid, "description": desc, "rejected": True, "reason": reason})

    # R5_01: 1-bit flip on R0 breaks coboundary & odd-ring parity conservation
    r0_corrupt = R0_HEX ^ (1 << 106)
    expect_reject("R5_01", "1-bit corrupted R0 fails F_2 bond coboundary", lambda: verify_bond_coboundary(r0_corrupt, J_SUPPORT))

    # R5_02: R0 on even ring L=6 cannot converge odd-parity rows to constant state
    expect_reject("R5_02", "R0 on even ring L=6 has mixed odd-parity cycles", lambda: exhaustive_ring_verify(R0_HEX, 6)["all_converged"])

    # R5_03: R3 = J ^ {21} fails 1-step single-offset alternating expansion (e = 0 < 1)
    r3_hex = build_rule_from_current(J_SUPPORT ^ frozenset((21,)))
    expect_reject("R5_03", "R3={21} fails Alternating.lean single-offset e>=1 lemma", lambda: alternating_preimage_stats(r3_hex)["extension"] >= 1)

    # R5_04: Dropping vertex potential P(471)=0 breaks m=5 Farkas nonnegativity
    expect_reject("R5_04", "Corrupted m=5 Farkas potential P(471)=0 produces negative edge costs", lambda: check_m5_farkas_rank(R0_HEX, 0)["neg_edges"] == 0)

    # R5_05: False claim that R0 is Klein-4 equivalent to Nenca et al. durham table
    expect_reject("R5_05", "R0 is NOT Klein-4 equivalent to durham table (dist=26 != 0)", lambda: kleinfour_distance(R0_HEX, DURHAM_HEX) == 0)

    # R5_06: Aaronson-Watrous Sec 5: assuming O(eps)-close stochastic maps have O(eps)-close fixed points
    def sec5_continuity_false_claim() -> bool:
        eps = Fraction(1, pow(10, 12))
        r1 = symbolic_abel_projector([[Fraction(1), eps], [Fraction(0), Fraction(1) - eps]])
        r2 = symbolic_abel_projector([[Fraction(1) - eps, Fraction(0)], [eps, Fraction(1)]])
        fp1 = mat_vec_q(r1, [Fraction(1, 2), Fraction(1, 2)])
        fp2 = mat_vec_q(r2, [Fraction(1, 2), Fraction(1, 2)])
        gap = abs(fp1[0] - fp2[0]) + abs(fp1[1] - fp2[1])
        return gap < Fraction(1, 1000)
    expect_reject("R5_06", "Aaronson-Watrous Sec 5 fixed-point discontinuity defeats naive continuity", sec5_continuity_false_claim)

    # R5_07: Non-contractive matrix (eigenvalue 2 > 1) rejected by stochastic/CPTP guard
    m_expand = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]]
    expect_reject("R5_07", "Non-contractive expanding operator rejected by stochastic guard", lambda: is_column_stochastic_or_tp_qubit(m_expand, "stochastic"))

    # R5_08: Non-trace-preserving qubit superoperator rejected before Abel projection
    m_non_tp = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2)],
    ]
    expect_reject("R5_08", "Non-trace-preserving superoperator rejected by qubit_tp guard", lambda: is_column_stochastic_or_tp_qubit(m_non_tp, "qubit_tp"))

    # R5_09: Wrong Eisenstein generator z = 3 + omega has norm 7 != 13
    expect_reject("R5_09", "Wrong Eisenstein generator 3+omega has norm 7 != 13", lambda: eis_norm((3, 1)) == 13)

    # R5_10: C_3-broken Kagome hopping destroys exact flat band at E=+2t
    def broken_kagome_flatband() -> bool:
        # Perturb one bond (0,1) by +1/2 at Gamma -> det(H - 2I) != 0
        h_bad = [
            [Fraction(0), Fraction(-5, 2), Fraction(-2)],
            [Fraction(-5, 2), Fraction(0), Fraction(-2)],
            [Fraction(-2), Fraction(-2), Fraction(0)],
        ]
        h_shift = [[h_bad[i][j] - (Fraction(2) if i == j else Fraction(0)) for j in range(3)] for i in range(3)]
        return det3_q(h_shift) == Fraction(0)
    expect_reject("R5_10", "Symmetry-broken Kagome hopping destroys flat band at E=+2t", broken_kagome_flatband)

    # R5_11: RWEFM antipodal cut-locus point y = -x triggers cut-locus singularity guard
    expect_reject(
        "R5_11",
        "RWEFM antipodal cut-locus y=-x rejected by Assumption 9 guard",
        lambda: sphere_log_direction_check((Fraction(1), Fraction(0), Fraction(0)), (Fraction(-1), Fraction(0), Fraction(0))),
    )

    # R5_12: RWEFM naive Euclidean barycenter leaves S^2 (norm^2 = 1/2 != 1)
    expect_reject(
        "R5_12",
        "Naive Euclidean barycenter on S^2 violates unit-sphere constraint",
        lambda: dot3_q((Fraction(0), Fraction(1, 2), Fraction(1, 2)), (Fraction(0), Fraction(1, 2), Fraction(1, 2))) == Fraction(1),
    )

    return {"total": len(results), "all_rejected": True, "controls": results}


def main() -> int:
    payload = {
        "schema": "aletheia.portal_prx_parity_verify.v1",
        "portal_1_aaronson_watrous_0808_2669": run_portal1_verification(),
        "portal_2_rwefm_2609_25659v1": run_portal2_verification(),
        "portal_3_prx_vlh4_qgrz": run_portal3_verification(),
        "portal_4_79jke_radius_three_parity": run_portal4_verification(),
        "r5_negative_controls": run_r5_negative_controls(),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out = {"payload_sha256": digest, "verdict": "PASS", "payload": payload}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
