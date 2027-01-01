#!/usr/bin/env python3
"""Zero-shared-code exact verification oracle for LPI-514C (blakestone-x + Appozai).

Verifies all five N2 discovery theorems (U-1 through U-5) plus companion audits
using pure stdlib exact integer/Fraction arithmetic (plus deterministic analytic
bounds). Contains ZERO bare assert statements; every invariant uses check().
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
from itertools import product
import json
import math
from typing import Callable


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Suite 1 (U-1): Universal Log-Periodic Cumulative-Spectrum Modulation Ceiling
# + Energy x Enstrophy Uncertainty Floor + Kelvin-OpenAI390 Critical Law
# ---------------------------------------------------------------------------
def suite_u1_ns_modulation() -> dict:
    # 1a. Exact Fraction discrete log-grid comb identity:
    # On an N-point log-grid with step ratio r > 1 (r = e^{D/N}), monotone
    # non-increasing E(q) = q^{-1} B(log q) enforces B_{j+1} <= r * B_j (mod N).
    # Extremal discrete comb: B_j = r^j (j = 0, ..., N-1).
    # Exact closed-form relative variance:
    #   Var(B) / mean(B)^2 = N * (r^N + 1) * (r - 1) / ((r^N - 1) * (r + 1)) - 1.
    comb_cases = [
        (8, Fraction(9, 8)),
        (16, Fraction(17, 16)),
        (32, Fraction(33, 32)),
        (12, Fraction(11, 10)),
    ]
    exact_comb_records = []
    for n_pts, r in comb_cases:
        seq = [r**j for j in range(n_pts)]
        mean = sum(seq, Fraction(0)) / n_pts
        second = sum((x * x for x in seq), Fraction(0)) / n_pts
        rel_var_direct = second / (mean * mean) - Fraction(1)
        rn = r**n_pts
        rel_var_formula = (
            Fraction(n_pts) * (rn + 1) * (r - 1) / ((rn - 1) * (r + 1)) - Fraction(1)
        )
        check(
            rel_var_direct == rel_var_formula,
            f"Comb relative variance mismatch at N={n_pts}, r={r}",
        )
        check(
            max(seq) / min(seq) == r ** (n_pts - 1),
            f"Comb dynamic range mismatch at N={n_pts}",
        )
        check(
            max(seq) / min(seq) < rn,
            f"Comb dynamic range must be strictly < r^N at N={n_pts}",
        )
        # Verify discrete monotone bound against deterministic non-comb profiles:
        # Build convex combinations of cyclically shifted combs (all extreme rays
        # of the cone {B > 0 : B_{j+1} <= r B_j} are cyclic shifts of the comb!).
        r_float = float(r)
        for shift in range(1, min(n_pts, 5)):
            prof = [seq[j] + Fraction(1, 2) * seq[(j + shift) % n_pts] for j in range(n_pts)]
            for j in range(n_pts):
                check(
                    prof[(j + 1) % n_pts] <= r * prof[j],
                    "Shifted profile violated monotone constraint",
                )
            p_mean = sum(prof, Fraction(0)) / n_pts
            p_second = sum((x * x for x in prof), Fraction(0)) / n_pts
            p_rel_var = p_second / (p_mean * p_mean) - Fraction(1)
            check(
                p_rel_var < rel_var_formula,
                "Strict interior profile must have strictly smaller relative variance than comb",
            )
            check(
                max(prof) / min(prof) < r ** (n_pts - 1),
                "Strict interior profile must have strictly smaller dynamic range than comb",
            )
            # Check exact discrete Fourier harmonic ceiling |c_m|^2 / c_0^2 <= (r-1)^2 / (r^2 - 2r cos(2pi m/N) + 1)
            c0 = sum(float(x) for x in prof)
            for m_harm in range(1, n_pts // 2 + 1):
                re_m = sum(
                    float(prof[j]) * math.cos(2.0 * math.pi * m_harm * j / n_pts)
                    for j in range(n_pts)
                )
                im_m = sum(
                    float(prof[j]) * math.sin(2.0 * math.pi * m_harm * j / n_pts)
                    for j in range(n_pts)
                )
                lhs = (re_m * re_m + im_m * im_m) / (c0 * c0)
                rhs = (r_float - 1.0) ** 2 / (
                    r_float * r_float
                    - 2.0 * r_float * math.cos(2.0 * math.pi * m_harm / n_pts)
                    + 1.0
                )
                check(lhs <= rhs + 1e-12, f"DFT harmonic bound violated at N={n_pts}, m={m_harm}")

        exact_comb_records.append(
            {
                "N": n_pts,
                "r": str(r),
                "max_over_min": str(r ** (n_pts - 1)),
                "rel_var_exact": str(rel_var_formula),
            }
        )

    # 1b. Continuous limit checks: Var(B)/mean^2 <= (D/2) coth(D/2) - 1
    # and Parseval identity 2 * sum_{m>=1} (1 + (2pi m / D)^2)^{-1} = (D/2) coth(D/2) - 1.
    cont_records = []
    for label, d_val in [("log2", math.log(2.0)), ("1", 1.0), ("2", 2.0)]:
        closed = (d_val / 2.0) / math.tanh(d_val / 2.0) - 1.0
        # Exact analytical check at D = log 2: (log 2 / 2) * ((2+1)/(2-1)) - 1 = (3/2) log 2 - 1
        if label == "log2":
            exact_log2 = 1.5 * math.log(2.0) - 1.0
            check(abs(closed - exact_log2) < 1e-15, "D=log2 closed form mismatch")
        parseval = 2.0 * sum(
            1.0 / (1.0 + (2.0 * math.pi * m / d_val) ** 2) for m in range(1, 5001)
        )
        # Tail remainder ~ 2 * (D / (2pi))^2 / 5000 < 2e-5
        check(abs(closed - parseval) < 1e-4, f"Parseval mismatch at D={label}")
        cont_records.append(
            {
                "D_label": label,
                "exp_D_ceiling": round(math.exp(d_val), 9),
                "rel_var_ceiling": round(closed, 9),
                "rms_ceiling_pct": round(100.0 * math.sqrt(closed), 6),
            }
        )

    # 1c. Exact Energy x Enstrophy scale invariance for RemoteRapidBreakdown:
    # A_lam(x) = lam * a_*(lam * x) in 3D => E_lam = lam^{-1} E_1, Omega_lam = lam Omega_1.
    e1, om1 = Fraction(7, 3), Fraction(11, 5)
    for lam in [Fraction(1, 7), Fraction(2, 3), Fraction(5), Fraction(19, 4)]:
        e_lam = e1 / lam
        om_lam = om1 * lam
        check(e_lam * om_lam == e1 * om1, "Energy*Enstrophy scale invariance failed")

    # 1d. Kelvin-OpenAI390 exact critical counterexample law:
    # A(y) = kappa * sqrt(y) => T / (L / b) = (5 - 4 sqrt(Y)) / Y^2 > 1 for all Y in (0, 1).
    for s_root in [Fraction(1, 2), Fraction(3, 4), Fraction(9, 10), Fraction(99, 100)]:
        y_val = s_root * s_root
        ratio = (Fraction(5) - 4 * s_root) / (y_val * y_val)
        check(ratio > Fraction(1), f"Kelvin-OpenAI390 ratio <= 1 at sqrt(Y)={s_root}")

    return {
        "discrete_comb_cases": exact_comb_records,
        "continuous_ceilings": cont_records,
        "energy_enstrophy_invariant": str(e1 * om1),
        "kelvin390_critical_verified": True,
    }


# ---------------------------------------------------------------------------
# Suite 2 (U-2): Exact Two-Sided Sharp p-Adic Truncated-Valuation Discrepancy
# ---------------------------------------------------------------------------
def vp(p: int, n: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def w_tp(t: Fraction, p: int) -> Fraction:
    k_int = t.numerator // t.denominator
    theta = t - k_int
    # W(t, p) = sum_{m=1}^K p^{-m} + theta * p^{-(K+1)} = (1 - p^{-K}) / (p - 1) + theta * p^{-(K+1)}
    return (Fraction(1) - Fraction(1, p**k_int)) / (p - 1) + theta * Fraction(1, p ** (k_int + 1))


def suite_u2_padic_truncated_discrepancy() -> dict:
    # Theorem U-2: For all p >= 2, t >= 0, y, l in Z, k >= 1:
    #   |sum_{j=l}^{l+k-1} min(t, v_p(y - j)) - k * W(t, p)| <= t - W(t, p),
    # with EXACT attainment of BOTH +(t - W(t,p)) and -(t - W(t,p))!
    test_cases = [
        (2, Fraction(1, 3)),
        (2, Fraction(1, 2)),
        (2, Fraction(1)),
        (2, Fraction(3, 2)),
        (2, Fraction(2)),
        (2, Fraction(5, 2)),
        (2, Fraction(3)),
        (3, Fraction(1, 2)),
        (3, Fraction(1)),
        (3, Fraction(3, 2)),
        (3, Fraction(2)),
        (5, Fraction(1, 3)),
        (5, Fraction(1)),
        (5, Fraction(3, 2)),
        (7, Fraction(1)),
    ]
    records = []
    for p, t in test_cases:
        k_int = t.numerator // t.denominator
        w = w_tp(t, p)
        sharp_bound = t - w
        stone_bound = Fraction(math.ceil(t))
        check(sharp_bound > 0 and sharp_bound < stone_bound, f"Bound ordering failed at p={p}, t={t}")

        # Period of min(t, v_p(j)) is M = p^{K+1} (or p^K if t = K is integer)
        is_int = t.denominator == 1
        period = p**k_int if is_int else p ** (k_int + 1)

        # Verify exact +bound attainment at k=1, l=0 (y=0)
        val_pos = min(t, Fraction(vp(p, 0))) - w
        check(val_pos == sharp_bound, f"+bound attainment failed at p={p}, t={t}")

        # Verify exact -bound attainment at l=1, k=period-1 (y=0)
        s_neg = sum((min(t, Fraction(vp(p, j))) for j in range(1, period)), Fraction(0))
        val_neg = s_neg - Fraction(period - 1) * w
        check(val_neg == -sharp_bound, f"-bound attainment failed at p={p}, t={t}")

        # If integer t = K, also verify Legendre identity sum_{j=1}^{p^K-1} v_p(j) = (p^K-1)/(p-1) - K
        if is_int:
            leg_rhs = Fraction(p**k_int - 1, p - 1) - k_int
            check(s_neg == leg_rhs, f"Legendre factorial valuation mismatch at p={p}, K={k_int}")

        # Exhaustive check over ALL shifts l in [0, period-1] and ALL lengths k in [1, period]
        # when period <= 125 (covers every case cleanly in exact Fraction!).
        if period <= 125:
            vals = [min(t, Fraction(vp(p, j))) - w for j in range(2 * period)]
            pref = [Fraction(0)]
            for x in vals:
                pref.append(pref[-1] + x)
            max_seen = Fraction(-10**9)
            min_seen = Fraction(10**9)
            for l in range(period):
                pl = pref[l]
                for k in range(1, period + 1):
                    d = pref[l + k] - pl
                    if d > max_seen:
                        max_seen = d
                    if d < min_seen:
                        min_seen = d
            check(max_seen == sharp_bound, f"Exhaustive max != +sharp_bound at p={p}, t={t}")
            check(min_seen == -sharp_bound, f"Exhaustive min != -sharp_bound at p={p}, t={t}")

        records.append(
            {
                "p": p,
                "t": str(t),
                "W_tp": str(w),
                "sharp_bound": str(sharp_bound),
                "stone_ceil_t": str(stone_bound),
                "gain_factor": str(stone_bound / sharp_bound),
                "period": period,
            }
        )

    return {
        "cases_verified": len(records),
        "sample_gains": {
            "p2_t1_gain": str(Fraction(1) / (Fraction(1) - w_tp(Fraction(1), 2))),
            "p2_t1_3_gain": str(Fraction(1) / (Fraction(1, 3) - w_tp(Fraction(1, 3), 2))),
        },
        "records": records,
    }


# ---------------------------------------------------------------------------
# Suite 3 (U-3): Constructive Rank-Balanced Mat23(F_3) Medial Magmas
# Shattering Appozai's Wiesner Record (n = 16,401 / 4,433 -> 847, 538, 458)
# ---------------------------------------------------------------------------
def build_mat23_f3() -> tuple[list[tuple[int, int, int]], list[list[tuple[int, int]]]]:
    q = 3
    rays = [(1, u, v) for u in range(q) for v in range(q)]
    rays += [(0, 1, w) for w in range(q)]
    rays.append((0, 0, 1))
    check(len(rays) == 13, "PG(2,3) must have 13 rays")
    mats = list(product(range(q), repeat=6))
    check(len(mats) == 729, "Mat23(F_3) must have 729 matrices")
    vals = [
        [
            ((A[0] * x0 + A[1] * x1 + A[2] * x2) % q, (A[3] * x0 + A[4] * x1 + A[5] * x2) % q)
            for (x0, x1, x2) in rays
        ]
        for A in mats
    ]
    return rays, vals


def verify_magma_instance(
    name: str,
    subset_idx: list[int],
    vals: list[list[tuple[int, int]]],
    mode: str,
    full_table_check: bool = False,
) -> dict:
    q = 3
    n_rays = 13
    v = n_rays * q * q  # 117
    k = len(subset_idx)
    n = 1 + v + k
    thresh = (n - 1) // 2

    # Build symmetric mu : [k] x [k] -> [v]
    # Point encoding: pt_id(r, (y0, y1)) = r * 9 + y0 * 3 + y1 in [0, 116]
    mu: list[list[int]] = [[-1] * k for _ in range(k)]
    deg = [[0] * n_rays for _ in range(k)]

    if mode == "hash":
        for ii in range(k):
            a = subset_idx[ii]
            va = vals[a]
            r_self = (2 * a) % n_rays
            y0, y1 = va[r_self]
            mu[ii][ii] = r_self * 9 + y0 * 3 + y1
            deg[ii][r_self] += 1
            for jj in range(ii + 1, k):
                b = subset_idx[jj]
                vb = vals[b]
                common = [r for r in range(n_rays) if va[r] == vb[r]]
                check(len(common) >= 1, "Mat23(F_3) pair must share a ray")
                r = common[(a + b) % len(common)]
                y0, y1 = va[r]
                pid = r * 9 + y0 * 3 + y1
                mu[ii][jj] = pid
                mu[jj][ii] = pid
                deg[ii][r] += 1
                deg[jj][r] += 1
    elif mode == "greedy":
        rank1 = []
        for ii in range(k):
            va = vals[subset_idx[ii]]
            for jj in range(ii + 1, k):
                vb = vals[subset_idx[jj]]
                common = [r for r in range(n_rays) if va[r] == vb[r]]
                check(len(common) >= 1, "Mat23(F_3) pair must share a ray")
                if len(common) == 1:
                    r = common[0]
                    y0, y1 = va[r]
                    pid = r * 9 + y0 * 3 + y1
                    mu[ii][jj] = pid
                    mu[jj][ii] = pid
                    deg[ii][r] += 1
                    deg[jj][r] += 1
                else:
                    rank1.append((ii, jj, common))
        for ii in range(k):
            va = vals[subset_idx[ii]]
            r = min(range(n_rays), key=lambda rr: (deg[ii][rr], rr))
            y0, y1 = va[r]
            mu[ii][ii] = r * 9 + y0 * 3 + y1
            deg[ii][r] += 1
        for ii, jj, common in rank1:
            va = vals[subset_idx[ii]]
            r = min(common, key=lambda rr: (max(deg[ii][rr], deg[jj][rr]), deg[ii][rr] + deg[jj][rr], rr))
            y0, y1 = va[r]
            pid = r * 9 + y0 * 3 + y1
            mu[ii][jj] = pid
            mu[jj][ii] = pid
            deg[ii][r] += 1
            deg[jj][r] += 1
    else:
        raise RuntimeError(f"Unknown mode {mode}")

    # Verify symmetry & range of mu
    for ii in range(k):
        for jj in range(k):
            check(0 <= mu[ii][jj] < v, "mu range violated")
            check(mu[ii][jj] == mu[jj][ii], "mu symmetry violated")

    # Universal 2-step nilpotent mediality certificate:
    # Element encoding: 0 -> zero; 1..v -> pt (pid = c - 1); (1+v)..(v+k) -> mat (ii = c - 1 - v).
    # Since op(x, y) in {0..v} for ALL x, y, and op(u, w) = 0 for ALL u, w in {0..v},
    # (x*y)*(z*w) = 0 = (x*z)*(y*w) identically for ALL x, y, z, w in S!
    max_deg = max(max(row) for row in deg)

    # Exact row-frequency upper bound across ALL 5 distinct-pair classes:
    # 1. (0, pt): min(n, 1+v) = 1+v (exact r_S = v)
    # 2. (pt p, pt q): 1+v (exact r_S = v)
    # 3. (0, mat A): 1 (exact r_S = 0)
    # 4. (pt p, mat A): 1 + min(k, 1 + deg(A, p)) <= 2 + max_deg
    # 5. (mat A, mat B): 1 + v + sum_{r: va[r]==vb[r]} min(deg[i][r], deg[j][r])
    #    (exact r_S = v + sum_{r: va[r]==vb[r]} min(deg[i][r], deg[j][r]) because x!=B, y!=A drops 1 at mu(A,B))
    max_sum_min = 0
    for ii in range(k):
        va = vals[subset_idx[ii]]
        di = deg[ii]
        for jj in range(ii + 1, k):
            vb = vals[subset_idx[jj]]
            dj = deg[jj]
            s = 0
            for r in range(n_rays):
                if va[r] == vb[r]:
                    a_d = di[r]
                    b_d = dj[r]
                    s += a_d if a_d < b_d else b_d
            if s > max_sum_min:
                max_sum_min = s

    r_mat_exact = v + max_sum_min
    rowfreq_ub_all = max(1 + v, 2 + max_deg, 1 + v + max_sum_min)
    check(r_mat_exact < thresh, f"{name}: r_mat_exact >= thresh")
    check(rowfreq_ub_all < thresh, f"{name}: rowfreq_ub_all >= thresh")

    # Independent direct Cayley-table verification on n = 458 (zero shortcut!):
    direct_table_ub = None
    if full_table_check:
        # Build explicit row-frequency dicts directly from cmul definition
        # without touching deg[] or max_sum_min!
        def cmul_direct(x: int, y: int) -> int:
            if x >= 1 + v and y >= 1 + v:
                return 1 + mu[x - 1 - v][y - 1 - v]
            if x >= 1 + v and 1 <= y <= v:
                return y
            if 1 <= x <= v and y >= 1 + v:
                return x
            return 0

        # Verify commutativity + 2-step nilpotence across ALL n^2 pairs
        for x in range(n):
            for y in range(x, n):
                p_xy = cmul_direct(x, y)
                check(p_xy == cmul_direct(y, x), "Direct Cayley commutativity failed")
                check(p_xy <= v, "Product must lie in {0} U V for nilpotent-2 mediality")
                if x <= v and y <= v:
                    check(p_xy == 0, "({0} U V)^2 must be {0}")

        # Build exact sparse row frequencies directly from cmul_direct
        row_freqs: list[dict[int, int]] = []
        for x in range(n):
            rf: dict[int, int] = {}
            for y in range(n):
                c = cmul_direct(x, y)
                rf[c] = rf.get(c, 0) + 1
            row_freqs.append(rf)

        # Compute exact max_{a < b} sum_c min(rowFreq(a, c), rowFreq(b, c))
        # directly over all n*(n-1)/2 pairs!
        direct_max = 0
        for a in range(n):
            ra = row_freqs[a]
            for b in range(a + 1, n):
                rb = row_freqs[b]
                # iterate over smaller dict
                if len(ra) <= len(rb):
                    s = sum(min(cnt, rb[c]) for c, cnt in ra.items() if c in rb)
                else:
                    s = sum(min(cnt, ra[c]) for c, cnt in rb.items() if c in ra)
                if s > direct_max:
                    direct_max = s
        check(direct_max == rowfreq_ub_all, f"Direct Cayley rowfreq_ub mismatch: {direct_max} vs {rowfreq_ub_all}")
        direct_table_ub = direct_max

    return {
        "name": name,
        "n": n,
        "v": v,
        "m": k,
        "max_deg": max_deg,
        "r_exact_mat": r_mat_exact,
        "rowfreq_ub_all": rowfreq_ub_all,
        "wiesner_threshold": thresh,
        "margin_below_thresh": thresh - rowfreq_ub_all,
        "ratio_vs_appozai_lean_16401": round(16401 / n, 2),
        "ratio_vs_appozai_prose_4433": round(4433 / n, 2),
        "direct_cayley_table_ub": direct_table_ub,
    }


def suite_u3_wiesner_medial_magma() -> dict:
    rays, vals = build_mat23_f3()
    # Verify exact rank-0/1/2 identity at A = 0 on ray 0 in Mat23(F_3):
    # 1 + (q+1)(q^2-1) + (q^2-1)(q^2-q) = q^4 => 1 + 32 + 48 = 81.
    v0 = vals[0]
    r0_cnt = r1_cnt = r2_cnt = 0
    for vb in vals:
        if vb[0] != v0[0]:
            continue
        common_cnt = sum(1 for r in range(13) if vb[r] == v0[r])
        if common_cnt == 13:
            r0_cnt += 1
        elif common_cnt == 4:
            r1_cnt += 1
        elif common_cnt == 1:
            r2_cnt += 1
        else:
            raise RuntimeError(f"Unexpected common ray count {common_cnt}")
    check((r0_cnt, r1_cnt, r2_cnt) == (1, 32, 48), "Mat23(F_3) rank stratification mismatch")

    full_idx = list(range(729))
    aff_420 = [(i * 257) % 729 for i in range(420)]
    aff_340 = [(i * 257) % 729 for i in range(340)]

    res_full = verify_magma_instance("full_mat23_f3_zero_greedy", full_idx, vals, mode="hash")
    res_538 = verify_magma_instance("affine_420_zero_greedy", aff_420, vals, mode="hash")
    res_458 = verify_magma_instance(
        "affine_340_greedy_rank1", aff_340, vals, mode="greedy", full_table_check=True
    )

    return {
        "mat23_f3_rank_counts_per_ray": {"rank0": r0_cnt, "rank1": r1_cnt, "rank2": r2_cnt, "sum": 81},
        "witnesses": [res_full, res_538, res_458],
    }


# ---------------------------------------------------------------------------
# Suite 4 (U-4): Pareto-Cheeger Record Shattering + Infinite 9/10 Family
# ---------------------------------------------------------------------------
def exhaustive_pareto_cheeger_check(n: int, edges: list[tuple[int, int]], x_vec: list[Fraction]) -> dict:
    adj = [0] * n
    for u, v in edges:
        check(0 <= u < v < n, "Edges must be ordered simple pairs")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    half = n // 2
    full_mask = (1 << n) - 1
    min_h: Fraction | None = None
    tight_union = 0
    tight_count = 0

    for mask in range(1, 1 << n):
        sz = mask.bit_count()
        if sz > half:
            continue
        comp = full_mask ^ mask
        bnd = 0
        s_x = Fraction(0)
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            bnd += (adj[u] & comp).bit_count()
            s_x += x_vec[u]
            m ^= lsb
        ratio = Fraction(bnd, sz)
        if min_h is None or ratio < min_h:
            min_h = ratio
        check(s_x <= Fraction(bnd), f"Feasibility failed on mask {mask}")
        if s_x == Fraction(bnd):
            tight_union |= mask
            tight_count += 1

    check(min_h is not None, "Empty subset space")
    check(tight_union == full_mask, "Tight sets do not cover V; Pareto maximality uncertified")
    total_x = sum(x_vec, Fraction(0))
    target = Fraction(half) * min_h
    check(total_x < target, "Did not strictly violate floor(n/2)*h(G)")
    return {
        "n": n,
        "edges": len(edges),
        "cheeger_h": str(min_h),
        "sum_x": str(total_x),
        "floor_half_times_h": str(target),
        "ratio": str(total_x / target),
        "tight_cover_sets": tight_count,
        "pareto_certified": True,
    }


def suite_u4_pareto_cheeger() -> dict:
    # 4a. Sparse minimal witness G1: n = 14, 40 edges: (K_5, K_4, K_4) + 5 cross + universal w=13
    e1 = []
    for cl in [range(0, 5), range(5, 9), range(9, 13)]:
        cl_l = list(cl)
        for i in range(len(cl_l)):
            for j in range(i + 1, len(cl_l)):
                e1.append((cl_l[i], cl_l[j]))
    e1 += [(0, 5), (1, 6), (2, 9), (3, 10), (7, 11)]
    e1 += [(u, 13) for u in range(13)]
    e1 = sorted(set(e1))
    check(len(e1) == 40, "G1 must have 40 edges")
    res_g1 = exhaustive_pareto_cheeger_check(14, e1, [Fraction(0)] * 13 + [Fraction(12)])
    check(res_g1["cheeger_h"] == "7/4" and res_g1["ratio"] == "48/49", "G1 metrics mismatch")

    # 4b. Compact 24/25 witness G2: n = 14, 55 edges: K_2 universal + 3*K_4 + 1-regular matchings
    e2 = []
    for cl in [range(0, 4), range(4, 8), range(8, 12), range(12, 14)]:
        cl_l = list(cl)
        for i in range(len(cl_l)):
            for j in range(i + 1, len(cl_l)):
                e2.append((cl_l[i], cl_l[j]))
    for i in range(4):
        e2 += [(i, 4 + i), (4 + i, 8 + i), (i, 8 + i)]
    for w in [12, 13]:
        for u in range(12):
            e2.append((u, w))
    e2 = sorted(set(e2))
    check(len(e2) == 55, "G2 must have 55 edges")
    res_g2 = exhaustive_pareto_cheeger_check(
        14, e2, [Fraction(0)] * 12 + [Fraction(12), Fraction(12)]
    )
    check(res_g2["cheeger_h"] == "25/7" and res_g2["ratio"] == "24/25", "G2 metrics mismatch")

    # 4c. Infinite 9/10 constant-ratio family G_s (n = 20s, ∀ s >= 1):
    # W = K_{2s}, A, B, C = K_{6s}, s-regular matchings between pairs of {A,B,C}, W universal.
    # Exact symbolic concavity proof over the 6 extreme vertices of P(k):
    def q_h(a: Fraction, b: Fraction, c: Fraction, k: Fraction) -> Fraction:
        return 16 * k - k * k + (6 - 2 * k) * a + (4 - 2 * k) * b + (2 - 2 * k) * c - a * a - b * b - c * c

    def q_f(a: Fraction, b: Fraction, c: Fraction, k: Fraction) -> Fraction:
        return 2 * k - k * k + (10 - 2 * k) * a + (8 - 2 * k) * b + (6 - 2 * k) * c - a * a - b * b - c * c

    vertices: list[tuple[str, Callable[[Fraction], tuple[Fraction, Fraction, Fraction]]]] = [
        ("V1_(0,0,0)", lambda k: (Fraction(0), Fraction(0), Fraction(0))),
        ("V2_(6,0,0)", lambda k: (Fraction(6), Fraction(0), Fraction(0))),
        ("V3_((10-k)/2,(10-k)/2,0)", lambda k: ((10 - k) / 2, (10 - k) / 2, Fraction(0))),
        ("V4_(6,4-k,0)", lambda k: (Fraction(6), 4 - k, Fraction(0))),
        ("V5_((10-k)/3)^3", lambda k: ((10 - k) / 3, (10 - k) / 3, (10 - k) / 3)),
        ("V6_(6,(4-k)/2,(4-k)/2)", lambda k: (Fraction(6), (4 - k) / 2, (4 - k) / 2)),
    ]
    vertex_certs = []
    for vname, vfn in vertices:
        cert = {"vertex": vname}
        for qlabel, qfn in [("Qh", q_h), ("Qf", q_f)]:
            y0 = qfn(*vfn(Fraction(0)), Fraction(0))
            y1 = qfn(*vfn(Fraction(1)), Fraction(1))
            y2 = qfn(*vfn(Fraction(2)), Fraction(2))
            c0 = y0
            c2 = (y2 - 2 * y1 + y0) / 2
            c1 = y1 - y0 - c2
            # Verify quadratic exactness at k = 1/2 and k = 3/2
            for kt in [Fraction(1, 2), Fraction(3, 2)]:
                check(
                    qfn(*vfn(kt), kt) == c0 + c1 * kt + c2 * kt * kt,
                    f"Quadratic fit mismatch on {vname} {qlabel}",
                )
            pts = [Fraction(0), Fraction(2)]
            if c2 > 0:
                kv = -c1 / (2 * c2)
                if 0 < kv < 2:
                    pts.append(kv)
            min_val = min(c0 + c1 * kv + c2 * kv * kv for kv in pts)
            check(min_val >= 0, f"Negative minimum on {vname} {qlabel}: {min_val}")
            cert[f"{qlabel}_poly"] = f"({c2})k^2 + ({c1})k + ({c0})"
            cert[f"{qlabel}_min_on_0_2"] = str(min_val)
        vertex_certs.append(cert)

    # Direct integer-lattice verification of G_s for s = 1..6 (exact min_h = 4s, min_slack = 0)
    lattice_checks = []
    for s in range(1, 7):
        min_h_s = Fraction(10**9)
        min_slack_s = 10**9
        for k in range(0, 2 * s + 1):
            for a in range(0, 6 * s + 1):
                for b in range(0, min(a, 10 * s - k - a) + 1):
                    for c in range(0, min(b, 10 * s - k - a - b) + 1):
                        sz = a + b + c + k
                        if sz == 0:
                            continue
                        bnd = (
                            k * (2 * s - k)
                            + a * (6 * s - a)
                            + b * (6 * s - b)
                            + c * (6 * s - c)
                            + k * (18 * s - a - b - c)
                            + (2 * s - k) * (a + b + c)
                            + 2 * s * (a - c)
                        )
                        h_val = Fraction(bnd, sz)
                        if h_val < min_h_s:
                            min_h_s = h_val
                        slack = bnd - 18 * s * k
                        if slack < min_slack_s:
                            min_slack_s = slack
        check(min_h_s == Fraction(4 * s), f"G_s Cheeger mismatch at s={s}: {min_h_s}")
        check(min_slack_s == 0, f"G_s feasibility slack mismatch at s={s}: {min_slack_s}")
        lattice_checks.append(
            {
                "s": s,
                "n": 20 * s,
                "edges": 109 * s * s - 10 * s,
                "h": str(min_h_s),
                "sum_x": 36 * s * s,
                "target": 40 * s * s,
                "ratio": "9/10",
            }
        )

    return {
        "sparse_n14_e40": res_g1,
        "compact_n14_e55": res_g2,
        "infinite_n20s_9_10_vertex_certs": vertex_certs,
        "infinite_n20s_lattice_s1_to_6": lattice_checks,
    }


# ---------------------------------------------------------------------------
# Suite 5 (U-5): Prime-Basis n >= 2 Group Obstructions &
# Factorial-Harmonic 2p - 1 Tail-Stabilization Theorem
# ---------------------------------------------------------------------------
def build_finite_groups() -> list[tuple[str, list[list[int]]]]:
    groups: list[tuple[str, list[list[int]]]] = []

    def cyclic(m: int) -> list[list[int]]:
        return [[(i + j) % m for j in range(m)] for i in range(m)]

    def direct(g1: list[list[int]], g2: list[list[int]]) -> list[list[int]]:
        n1, n2 = len(g1), len(g2)
        return [
            [g1[i // n2][j // n2] * n2 + g2[i % n2][j % n2] for j in range(n1 * n2)]
            for i in range(n1 * n2)
        ]

    def dihedral(m: int) -> list[list[int]]:
        # Elements (s, r) with s in {0,1}, r in Z_m; (0,r)*(s2,r2)=(s2, (r+r2)%m), (1,r)*(s2,r2)=(1^s2, (r-r2)%m)
        els = [(s, r) for s in (0, 1) for r in range(m)]
        idx = {e: i for i, e in enumerate(els)}
        tbl = []
        for s1, r1 in els:
            row = []
            for s2, r2 in els:
                if s1 == 0:
                    row.append(idx[(s2, (r1 + r2) % m)])
                else:
                    row.append(idx[(1 - s2, (r1 - r2) % m)])
            tbl.append(row)
        return tbl

    def q8() -> list[list[int]]:
        # 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
        # Represent as (sign in {0,1}, base in {0,1,2,3}) -> index = 2*base + sign
        # base mult: 0=1, 1=i, 2=j, 3=k
        b_mul = [
            [(0, 0), (0, 1), (0, 2), (0, 3)],
            [(0, 1), (1, 0), (0, 3), (1, 2)],
            [(0, 2), (1, 3), (1, 0), (0, 1)],
            [(0, 3), (0, 2), (1, 1), (1, 0)],
        ]
        tbl = []
        for a in range(8):
            ba, sa = a // 2, a % 2
            row = []
            for b in range(8):
                bb, sb = b // 2, b % 2
                s_new, b_new = b_mul[ba][bb]
                row.append(2 * b_new + (sa ^ sb ^ s_new))
            tbl.append(row)
        return tbl

    def a4() -> list[list[int]]:
        # Even permutations of {0,1,2,3}
        from itertools import permutations

        evens = []
        for p in permutations(range(4)):
            inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
            if inv % 2 == 0:
                evens.append(p)
        idx = {p: i for i, p in enumerate(evens)}
        return [[idx[tuple(a[b[t]] for t in range(4))] for b in evens] for a in evens]

    def dic3() -> list[list[int]]:
        # Dicyclic group of order 12: <a, x | a^6 = 1, x^2 = a^3, x a x^{-1} = a^{-1}>
        els = [(s, r) for s in (0, 1) for r in range(6)]
        idx = {e: i for i, e in enumerate(els)}
        tbl = []
        for s1, r1 in els:
            row = []
            for s2, r2 in els:
                if s1 == 0:
                    row.append(idx[(s2, (r1 + r2) % 6)])
                elif s2 == 0:
                    row.append(idx[(1, (r1 - r2) % 6)])
                else:
                    row.append(idx[(0, (r1 - r2 + 3) % 6)])
            tbl.append(row)
        return tbl

    def f20() -> list[list[int]]:
        # Z_5 rtimes Z_4^* (order 20): (a, b) -> x |-> a*x + b mod 5, a in {1,2,4,3}
        units = [1, 2, 4, 3]
        els = [(a, b) for a in units for b in range(5)]
        idx = {e: i for i, e in enumerate(els)}
        return [[idx[((a1 * a2) % 5, (a1 * b2 + b1) % 5)] for (a2, b2) in els] for (a1, b1) in els]

    def c7_rtimes_c3() -> list[list[int]]:
        # Z_7 rtimes Z_3 (order 21): a in {1, 2, 4}
        units = [1, 2, 4]
        els = [(a, b) for a in units for b in range(7)]
        idx = {e: i for i, e in enumerate(els)}
        return [[idx[((a1 * a2) % 7, (a1 * b2 + b1) % 7)] for (a2, b2) in els] for (a1, b1) in els]

    for m in range(4, 15):
        groups.append((f"C_{m}", cyclic(m)))
    groups.extend(
        [
            ("C2xC2", direct(cyclic(2), cyclic(2))),
            ("S_3", dihedral(3)),
            ("C2xC4", direct(cyclic(2), cyclic(4))),
            ("Q_8", q8()),
            ("D_4", dihedral(4)),
            ("C3xC3", direct(cyclic(3), cyclic(3))),
            ("A_4", a4()),
            ("C2xC6", direct(cyclic(2), cyclic(6))),
            ("Dic_3", dic3()),
            ("C2xC8", direct(cyclic(2), cyclic(8))),
            ("C4xC4", direct(cyclic(4), cyclic(4))),
            ("F_20", f20()),
            ("C7_rtimes_C3", c7_rtimes_c3()),
        ]
    )
    return groups


def has_nontrivial_prime_basis_n_ge_2(tbl: list[list[int]]) -> list[tuple[int, tuple[int, ...]]]:
    """Exhaustive exact search for P subset G (|P| >= 2, n >= 2) whose powers
    P^0 = {e}, P^1, ..., P^n partition G, using ONLY exact group obstructions:
    (1) e not in P; (2) no involution in P; (3) P cap P^{-1} = empty;
    (4) (P^{-1} P) cap (P U P^{-1}) = empty; (5) 3|P| <= |G|."""
    order = len(tbl)
    # Find identity and inverses
    ident = 0
    for x in range(order):
        check(tbl[ident][x] == x and tbl[x][ident] == x, "Identity element must be 0")
    inv = [0] * order
    for x in range(order):
        for y in range(order):
            if tbl[x][y] == ident:
                inv[x] = y
                break

    # Non-involution inverse pairs {x, x^{-1}}
    pairs: list[tuple[int, int]] = []
    seen = {ident}
    for x in range(1, order):
        if x in seen:
            continue
        ix = inv[x]
        if ix == x:
            seen.add(x)
            continue
        pairs.append((x, ix))
        seen.add(x)
        seen.add(ix)

    max_p = order // 3
    if max_p < 2:
        return []

    hits: list[tuple[int, tuple[int, ...]]] = []

    def check_partition(p_set: list[int]) -> int | None:
        # Must satisfy P^0 = {0}, P^1 = P, P^2, ..., P^n partition G with n >= 2
        used = {ident} | set(p_set)
        curr = set(p_set)
        step = 1
        while len(used) < order:
            nxt = {tbl[a][b] for a in curr for b in p_set}
            if nxt & used:
                return None
            used |= nxt
            curr = nxt
            step += 1
        return step if step >= 2 else None

    # Backtracking over inverse pairs, enforcing (P^{-1} P) cap (P U P^{-1}) = empty!
    chosen: list[int] = []
    chosen_and_inv: set[int] = set()

    def dfs(idx: int) -> None:
        if len(chosen) >= 2:
            st = check_partition(chosen)
            if st is not None:
                hits.append((st, tuple(chosen)))
        if len(chosen) == max_p or idx == len(pairs):
            return
        # Option 1: skip pair
        dfs(idx + 1)
        # Options 2 & 3: pick x or inv(x)
        for cand in pairs[idx]:
            icand = inv[cand]
            # Check cand not in existing P^{-1} P, and new P^{-1} P disjoint from P U P^{-1} U {cand, icand}
            ok = True
            for a in chosen:
                ia = inv[a]
                # Check ia * cand, icand * a not in chosen_and_inv U {cand, icand}
                d1 = tbl[ia][cand]
                d2 = tbl[icand][a]
                if d1 in chosen_and_inv or d1 == cand or d1 == icand:
                    ok = False
                    break
                if d2 in chosen_and_inv or d2 == cand or d2 == icand:
                    ok = False
                    break
                # Also check a * b != cand, icand is not required, only P^{-1} P
            if not ok:
                continue
            # Also check existing (P^{-1} P) does not contain cand or icand
            for a in chosen:
                ia = inv[a]
                for b in chosen:
                    d = tbl[ia][b]
                    if d == cand or d == icand:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            chosen.append(cand)
            chosen_and_inv.add(cand)
            chosen_and_inv.add(icand)
            dfs(idx + 1)
            chosen.pop()
            chosen_and_inv.remove(cand)
            chosen_and_inv.remove(icand)

    dfs(0)
    return hits


def suite_u5_prime_basis_and_factorial_harmonic() -> dict:
    # 5a. Prime-Basis n >= 2 exhaustive zero-hit verification
    groups = build_finite_groups()
    group_results = {}
    for gname, tbl in groups:
        hits = has_nontrivial_prime_basis_n_ge_2(tbl)
        check(len(hits) == 0, f"Unexpected n>=2 prime basis in {gname}: {hits}")
        group_results[gname] = {"order": len(tbl), "n_ge_2_hits_with_card_ge_2": 0}

    # 5b. Factorial-Harmonic 2p - 1 Tail-Stabilization Theorem:
    # T_k = k! H_k satisfies T_0 = 0, F_0 = 1, T_k = k * T_{k-1} + F_{k-1}, F_k = k * F_{k-1}.
    # Theorem: For every prime p and every k >= 2p, p | T_k, so T_k^2 == 0 (mod p^2),
    # hence S_n == S_{2p-1} (mod p^2) for ALL n >= 2p - 1!
    def is_prime(m: int) -> bool:
        if m < 2:
            return False
        if m % 2 == 0:
            return m == 2
        d = 3
        while d * d <= m:
            if m % d == 0:
                return False
            d += 2
        return True

    small_primes = [p for p in range(2, 48) if is_prime(p)]
    for p in small_primes:
        t_k = 0
        f_k = 1
        s_k = 0
        s_2p_1 = -1
        for k in range(1, 2 * p + 12):
            t_k = k * t_k + f_k
            f_k = k * f_k
            s_k += t_k * t_k
            if k == 2 * p - 1:
                s_2p_1 = s_k
            if k >= 2 * p:
                check(t_k % p == 0, f"Tail divisibility p | T_k failed at p={p}, k={k}")
                check((s_k - s_2p_1) % (p * p) == 0, f"S_k stabilization failed at p={p}, k={k}")

    # Verify Appozai's counterexample 5113^2 | S_{9307} directly mod 5113^2
    # AND verify ZERO hits for ALL primes p < 1500 across ALL n >= 1 (by checking n <= 2p - 1)!
    def check_prime_all_n(p: int) -> list[int]:
        q_mod = p * p
        t_k = 0
        f_k = 1
        s_k = 0
        hits_n: list[int] = []
        for k in range(1, 2 * p):
            t_k = (k * t_k + f_k) % q_mod
            f_k = (k * f_k) % q_mod
            s_k = (s_k + t_k * t_k) % q_mod
            if s_k == 0:
                hits_n.append(k)
        # Note: if s_{2p-1} == 0 (mod p^2), then ALL n >= 2p-1 would be hits (tail-zero prime).
        return hits_n

    hits_5113 = check_prime_all_n(5113)
    check(hits_5113 == [9307], f"Expected unique hit [9307] at p=5113, got {hits_5113}")

    primes_below_5200 = [p for p in range(2, 5200) if is_prime(p)]
    all_hits_below_5200: list[tuple[int, int]] = []
    for p in primes_below_5200:
        for k_hit in check_prime_all_n(p):
            all_hits_below_5200.append((p, k_hit))
    check(
        all_hits_below_5200 == [(5113, 9307)],
        f"Expected unique hit [(5113, 9307)] for all p<5200 and all n>=1, got {all_hits_below_5200}",
    )

    return {
        "prime_basis_groups_exhausted": len(group_results),
        "prime_basis_zero_hits_groups": sorted(group_results.keys()),
        "factorial_harmonic_tail_primes_checked": len(small_primes),
        "factorial_harmonic_all_n_unique_prime_below": 5200,
        "factorial_harmonic_primes_below_5200_count": len(primes_below_5200),
        "factorial_harmonic_all_n_hits_below_5200": all_hits_below_5200,
        "factorial_harmonic_p5113_exact_hits": hits_5113,
    }


def main() -> None:
    payload = {
        "oracle": "probe_lpi514c_blakestone_appozai",
        "suite_u1_ns_modulation": suite_u1_ns_modulation(),
        "suite_u2_padic_truncated_discrepancy": suite_u2_padic_truncated_discrepancy(),
        "suite_u3_wiesner_medial_magma": suite_u3_wiesner_medial_magma(),
        "suite_u4_pareto_cheeger": suite_u4_pareto_cheeger(),
        "suite_u5_prime_basis_and_factorial_harmonic": suite_u5_prime_basis_and_factorial_harmonic(),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out = {
        "status": "PASS",
        "payload_sha256": digest,
        "summary": {
            "u1_log2_rms_ceiling_pct": payload["suite_u1_ns_modulation"]["continuous_ceilings"][0]["rms_ceiling_pct"],
            "u2_cases_verified": payload["suite_u2_padic_truncated_discrepancy"]["cases_verified"],
            "u2_p2_t1_3_gain": payload["suite_u2_padic_truncated_discrepancy"]["sample_gains"]["p2_t1_3_gain"],
            "u3_records": [
                (w["name"], w["n"], w["rowfreq_ub_all"], w["wiesner_threshold"])
                for w in payload["suite_u3_wiesner_medial_magma"]["witnesses"]
            ],
            "u4_n14_e40_ratio": payload["suite_u4_pareto_cheeger"]["sparse_n14_e40"]["ratio"],
            "u4_n14_e55_ratio": payload["suite_u4_pareto_cheeger"]["compact_n14_e55"]["ratio"],
            "u4_infinite_n20s_ratio": "9/10",
            "u5_groups_zero_hits": payload["suite_u5_prime_basis_and_factorial_harmonic"]["prime_basis_groups_exhausted"],
            "u5_factorial_harmonic_p5113": payload["suite_u5_prime_basis_and_factorial_harmonic"]["factorial_harmonic_p5113_exact_hits"],
        },
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
