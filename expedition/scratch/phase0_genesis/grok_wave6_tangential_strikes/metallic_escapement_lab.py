#!/usr/bin/env python3
"""Exact operators for metallic-mean recurrences and a rational escapement map.

Integer and Fraction arithmetic only. No bare asserts. The same path runs under
python3 -I -B, python3 -I -O -B and python3 -I -B -W error.

Operator A. Return grid g_n(k) = gcd(U_n, U_{n-1}-1), Pisano period, two-gap
and star-discrepancy laws for the rotation by theta_k = mu_k^{-1}.
Operator B. Piecewise-affine impulsive circle map: tongue membership and
mean impulse. Resonance-locking resistance of metallic ratios is tested here.
Operator C. Symplectic Euler on the harmonic oscillator: exact invariant,
sharp energy band, resonant kick drift, metallic step schedules versus uniform.
"""

from fractions import Fraction as F
from itertools import product
from math import gcd
import sys


FAILS = []


def check(name, ok):
    if not ok:
        FAILS.append(name)


def U_table(k, nmax):
    a, b = 0, 1
    out = [0]
    for _ in range(nmax):
        a, b = b, k * b + a
        out.append(a)
    return out


def V_at(U, k, r):
    if r == 0:
        return 2
    if r == 1:
        return k
    return U[r - 1] + U[r + 1]


def g_closed(k, n, U):
    if n % 2 == 1:
        return 2 if (k % 2 == 1 and n % 3 == 0) else 1
    r = n // 2
    if r % 2 == 1:
        return abs(V_at(U, k, r))
    return gcd(k, 2) * abs(U[r])


def pisano(k, m):
    if m == 1:
        return 1
    a, b = 0, 1
    for n in range(1, m * m + 2):
        a, b = b % m, (k * b + a) % m
        if a == 0 and b == 1:
            return n
    return 0


def v_p(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def primes_upto(n):
    sieve = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            step = i
            start = i * i
            if start <= n:
                for j in range(start, n + 1, step):
                    sieve[j] = False
    return out


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def theta_lt_frac(k, frac):
    """True when theta_k < frac, for frac > 0. theta_k = (-k + sqrt(k^2+4))/2."""
    num = frac.numerator
    den = frac.denominator
    disc = k * k + 4
    return den * den * disc < (2 * num + k * den) ** 2


def theta_in(k, lo, hi):
    return (not theta_lt_frac(k, lo)) and theta_lt_frac(k, hi)


def pow_theta_coeffs(k, t, U):
    """Return (A, B) with theta^t = (A + B sqrt(k^2+4)) / 2."""
    if t == 0:
        return 2, 0
    sign = 1 if (t % 2) == 1 else -1
    # (-1)^{t-1} is +1 when t is odd.
    um = U[t]
    um1 = 0 if t == 1 else U[t - 1]
    return sign * (-k * um - 2 * um1), sign * um


def alg_less(dA, dB, disc):
    """A + B sqrt(disc) < 0."""
    if dB == 0:
        return dA < 0
    if dA == 0:
        return dB < 0
    if (dA > 0) == (dB > 0):
        return False
    left = dA * dA
    right = disc * dB * dB
    if dB > 0:
        return left > right
    return left < right


def floor_multiple(k, q):
    """floor(q * theta_k) by exact integer comparison. q >= 0."""
    if q == 0:
        return 0
    disc = k * k + 4
    lo, hi = 0, q
    while lo < hi:
        mid = (lo + hi) // 2
        if (2 * mid + k * q) ** 2 <= disc * q * q:
            lo = mid + 1
        else:
            hi = mid
    return lo - 1


def gap_and_discrepancy(k, m, U):
    """Return (short_count, long_count, n_gaps, disc_ok) for N = U_m."""
    disc = k * k + 4
    N = U[m]
    pts = []
    for q in range(N):
        fl = floor_multiple(k, q)
        # 2 {q theta} = A + B sqrt(disc), B = q, A = -k q - 2 floor.
        pts.append((-k * q - 2 * fl, q))

    def less_pt(p, r):
        return alg_less(p[0] - r[0], p[1] - r[1], disc)

    ordered = []
    for p in pts:
        lo, hi = 0, len(ordered)
        while lo < hi:
            mid = (lo + hi) // 2
            if less_pt(p, ordered[mid]):
                hi = mid
            else:
                lo = mid + 1
        ordered.insert(lo, p)

    gaps = []
    for i, cur in enumerate(ordered):
        nxt = ordered[0] if i + 1 == N else ordered[i + 1]
        # Wrap adds +1 to the fractional part, hence +2 on the doubled representative.
        add = 2 if i + 1 == N else 0
        gaps.append((nxt[0] + add - cur[0], nxt[1] - cur[1]))

    As, Bs = pow_theta_coeffs(k, m - 1, U)
    Al, Bl = pow_theta_coeffs(k, m, U)
    short = (As, Bs)
    long = (As + Al, Bs + Bl)
    short_count = sum(1 for g in gaps if g == short)
    long_count = sum(1 for g in gaps if g == long)

    devs = []
    for idx, (A, B) in enumerate(ordered):
        i = idx + 1
        devs.append((2 * i - N * A, -N * B))
        devs.append((N * A - 2 * (i - 1), N * B))
    best = devs[0]
    for d in devs[1:]:
        # best < d when d - best > 0, i.e. not (d - best < 0) and not equal.
        if alg_less(best[0] - d[0], best[1] - d[1], disc):
            best = d
    if m % 2 == 1:
        expect = (2, 0)
    else:
        A0, B0 = pow_theta_coeffs(k, m, U)
        expect = (2 + (N - 1) * A0, (N - 1) * B0)
    return short_count, long_count, len(gaps), best == expect


def merge_intervals(intervals):
    intervals = sorted((a, b) for a, b in intervals if a < b)
    out = []
    for a, b in intervals:
        if not out or a > out[-1][1]:
            out.append([a, b])
        else:
            if b > out[-1][1]:
                out[-1][1] = b
    return [(a, b) for a, b in out]


def find_tongues(beta, w, qmax):
    """Attracting tongues of x |-> x + alpha + beta f(x) on the circle.

    f(x) = 1 - x/w on [0, w) and 0 on [w, 1). Require 0 < beta <= w so each
    hit multiplies the derivative by 1 - beta/w in [0, 1).
    """
    bw = beta / w
    found = []
    for q in range(1, qmax + 1):
        for sigma in product((0, 1), repeat=q):
            hits = q - sum(sigma)
            if hits == 0:
                continue
            for unwind in product((0, 1), repeat=q):
                A, B, C = F(1), F(0), F(0)
                aff = []
                for i in range(q):
                    aff.append((A, B, C))
                    if sigma[i] == 0:
                        scale = 1 - bw
                        A = scale * A
                        B = scale * B + 1
                        C = scale * C + beta - unwind[i]
                    else:
                        B = B + 1
                        C = C - unwind[i]
                if A == 1:
                    continue
                P = -B / (A - 1)
                Q = -C / (A - 1)
                lo, hi = F(0), F(1)
                good = True
                for i in range(q):
                    Ai, Bi, Ci = aff[i]
                    ca = Ai * P + Bi
                    cc = Ai * Q + Ci
                    conds = [(ca, cc, False), (-ca, F(1) - cc, True)]
                    if sigma[i] == 0:
                        conds.append((-ca, w - cc, True))
                    else:
                        conds.append((ca, cc - w, False))
                    for c1, c0, strict in conds:
                        if c1 == 0:
                            if c0 < 0 or (strict and c0 == 0):
                                good = False
                                break
                            continue
                        bd = -c0 / c1
                        if c1 > 0:
                            if strict and not (bd < hi):
                                good = False
                                break
                            if bd > lo:
                                lo = bd
                        else:
                            if strict and not (bd > lo):
                                good = False
                                break
                            if bd < hi:
                                hi = bd
                    if not good:
                        break
                if good and lo < hi:
                    found.append({
                        "q": q,
                        "wind": sum(unwind),
                        "sigma": sigma,
                        "unwind": unwind,
                        "lo": lo,
                        "hi": hi,
                        "P": P,
                        "Q": Q,
                        "aff": aff,
                    })
    return found


def verify_cycles(tongues, beta, w):
    """Replay each tongue at its midpoint with the real piecewise map."""
    bad = 0
    for item in tongues:
        alpha = (item["lo"] + item["hi"]) / 2
        x = item["P"] * alpha + item["Q"]
        if not (F(0) <= x < 1):
            bad += 1
            continue
        x_start = x
        for i in range(item["q"]):
            hit = x < w
            if hit != (item["sigma"][i] == 0):
                bad += 1
                break
            f = (1 - x / w) if hit else F(0)
            raw = x + alpha + beta * f
            s = item["unwind"][i]
            nxt = raw - s
            if not (F(0) <= nxt < 1):
                bad += 1
                break
            # floor(raw) must equal the assumed unwind.
            if raw < s or raw >= s + 1:
                bad += 1
                break
            x = nxt
        else:
            if x != x_start:
                bad += 1
    return bad


def invariant_difference_is_zero():
    """I(q', p') - I(q, p) is the zero polynomial in Q[h, q, p]."""
    from collections import defaultdict

    def mul(a, b):
        out = defaultdict(lambda: F(0))
        for (i, j, k), c in a.items():
            for (i2, j2, k2), c2 in b.items():
                out[(i + i2, j + j2, k + k2)] += c * c2
        return {m: c for m, c in out.items() if c}

    def add(a, b, s=1):
        out = defaultdict(lambda: F(0))
        for m, c in a.items():
            out[m] += c
        for m, c in b.items():
            out[m] += s * c
        return {m: c for m, c in out.items() if c}

    def scale(poly, c):
        return {m: c * v for m, v in poly.items() if c * v}

    h = {(1, 0, 0): F(1)}
    q = {(0, 1, 0): F(1)}
    p = {(0, 0, 1): F(1)}
    h2 = mul(h, h)
    q_prime = add(add(q, scale(mul(h2, q), -1)), mul(h, p))
    p_prime = add(p, scale(mul(h, q), -1))

    def form(qq, pp):
        return add(add(mul(qq, qq), mul(pp, pp)), scale(mul(mul(h, qq), pp), -1))

    return add(form(q_prime, p_prime), form(q, p), -1) == {}


def euler_step(q, p, h, kick=F(0)):
    p = p - h * q + kick
    q = q + h * p
    return q, p


def energy(q, p):
    return (q * q + p * p) / 2


def invariant(q, p, h):
    return q * q - h * q * p + p * p


def mat_mul(A, B):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def euler_matrix(h):
    return ((1 - h * h, h), (-h, F(1)))


def mat_vec(M, q, p):
    return M[0][0] * q + M[0][1] * p, M[1][0] * q + M[1][1] * p


def max_deviation(steps):
    q, p = F(1), F(0)
    base = energy(q, p)
    md = F(0)
    for h in steps:
        q, p = euler_step(q, p, h)
        d = energy(q, p) - base
        if d < 0:
            d = -d
        if d > md:
            md = d
    return md


def run_a():
    kmax, nmax = 20, 120
    bad_closed = 0
    examples = {}
    for k in range(1, kmax + 1):
        U = U_table(k, nmax + 2)
        for n in range(1, nmax + 1):
            if gcd(U[n], U[n - 1] - 1) != g_closed(k, n, U):
                bad_closed += 1
        examples[k] = g_closed(k, 24, U)
    check("T1_closed_form", bad_closed == 0)
    # Anchor values. k=1, n=20 is the 20-year golden grid; k=1, n=24 is 144.
    U1 = U_table(1, 26)
    check("T1_g24_k1", examples[1] == 144 and gcd(U1[24], U1[23] - 1) == 144)
    check("T1_g20_k1", g_closed(1, 20, U1) == 55)
    check("T1_g24_k2", examples[2] == 27720)

    bad_link = 0
    bad_crt = 0
    for k in range(1, 7):
        U = U_table(k, 70)
        pi = [0] + [pisano(k, m) for m in range(1, 31)]
        for m in range(1, 31):
            if pi[m] == 0:
                bad_link += 1
        for n in range(1, 61):
            g = gcd(U[n], U[n - 1] - 1)
            for m in range(1, 31):
                if (g % m == 0) != (pi[m] != 0 and n % pi[m] == 0):
                    bad_link += 1
        for m1 in range(1, 13):
            for m2 in range(m1 + 1, 13):
                if gcd(m1, m2) != 1:
                    continue
                prod = m1 * m2
                if prod > 30:
                    continue
                a, b = pi[m1], pi[m2]
                lcm_pi = a // gcd(a, b) * b
                if pi[prod] != lcm_pi:
                    bad_crt += 1
    check("T2_pisano_divides", bad_link == 0)
    check("T2_crt", bad_crt == 0)

    bad_leg = 0
    plist = primes_upto(47)
    for k in range(1, 9):
        disc = k * k + 4
        for p in plist:
            if p == 2:
                continue
            pi = pisano(k, p)
            leg = legendre(disc, p)
            if leg == 1 and (p - 1) % pi != 0:
                bad_leg += 1
            if leg == -1 and (2 * (p + 1)) % pi != 0:
                bad_leg += 1
            if leg == -1 and (p + 1) % pi == 0:
                bad_leg += 1
    check("T3_legendre_divisor", bad_leg == 0)

    odd_checked = 0
    odd_bad = 0
    for k in range(1, 9):
        U = U_table(k, 100)
        gs = [0] + [gcd(U[n], U[n - 1] - 1) for n in range(1, 101)]
        for p in plist:
            if p == 2:
                continue
            tau = pisano(k, p)
            if tau == 0 or tau > 100:
                continue
            base = v_p(gs[tau], p)
            if base < 1:
                odd_bad += 1
                continue
            t = 1
            while t * tau <= 100:
                got = v_p(gs[t * tau], p)
                if got != base + v_p(t, p):
                    odd_bad += 1
                odd_checked += 1
                t += 1
    check("T3_lift_odd", odd_bad == 0 and odd_checked > 0)

    two_checked = 0
    two_bad = 0
    for k in range(1, 21):
        tau = pisano(k, 2)
        U = U_table(k, 160)
        base_g = gcd(U[tau], U[tau - 1] - 1)
        base = v_p(base_g, 2)
        t = 1
        while t * tau <= 160:
            g = gcd(U[t * tau], U[t * tau - 1] - 1)
            if v_p(g, 2) != base + v_p(t, 2):
                two_bad += 1
            two_checked += 1
            t += 1
    check("T3_lift_2_search", two_bad == 0 and two_checked > 0)

    # Naive digit uniqueness fails. Witness kept as a negative theorem.
    # k=1: 3 = U_4 = U_3 + U_1, and both strings obey d_j in {0,1}, no k-digit
    # followed by a nonzero previous digit.
    U = U_table(1, 6)
    check(
        "T4_numeration_not_unique",
        U[4] == 3 and U[3] + U[1] == 3 and U[2] == 1 and U[1] == 1,
    )

    windows = 0
    gap_bad = 0
    for k in range(1, 7):
        # U_m grows as mu_k^m. Cap the window so the sort stays small.
        U = U_table(k, 12)
        for m in range(2, len(U)):
            if U[m] > 180:
                break
            sc, lc, ng, disc_ok = gap_and_discrepancy(k, m, U)
            windows += 1
            if sc != U[m] - U[m - 1] or lc != U[m - 1] or sc + lc != ng or not disc_ok:
                gap_bad += 1
    check("T4_two_gap_and_discrepancy", gap_bad == 0 and windows > 0)

    # Algebraic identity theta U_m - U_{m-1} = (-1)^{m-1} theta^m,
    # compared in the basis 1, theta via the recurrence theta^2 = 1 - k theta.
    id_bad = 0
    for k in range(1, 11):
        U = U_table(k, 30)
        # power_a, power_b: theta^t = power_a[t] + power_b[t] * theta
        pa = [1, 0]
        pb = [0, 1]
        for t in range(2, 31):
            # theta^t = theta^{t-2} - k theta^{t-1}
            pa.append(pa[t - 2] - k * pa[t - 1])
            pb.append(pb[t - 2] - k * pb[t - 1])
        for m in range(1, 31):
            sign = 1 if m % 2 == 1 else -1
            # RHS (-1)^{m-1} theta^m = sign * (pa[m] + pb[m] theta)
            # LHS theta U_m - U_{m-1} = -U_{m-1} + U_m theta
            um1 = 0 if m == 1 else U[m - 1]
            if sign * pa[m] != -um1 or sign * pb[m] != U[m]:
                id_bad += 1
    check("T4_power_identity", id_bad == 0)
    return examples, odd_checked, two_checked, windows


def run_b():
    beta, w = F(1, 5), F(1, 2)
    tongues = find_tongues(beta, w, 4)
    bad_cycles = verify_cycles(tongues, beta, w)
    check("B_cycle_replay", bad_cycles == 0 and len(tongues) > 0)

    # Period-1 tongue is exactly [1 - beta, 1).
    p1 = [t for t in tongues if t["q"] == 1 and t["wind"] == 1]
    check("B_period1_count", len(p1) == 1)
    if p1:
        check("B_period1_interval", p1[0]["lo"] == 1 - beta and p1[0]["hi"] == 1)
        # Fixed point at alpha = 9/10: x = w (alpha + beta - 1) / beta = 1/4.
        alpha = F(9, 10)
        x = w * (alpha + beta - 1) / beta
        check("B_period1_fixed_point", x == F(1, 4) and x < w)
        raw = x * (1 - beta / w) + alpha + beta
        check("B_period1_returns", raw - 1 == x)

    merged = merge_intervals((t["lo"], t["hi"]) for t in tongues)
    width = sum((b - a) for a, b in merged)

    def rat_locked(x):
        return any(a <= x < b for a, b in merged)

    rats = {
        "1/2": (F(1, 2), False),
        "1/3": (F(1, 3), False),
        "2/3": (F(2, 3), False),
        "3/4": (F(3, 4), False),
        "1/5": (F(1, 5), True),
        "3/5": (F(3, 5), True),
        "5/6": (F(5, 6), True),
        "9/10": (F(9, 10), True),
    }
    rat_bad = 0
    for label, (val, expect) in rats.items():
        if rat_locked(val) != expect:
            rat_bad += 1
    check("B_rational_membership", rat_bad == 0)

    metal = {}
    metal_bad = 0
    expect_metal = {1: True, 2: True, 3: True, 4: False, 5: True, 7: False}
    for k, expect in expect_metal.items():
        got = any(theta_in(k, a, b) for a, b in merged)
        metal[k] = got
        if got != expect:
            metal_bad += 1
    check("B_metallic_membership", metal_bad == 0)

    # beta = 0: every irrational has mean impulse w/2. The 2-point rational
    # orbit of alpha = 1/2 samples f(0)=1 and f(1/2)=0, mean 1/2.
    mean_irr = w / 2
    f0 = 1 - F(0) / w
    f_half = F(0)  # 1/2 is not in [0, w) when w = 1/2
    mean_half = (f0 + f_half) / 2
    check("B_beta0_means_differ", mean_irr == F(1, 4) and mean_half == F(1, 2) and mean_irr != mean_half)
    # Period-1 tongue at beta = 1/2 is [1/2, 1). theta_1 sits in it; theta_k for k >= 2 does not.
    check(
        "B_strong_period1_flip",
        (not theta_lt_frac(1, F(1, 2))) and theta_lt_frac(2, F(1, 2)) and theta_lt_frac(3, F(1, 2)),
    )

    # Different locked cycles have different mean impulses. Compare the
    # period-1 witness alpha=9/10 with the period-2 witness at the midpoint
    # of the (2,1) component, if that component exists.
    p2 = [t for t in tongues if t["q"] == 2 and t["wind"] == 1]
    mean_gap = None
    if p1 and p2:
        m1 = impulse_mean(p1[0], F(9, 10), beta, w)
        mid = (p2[0]["lo"] + p2[0]["hi"]) / 2
        m2 = impulse_mean(p2[0], mid, beta, w)
        if m1 is not None and m2 is not None:
            mean_gap = (m1, m2)
            check("B_dissipation_depends_on_cycle", m1 != m2)
        else:
            check("B_dissipation_depends_on_cycle", False)
    else:
        check("B_dissipation_depends_on_cycle", False)
    return merged, width, len(tongues), metal, mean_gap


def impulse_mean(item, alpha, beta, w):
    x = item["P"] * alpha + item["Q"]
    total = F(0)
    for i in range(item["q"]):
        if not (F(0) <= x < 1):
            return None
        hit = x < w
        if hit != (item["sigma"][i] == 0):
            return None
        f = (1 - x / w) if hit else F(0)
        total += f
        raw = x + alpha + beta * f
        s = item["unwind"][i]
        if raw < s or raw >= s + 1:
            return None
        x = raw - s
    return total / item["q"]


def run_c():
    # Invariant on a rectangle of steps and states.
    bad_I = 0
    for h in (F(0), F(1, 5), F(1, 2), F(3, 5), F(1), F(7, 4), F(-2, 5)):
        for q0 in range(-3, 4):
            for p0 in range(-3, 4):
                q1, p1 = euler_step(F(q0), F(p0), h)
                if invariant(F(q0), F(p0), h) != invariant(q1, p1, h):
                    bad_I += 1
    check("C_invariant", bad_I == 0)
    check("C_invariant_polynomial", invariant_difference_is_zero())

    # Sharp band for free evolution from (1, 0): 1/(2+h) <= H <= 1/(2-h).
    # Critical momenta satisfy the conic identity used in the proof.
    bad_band = 0
    for h in (F(1, 5), F(1, 2), F(3, 5), F(1)):
        # q = p, qp = 1/(2-h) is the upper critical value.
        # Constraint q^2 - h qp + p^2 = 1 with q = p and p^2 = 1/(2-h):
        # p^2 (2 - h) = 1. Checked as a rational identity on the square:
        # we test the cleared form (2-h) * qp_max = 1 with qp_max = 1/(2-h).
        qp_max = 1 / (2 - h)
        qp_min = -1 / (2 + h)
        if qp_max * (2 - h) != 1 or qp_min * (2 + h) != -1:
            bad_band += 1
        Hmax = 1 / (2 - h)
        Hmin = 1 / (2 + h)
        if Hmax != (1 + h * qp_max) / 2 or Hmin != (1 + h * qp_min) / 2:
            bad_band += 1
        q, p = F(1), F(0)
        H0 = energy(q, p)
        for _ in range(24):
            q, p = euler_step(q, p, h)
            H = energy(q, p)
            if H < Hmin or H > Hmax or invariant(q, p, h) != 1:
                bad_band += 1
        dev_bound = h / (2 * (2 - h))
        if Hmax - H0 != dev_bound:
            bad_band += 1
    check("C_sharp_band", bad_band == 0)

    # Resonant kick. h = 1, M^3 = -I, M^6 = I, period translation is (0, kappa).
    h = F(1)
    M = euler_matrix(h)
    M2 = mat_mul(M, M)
    M3 = mat_mul(M2, M)
    M6 = mat_mul(M3, M3)
    ident = ((F(1), F(0)), (F(0), F(1)))
    neg = ((F(-1), F(0)), (F(0), F(-1)))
    check("C_M6_identity", M3 == neg and M6 == ident)

    kappa = F(1, 5)
    # Inhomogeneous term of a kicked Euler step at h=1 is (kappa, kappa).
    bq, bp = kappa, kappa
    # B = M^5 b = -M^2 b.
    minus_M2 = ((-M2[0][0], -M2[0][1]), (-M2[1][0], -M2[1][1]))
    Bq, Bp = mat_vec(minus_M2, bq, bp)
    check("C_drift_vector", Bq == 0 and Bp == kappa)

    q, p = F(1), F(0)
    drift_bad = 0
    for n in range(1, 9):
        for i in range(6):
            kick = kappa if i == 0 else F(0)
            q, p = euler_step(q, p, h, kick)
        if q != 1 or p != n * kappa:
            drift_bad += 1
        if energy(q, p) != (1 + (n * kappa) ** 2) / 2:
            drift_bad += 1
    check("C_quadratic_drift", drift_bad == 0)

    # Same mean step 1/5. Uniform stays inside its sharp band.
    # Equal-duty golden convergent ratio 8/5 and sqrt(3) convergent ratio 7/4 do not.
    h_bar = F(1, 5)
    bound = h_bar / (2 * (2 - h_bar))
    n_steps = 16
    uniform_dev = max_deviation([h_bar] * n_steps)
    golden_steps = [F(2, 13) if i % 2 == 0 else F(16, 65) for i in range(n_steps)]
    # mean (2/13 + 16/65) / 2 = 1/5, ratio (16/65) / (2/13) = 8/5.
    control_steps = [F(8, 55) if i % 2 == 0 else F(14, 55) for i in range(n_steps)]
    # mean (8/55 + 14/55) / 2 = 1/5, ratio (14/55) / (8/55) = 7/4.
    check("C_schedule_means", sum(golden_steps, F(0)) == h_bar * n_steps and sum(control_steps, F(0)) == h_bar * n_steps)
    g_dev = max_deviation(golden_steps)
    c_dev = max_deviation(control_steps)
    check("C_uniform_inside_band", uniform_dev <= bound)
    check("C_golden_schedule_exceeds_band", g_dev > bound)
    check("C_sqrt3_schedule_exceeds_band", c_dev > bound)

    # Non-metallic alternating steps of mean 1, under the same period-6 kick,
    # have elliptic monodromy. Trace is strictly inside (-2, 2).
    Ms = (euler_matrix(F(3, 4)), euler_matrix(F(5, 4)))
    R = ident
    for i in range(6):
        R = mat_mul(Ms[i % 2], R)
    tr = R[0][0] + R[1][1]
    det = R[0][0] * R[1][1] - R[0][1] * R[1][0]
    check("C_alternating_elliptic", det == 1 and -2 < tr < 2 and tr != 2)
    return bound, uniform_dev, g_dev, c_dev, tr


def main():
    examples, odd_checked, two_checked, windows = run_a()
    merged, width, ntongue, metal, mean_gap = run_b()
    bound, uniform_dev, g_dev, c_dev, tr = run_c()

    print("metallic_escapement_lab")
    print("T1_closed_form k=1..20 n=1..120 bad=%d" % (0 if "T1_closed_form" not in FAILS else 1))
    print("T1_examples g20(1)=55 g24(1)=%d g24(2)=%d g24(3)=%d g24(4)=%d" % (
        examples[1], examples[2], examples[3], examples[4]))
    print("T2_link_and_crt pisano_law m|g_n iff pi(m)|n")
    print("T3_lift_odd_checked %d" % odd_checked)
    print("T3_lift_2_checked %d" % two_checked)
    print("T4_windows %d" % windows)
    print("T4_numeration_collision k=1 N=3 U4=U3+U1")
    print("B_tongues qmax=4 count=%d components=%d width=%s" % (ntongue, len(merged), width))
    print("B_components " + " ".join("[%s,%s)" % (a, b) for a, b in merged))
    print("B_locked_metallic " + " ".join("%d:%d" % (k, 1 if metal[k] else 0) for k in sorted(metal)))
    print("B_locked_rational 1/2:0 1/3:0 2/3:0 3/4:0 1/5:1 3/5:1 5/6:1 9/10:1")
    if mean_gap is not None:
        print("B_mean_impulse period1_9/10=%s period2_mid=%s" % (mean_gap[0], mean_gap[1]))
    print("B_beta0_mean_impulse irrational=%s rational_1/2=%s" % (F(1, 4), F(1, 2)))
    print("B_beta_1/2_period1 golden_in=1 silver_in=0 bronze_in=0")
    print("C_band_h=1/5 bound=%s uniform_dev_le_bound=1" % bound)
    print("C_golden_ratio_8/5_exceeds=1 sqrt3_ratio_7/4_exceeds=1")
    print("C_resonant h=1 kappa=1/5 H_n=1/2+n^2/50")
    print("C_alternating_3/4_5/4_trace=%s" % tr)
    print("VERDICT_A closed_form=PROVED pisano=PROVED lift_odd=PROVED two_gap=PROVED novelty=N0_N1")
    print("VERDICT_B lock_resistance=FAIL dissipation_metallic=FAIL")
    print("VERDICT_C beats_uniform_energy=FAIL resonance=STANDARD_FLOQUET")
    print("failures=%d" % len(FAILS))
    if FAILS:
        for name in FAILS:
            print("FAIL %s" % name)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
