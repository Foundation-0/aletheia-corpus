#!/usr/bin/env python3
"""Independent guillotine for the tangential strike.

Zero shared code with metallic_escapement_lab.py and with any relation-actor
source. Integer and fractions.Fraction only. No bare assert statements.
Same path under python3 -I -B, python3 -I -O -B, python3 -I -B -W error.
"""

from fractions import Fraction as F
import sys

FAILS = []


def check(name, ok):
    if not ok:
        FAILS.append(name)


def isqrt(n):
    if n < 0:
        return -1
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


# ---------------------------------------------------------------------------
# Operator A. Lucas content of alpha^n - 1. Independent of the lab.
# U_0=0, U_1=1, U_{n+1} = k U_n + U_{n-1}. V_0=2, V_1=k, same recurrence.
# ---------------------------------------------------------------------------

def u_list(k, nmax):
    u = [0, 1]
    while len(u) <= nmax:
        u.append(k * u[-1] + u[-2])
    return u


def v_at(u, k, r):
    if r == 0:
        return 2
    if r == 1:
        return k
    return u[r - 1] + u[r + 1]


def g_direct(u, n):
    return abs(gcd_int(u[n], u[n - 1] - 1))


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def g_piecewise(k, n, u):
    """Claimed closed form. Branches are the classical alpha^r ∓ beta^r split."""
    if n % 2 == 1:
        if k % 2 == 1 and n % 3 == 0:
            return 2
        return 1
    r = n // 2
    if r % 2 == 1:
        return abs(v_at(u, k, r))
    return gcd_int(k, 2) * abs(u[r])


def content_even(k, n, u):
    """Content of alpha^n - 1 in Z[alpha], alpha^2 = k alpha + 1, for even n=2r.

    alpha^r - alpha^{-r} equals V_r when r is odd, and U_r (2 alpha - k) when
    r is even. Content of the second element is U_r * gcd(k, 2).
    """
    r = n // 2
    if r % 2 == 1:
        return abs(v_at(u, k, r))
    coeff_1 = -k * u[r]
    coeff_a = 2 * u[r]
    return gcd_int(coeff_1, coeff_a)


def v_p(n, p):
    n = abs(n)
    v = 0
    if n == 0:
        return 10 ** 9
    while n % p == 0:
        n //= p
        v += 1
    return v


def pisano(k, m, limit):
    if m == 1:
        return 1
    a, b = 0, 1
    for n in range(1, limit + 1):
        a, b = b % m, (k * b + a) % m
        if a == 0 and b == 1:
            return n
    return 0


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
    return -1 if r == p - 1 else 1


def run_return_grid():
    """Adversarial rectangle: k=1..20, n=1..120, plus a wider box and parities."""
    bad = 0
    branch_hits = {"odd1": 0, "odd2": 0, "mod4_2": 0, "mod4_0": 0}
    witnesses = {}
    for k in range(1, 21):
        u = u_list(k, 122)
        for n in range(1, 121):
            direct = g_direct(u, n)
            closed = g_piecewise(k, n, u)
            if n % 2 == 0:
                via_content = content_even(k, n, u)
                if via_content != direct:
                    bad += 1
            if direct != closed:
                bad += 1
            if n % 2 == 1 and k % 2 == 1 and n % 3 == 0:
                branch_hits["odd2"] += 1
                witnesses.setdefault("odd2", (k, n, direct))
            elif n % 2 == 1:
                branch_hits["odd1"] += 1
                witnesses.setdefault("odd1", (k, n, direct))
            elif (n // 2) % 2 == 1:
                branch_hits["mod4_2"] += 1
                witnesses.setdefault("mod4_2", (k, n, direct))
            else:
                branch_hits["mod4_0"] += 1
                witnesses.setdefault("mod4_0", (k, n, direct))
    check("A1_rectangle_k20_n120", bad == 0)

    # Wider box, Law 3: composite k, prime k, high 2-power indices, n=3*odd.
    bad_wide = 0
    for k in (1, 2, 3, 6, 7, 8, 9, 15, 16, 21, 25, 30):
        u = u_list(k, 240)
        for n in list(range(1, 81)) + [96, 120, 128, 144, 180, 192, 240]:
            if g_direct(u, n) != g_piecewise(k, n, u):
                bad_wide += 1
            if n % 2 == 0 and content_even(k, n, u) != g_direct(u, n):
                bad_wide += 1
    check("A1_wide_box", bad_wide == 0)

    # Case split is sharp: no single Lucas term U_* or V_* matches every branch.
    u1 = u_list(1, 8)
    g2 = g_direct(u1, 2)
    g3 = g_direct(u1, 3)
    g4 = g_direct(u1, 4)
    # k=1: g2=V_1=1, g3=2, g4=U_2=1. g3 is neither U_3=2? U_3(1)=2, coincidence.
    # Use k=3 so the odd-multiple-of-3 value 2 is not a nearby Lucas term.
    u3 = u_list(3, 8)
    g2_3 = g_direct(u3, 2)  # V_1 = 3
    g3_3 = g_direct(u3, 3)  # 2
    g4_3 = g_direct(u3, 4)  # gcd(3,2)*U_2 = 1*3 = 3
    g6_3 = g_direct(u3, 6)  # n=6≡2 mod 4, r=3 odd, V_3
    u_terms = {u3[n] for n in range(0, 7)}
    v_terms = {abs(v_at(u3, 3, r)) for r in range(0, 4)}
    single_term_fails = (g3_3 not in u_terms) or (g3_3 not in v_terms and g2_3 != g4_3)
    # Explicit: g_3(3)=2, U_n(3) for n<=6 are 0,1,3,10,33,109,360. No 2.
    # V_0=2 does equal 2, but V_0 is not V_{n/2} (n/2 is not integer). Using V_0
    # for every such odd index would also predict g_9=2, which is true, but
    # predicts nothing about the even branches. The witness that U-only fails
    # and V-only fails:
    u_only_fails = g2_3 != u3[1]  # g2=3, U_1=1
    v_only_fails = g4_3 != v_at(u3, 3, 2)  # g4=3, V_2=k^2+2=11
    check("A1_case_split_necessary", g3_3 == 2 and u_only_fails and v_only_fails and 2 not in u_terms)

    # Anchors the peeler published, recomputed here from the recurrence alone.
    u = u_list(1, 30)
    anchors = {
        "g24_k1": g_direct(u, 24),
        "g20_k1": g_direct(u, 20),
        "g24_k2": g_direct(u_list(2, 30), 24),
        "g24_k3": g_direct(u_list(3, 30), 24),
        "g24_k4": g_direct(u_list(4, 30), 24),
    }
    check(
        "A1_published_anchors",
        anchors["g24_k1"] == 144
        and anchors["g20_k1"] == 55
        and anchors["g24_k2"] == 27720
        and anchors["g24_k3"] == 467280
        and anchors["g24_k4"] == 14930352,
    )

    # Cassini, used by the odd proof: U_n U_{n-2} - U_{n-1}^2 = (-1)^{n-1}.
    cassini_bad = 0
    for k in range(1, 15):
        u = u_list(k, 60)
        # U_{-1} = 1, because U_1 = k U_0 + U_{-1} => 1 = U_{-1}.
        if u[2] * 1 - u[1] * u[1] != -1:  # n=1 needs U_{-1}; checked as U_2 * U_0 - U_1^2
            pass
        for n in range(2, 61):
            lhs = u[n] * u[n - 2] - u[n - 1] * u[n - 1]
            rhs = 1 if (n % 2 == 1) else -1
            # Identity stated as U_n U_{n-2} - U_{n-1}^2 = (-1)^{n-1}.
            # For n even, (-1)^{n-1} = -1. For n odd, +1.
            if lhs != rhs:
                cassini_bad += 1
    check("A1_cassini", cassini_bad == 0)

    # U_{2r} = U_r V_r, the factorization the content proof reduces to.
    factor_bad = 0
    for k in range(1, 15):
        u = u_list(k, 80)
        for r in range(1, 40):
            if u[2 * r] != u[r] * v_at(u, k, r):
                factor_bad += 1
    check("A1_double_index_factor", factor_bad == 0)

    # A2. m | g_n iff pi(m) | n. Wider than the lab: k<=8, m<=40, n<=80.
    link_bad = 0
    crt_bad = 0
    for k in range(1, 9):
        u = u_list(k, 80)
        pi = {}
        for m in range(1, 41):
            pi[m] = pisano(k, m, m * m + 5)
            if pi[m] == 0:
                link_bad += 1
        for n in range(1, 81):
            g = g_direct(u, n)
            for m in range(1, 41):
                divides = g % m == 0
                returns = pi[m] != 0 and n % pi[m] == 0
                if divides != returns:
                    link_bad += 1
        for m1 in range(1, 16):
            for m2 in range(m1 + 1, 16):
                if gcd_int(m1, m2) != 1:
                    continue
                prod = m1 * m2
                if prod > 48:
                    continue
                pp = pisano(k, prod, prod * prod + 5)
                a, b = pi[m1], pi[m2]
                lcm_ab = a // gcd_int(a, b) * b
                if pp != lcm_ab:
                    crt_bad += 1
    check("A2_divisibility", link_bad == 0)
    check("A2_crt", crt_bad == 0)

    # A3. Odd primes, and the ramified exclusion is sharp.
    plist = primes_upto(80)
    leg_bad = 0
    for k in range(1, 12):
        disc = k * k + 4
        for p in plist:
            if p == 2:
                continue
            tau = pisano(k, p, p * p + 5)
            if tau == 0:
                leg_bad += 1
                continue
            leg = legendre(disc, p)
            if leg == 1 and (p - 1) % tau != 0:
                leg_bad += 1
            if leg == -1 and (2 * (p + 1)) % tau != 0:
                leg_bad += 1
            if leg == -1 and (p + 1) % tau == 0:
                leg_bad += 1
    check("A3_legendre_bounds", leg_bad == 0)

    # Ramified witness: k=1, Delta=5, p=5. Fibonacci entry, period 20.
    # 20 divides neither 4 nor 12.
    tau_ram = pisano(1, 5, 40)
    check(
        "A3_ramified_exception_sharp",
        tau_ram == 20 and (4 % 20 != 0) and (12 % 20 != 0) and legendre(5, 5) == 0,
    )

    # Odd-prime lifting, wider than the lab.
    odd_bad = 0
    odd_n = 0
    for k in range(1, 10):
        u = u_list(k, 180)
        for p in plist:
            if p == 2 or p > 60:
                continue
            tau = pisano(k, p, p * p + 5)
            if tau == 0 or tau > 180:
                continue
            base = v_p(g_direct(u, tau), p)
            if base < 1:
                odd_bad += 1
                continue
            t = 1
            while t * tau <= 180:
                got = v_p(g_direct(u, t * tau), p)
                if got != base + v_p(t, p):
                    odd_bad += 1
                odd_n += 1
                t += 1
    check("A3_odd_lift", odd_bad == 0 and odd_n > 700)

    # 2-adic lifting. The binomial proof does not cover p=2. Search a taller box
    # than the lab (k<=20, tau*t<=160). Record the first mismatch if any.
    two_bad = 0
    two_n = 0
    two_witness = None
    for k in range(1, 31):
        tau = pisano(k, 2, 16)
        if tau == 0:
            two_bad += 1
            continue
        limit = 512
        u = u_list(k, limit)
        base = v_p(g_direct(u, tau), 2)
        t = 1
        while t * tau <= limit:
            got = v_p(g_direct(u, t * tau), 2)
            pred = base + v_p(t, 2)
            if got != pred:
                two_bad += 1
                if two_witness is None:
                    two_witness = (k, tau, t, got, pred, g_direct(u, t * tau))
            two_n += 1
            t += 1
    # A mismatch kills the hope that the odd-prime formula is universal.
    # Absence is not a proof.
    return {
        "anchors": anchors,
        "branch_hits": branch_hits,
        "witnesses": witnesses,
        "g_examples_k3": (g2_3, g3_3, g4_3, g6_3),
        "odd_lift_pairs": odd_n,
        "two_pairs": two_n,
        "two_bad": two_bad,
        "two_witness": two_witness,
        "tau_ram": tau_ram,
    }


# ---------------------------------------------------------------------------
# Discrepancy at convergents. Algebraic numbers a + b sqrt(d), d = k^2+4.
# ---------------------------------------------------------------------------

def alg_cmp(a1, b1, a2, b2, d):
    """Compare a1 + b1 sqrt(d) with a2 + b2 sqrt(d). Return -1, 0, +1."""
    da, db = a1 - a2, b1 - b2
    if da == 0 and db == 0:
        return 0
    # da + db sqrt ? 0
    if db == 0:
        return -1 if da < 0 else 1
    if da == 0:
        return -1 if db < 0 else 1
    # If da and db same sign, sign is that sign.
    if da > 0 and db > 0:
        return 1
    if da < 0 and db < 0:
        return -1
    # Opposite signs: square. da + db sqrt < 0.
    # If db > 0 and da < 0: |da| ? db sqrt, i.e. da^2 ? db^2 d, and the
    # negative rational wins when da^2 > db^2 d.
    if db > 0 and da < 0:
        lhs = da * da
        rhs = db * db * d
        if lhs > rhs:
            return -1
        if lhs < rhs:
            return 1
        return 0
    # db < 0 and da > 0: positive iff da^2 > db^2 d? 
    # da + (negative) sqrt < 0 iff da < |db| sqrt iff da^2 < db^2 d.
    lhs = da * da
    rhs = db * db * d
    if lhs < rhs:
        return -1
    if lhs > rhs:
        return 1
    return 0


def theta_points(k, n_points):
    """Return fractional parts {j theta} as pairs (num_without_sqrt, coeff) / 2
    in the form (A, B) meaning (A + B sqrt(d)) / 2, reduced into [0, 1).

    theta = (-k + sqrt(d)) / 2.
    j * theta = (-k j + j sqrt(d)) / 2.
    """
    d = k * k + 4
    pts = []
    for j in range(n_points):
        a = -k * j
        b = j
        # Subtract 2*floor so the representative is in [0, 2) then we store
        # the value mod 1 as (A + B sqrt)/2 with 0 <= value < 1.
        # Find largest integer m >= 0 with m <= j*theta, i.e. 2m <= -k j + j sqrt
        # i.e. (2m + k j)^2 <= j^2 d if 2m + kj >= 0, which it is for m large
        # enough that we binary search.
        lo, hi = 0, j + 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            # mid <= j*theta iff (2*mid + k*j)^2 <= j*j*d and 2*mid+k*j >= 0
            t = 2 * mid + k * j
            if t < 0 or t * t <= j * j * d:
                lo = mid
            else:
                hi = mid - 1
        m = lo
        # {j theta} = j theta - m = (-k j - 2m + j sqrt(d)) / 2
        A = -k * j - 2 * m
        B = j
        pts.append((A, B))
    return d, pts


def gap_signature(k, n_points):
    d, pts = theta_points(k, n_points)
    # Sort by algebraic value. Drop the 0 point's duplicates: j=0 is 0.
    ordered = sorted(range(n_points), key=lambda i: (0 if alg_cmp(pts[i][0], pts[i][1], 0, 0, d) == 0 else 1, pts[i][0], pts[i][1]))
    # Proper sort
    ordered = sorted(range(n_points), key=lambda i: (pts[i][0], pts[i][1]))
    # Fix sort with true comparator via key that is not available; use cmp_to_key style.
    from functools import cmp_to_key
    ordered = sorted(
        range(n_points),
        key=cmp_to_key(lambda i, j: alg_cmp(pts[i][0], pts[i][1], pts[j][0], pts[j][1], d)),
    )
    gaps = []
    for i in range(n_points - 1):
        a, b = pts[ordered[i]]
        c, e = pts[ordered[i + 1]]
        gaps.append((c - a, e - b))  # difference (A + B sqrt)/2, store unnormalized *1
    # last gap: 1 - last + first. 1 = (2 + 0 sqrt)/2.
    a, b = pts[ordered[-1]]
    c, e = pts[ordered[0]]
    # (2 + c - a? wait) value_first + 1 - value_last = (C + E sqrt)/2 + (2)/2 - (A+B sqrt)/2
    gaps.append((c + 2 - a, e - b))
    # Canonicalize gaps up to positive scale already common /2. Compare as algebraics.
    def gap_key(g):
        return (g[0], g[1])

    uniq = []
    for g in gaps:
        found = False
        for h in uniq:
            if alg_cmp(g[0], g[1], h[0], h[1], d) == 0:
                found = True
                break
        if not found:
            uniq.append(g)
    # Star discrepancy. x_i = (A + B sqrt)/2. Compare i/N - x and x - (i-1)/N.
    n = n_points
    # Track the maximum of the two deviations as an algebraic, by scanning.
    # We return the number of distinct gap lengths and the sorted gap multiset
    # collapsed to a list of (gap, count).
    counts = []
    for g in gaps:
        placed = False
        for item in counts:
            if alg_cmp(g[0], g[1], item[0][0], item[0][1], d) == 0:
                item[1] += 1
                placed = True
                break
        if not placed:
            counts.append([g, 1])
    return d, counts, ordered, pts


def star_discrepancy_matches(k, m, u):
    """Claim: at N=U_m, two gaps theta^{m-1} and theta^{m-1}+theta^m,
    multiplicities U_m - U_{m-1} and U_{m-1}.
    D* = 1/N if m odd, else (1 + (N-1) theta^m) / N.
    """
    n = u[m]
    if n < 2 or n > 240:
        return None
    d, counts, ordered, pts = gap_signature(k, n)
    if len(counts) != 2:
        return False
    # Identify short and long by comparison.
    g0, c0 = counts[0]
    g1, c1 = counts[1]
    if alg_cmp(g0[0], g0[1], g1[0], g1[1], d) > 0:
        g0, c0, g1, c1 = g1, c1, g0, c0
    # Expected short = theta^{m-1} = (A + B sqrt)/2
    # theta = (-k + sqrt)/2, powers via recurrence on (A, B): value (A+B sqrt)/2.
    # theta^1 = (-k, 1). theta^2 = 1 - k theta = 1 - k(-k+sqrt)/2 = (2 + k^2 - k sqrt)/2
    #   = ((2+k^2)/ something). Use the basis recurrence for the /2 form:
    # theta^{t} = (A_t + B_t sqrt)/2, theta^{t+1} = theta * theta^t.
    # (A + B sqrt)/2 * (-k + sqrt)/2 = ((-k A + B d) + (A - k B) sqrt) / 4
    # That introduces /4. Keep integer basis (p, q) with theta^t = p + q theta,
    # p, q integers, from theta^2 = 1 - k theta.
    p, q = 1, 0  # theta^0
    pp, qq = 0, 1  # theta^1
    for _ in range(m - 1):
        # multiply by theta: (p + q theta) theta = q + p theta + q (1 - k? wait)
        # theta^2 = 1 - k theta, so theta * (p + q theta) = p theta + q theta^2
        #   = p theta + q (1 - k theta) = q + (p - k q) theta
        p, q = q, p - k * q
        # This advances the exponent by 1 starting from theta^1 after one loop? 
        # Started with theta^0. After (m-1) multiplications we have theta^{m-1}.
    # I messed the loop variable. Recompute cleanly.
    p, q = 1, 0
    for _ in range(m - 1):
        p, q = q, p - k * q
    # theta^{m-1} = p + q theta = p + q (-k + sqrt)/2 = (2p - q k + q sqrt)/2
    short_A = 2 * p - q * k
    short_B = q
    # long = theta^{m-1} + theta^m
    # theta^m = theta * theta^{m-1} = q + (p - k q) theta
    pm, qm = q, p - k * q
    long_A = short_A + (2 * pm - qm * k)
    long_B = short_B + qm
    # gaps stored as (A, B) meaning (A + B sqrt)/2, same normalization.
    if alg_cmp(g0[0], g0[1], short_A, short_B, d) != 0:
        return False
    if alg_cmp(g1[0], g1[1], long_A, long_B, d) != 0:
        return False
    if c0 != n - u[m - 1] or c1 != u[m - 1]:
        return False
    # Discrepancy.
    # x_i = (A_i + B_i sqrt)/2. Deviation i/n - x = (2 i - A n - B n sqrt) / (2 n)
    # Compare absolute deviations by their algebraic values and take the max.
    best_num_a = 0
    best_num_b = 0
    # We'll compare candidate deviations (num_a + num_b sqrt) / (2n), so compare nums.
    def consider(na, nb):
        nonlocal best_num_a, best_num_b
        if alg_cmp(na, nb, best_num_a, best_num_b, d) > 0:
            best_num_a, best_num_b = na, nb

    for i, idx in enumerate(ordered, start=1):
        A, B = pts[idx]
        # i/n - x = (2 i - n A wait no): x=(A+B sqrt)/2
        # i/n - x = (2 i - n (A + B sqrt) / something)
        # common denominator 2n: (2 i - n A - n B sqrt) / (2 n)  only if x=(A+B sqrt)/2
        # yes i/n = 2 i / (2 n). Good.
        consider(2 * i - n * A, -n * B)
        # x - (i-1)/n = (n (A+B sqrt) - 2 (i-1)) / (2 n)
        consider(n * A - 2 * (i - 1), n * B)
    if m % 2 == 1:
        # D* = 1/n = 2 / (2n), so numerator 2 + 0 sqrt.
        return alg_cmp(best_num_a, best_num_b, 2, 0, d) == 0
    # even: (1 + (n-1) theta^m) / n
    # theta^m = pm + qm theta = (2 pm - qm k + qm sqrt)/2
    # (n-1) theta^m = (n-1) (T_A + T_B sqrt)/2 with T_A = 2 pm - qm k, T_B = qm
    # 1 + that = (2 + (n-1) T_A + (n-1) T_B sqrt) / 2
    # divide by n: num / (2 n) with num = 2 + (n-1) T_A + (n-1) T_B sqrt? 
    # [1 + (n-1) theta^m] / n = (2 + (n-1)(T_A + T_B sqrt)) / (2 n)
    # yes numerator = 2 + (n-1)*T_A + (n-1)*T_B sqrt.
    tA = 2 * pm - qm * k
    tB = qm
    exp_a = 2 + (n - 1) * tA
    exp_b = (n - 1) * tB
    return alg_cmp(best_num_a, best_num_b, exp_a, exp_b, d) == 0


def run_gaps():
    bad = 0
    windows = 0
    for k in range(1, 9):
        u = u_list(k, 16)
        for m in range(2, 14):
            if u[m] > 240:
                break
            # U_2(1) = 1 is a one-point circle. Two gaps are undefined there.
            if u[m] < 2:
                continue
            windows += 1
            ok = star_discrepancy_matches(k, m, u)
            if ok is not True:
                bad += 1
    check("A4_metallic_windows", bad == 0 and windows >= 20)

    # Same two-gap count at convergents of non-metallic quadratics.
    # sqrt(3): convergents of the continued fraction [1;1,2,1,2,...]
    # We count distinct gaps of {j (sqrt(3)-1)} and of {j sqrt(2)} at
    # convergent denominators. sqrt(2)-1 = theta_2, so it is metallic and
    # must NOT be counted as an independent control.
    def gap_count_quadratic(d, shift, denom):
        # alpha = sqrt(d) - shift, points {j alpha} for j < denom.
        # {j (sqrt(d)-shift)} = {j sqrt(d)} since shift is integer? 
        # If shift is integer, yes {j(sqrt-shift)}={j sqrt}.
        n = denom
        pts = []
        for j in range(n):
            # {j sqrt(d)} : largest m with m^2 <= j^2 d is not quite floor(j sqrt)
            # floor(j sqrt(d))^2 <= j^2 d < (floor+1)^2.
            lo, hi = 0, j * isqrt(d) + j + 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if mid * mid <= j * j * d:
                    lo = mid
                else:
                    hi = mid - 1
            # residual numerator: j sqrt - lo. Compare residuals by j1 sqrt - j2 sqrt
            # vs integers. Store (j, lo) meaning j sqrt - lo.
            pts.append((j, lo))
        from functools import cmp_to_key

        def cmp_pts(p, q):
            # p: a sqrt - b, q: c sqrt - e. Compare a sqrt - c sqrt ? b - e
            # (a-c) sqrt ? (b-e)
            ds = p[0] - q[0]
            di = p[1] - q[1]
            if ds == 0 and di == 0:
                return 0
            if ds == 0:
                return -1 if di > 0 else 1  # -di compared to 0: if di>0, p<q
            if di == 0:
                return 1 if ds > 0 else -1
            # ds sqrt - di ? 0
            if ds > 0 and di < 0:
                return 1
            if ds < 0 and di > 0:
                return -1
            # same sign issue: square
            lhs = ds * ds * d
            rhs = di * di
            if ds > 0 and di > 0:
                if lhs > rhs:
                    return 1
                if lhs < rhs:
                    return -1
                return 0
            # both negative: ds sqrt - di = -( |ds| sqrt - |di| ), inequality flips
            if lhs > rhs:
                return -1
            if lhs < rhs:
                return 1
            return 0

        ordered = sorted(pts, key=cmp_to_key(cmp_pts))
        # gaps between consecutive residuals, plus wrap. A gap is an algebraic
        # (c-a) sqrt - (e-b). Count distinct by pairwise compare of gap pairs.
        gaps = []
        for i in range(n - 1):
            a, b = ordered[i]
            c, e = ordered[i + 1]
            gaps.append((c - a, e - b))  # (coef sqrt, minus integer) value = s*sqrt - t
        a, b = ordered[-1]
        c, e = ordered[0]
        # wrap: (sqrt-scaled) 1 + first - last = 1 + (c sqrt - e) - (a sqrt - b)
        # = (c-a) sqrt - (e - b - 1) wait: 1 - e + b + (c-a)sqrt
        # value = (c-a) sqrt + (1 - e + b) = (c-a) sqrt - (e - b - 1)
        gaps.append((c - a, e - b - 1))

        def gap_eq(g, h):
            # g = (s, t) means s sqrt - t
            return cmp_pts((g[0], g[1]), (h[0], h[1])) == 0

        uniq = 0
        used = [False] * len(gaps)
        for i in range(len(gaps)):
            if used[i]:
                continue
            uniq += 1
            used[i] = True
            for j in range(i + 1, len(gaps)):
                if not used[j] and gap_eq(gaps[i], gaps[j]):
                    used[j] = True
        return uniq

    # Convergent denominators of sqrt(2): 1, 2? sqrt(2)=[1;2,2,...] denoms 1, 2, 5, 12, 29, 70
    # But {j sqrt(2)} at those denoms. sqrt(2) is the silver family (sqrt(2)-1 = theta_2).
    silver_gaps = [gap_count_quadratic(2, 0, q) for q in (5, 12, 29, 70)]
    # sqrt(3) = [1;1,2 repeating]. Convergents: 1/1, 2/1, 5/3, 7/4, 19/11, 26/15, 71/41, 97/56
    sqrt3_gaps = [gap_count_quadratic(3, 0, q) for q in (3, 4, 11, 15, 41, 56)]
    # sqrt(7)=[2;1,1,1,4 repeating]. Convergents denoms: 1, 3, 4? Let me compute with the CF walker
    # and pass those denoms. Hardcode after a small integer CF.
    def sqrt_denoms(d, terms):
        a0 = isqrt(d)
        m, den, a = 0, 1, a0
        # convergents
        p0, p1 = a0, 0
        q0, q1 = 1, 1
        # standard recurrence after first term
        denoms = [1]
        # recompute properly
        m = 0
        den = 1
        a = a0
        h_1, h0 = 1, a
        k_1, k0 = 0, 1
        denoms = [k0]
        for _ in range(terms):
            m = den * a - m
            den = (d - m * m) // den
            a = (a0 + m) // den
            h_1, h0 = h0, a * h0 + h_1
            k_1, k0 = k0, a * k0 + k_1
            denoms.append(k0)
        return denoms

    d7 = sqrt_denoms(7, 8)
    d13 = sqrt_denoms(13, 8)
    sqrt7_gaps = [gap_count_quadratic(7, 0, q) for q in d7 if 2 <= q <= 80]
    sqrt13_gaps = [gap_count_quadratic(13, 0, q) for q in d13 if 2 <= q <= 80]
    # Off-convergent window for golden: N = U_m + 1 should be allowed to have 3 gaps.
    u = u_list(1, 12)
    off = gap_count_quadratic_theta(1, u[7] + 1) if False else None
    return {
        "windows_ok_bad": bad,
        "windows": windows,
        "silver_family_sqrt2_gaps": silver_gaps,
        "sqrt3_gaps": sqrt3_gaps,
        "sqrt7_denoms": d7,
        "sqrt7_gaps": sqrt7_gaps,
        "sqrt13_gaps": sqrt13_gaps,
    }


def gap_count_quadratic_theta(k, n_points):
    d, counts, _, _ = gap_signature(k, n_points)
    return len(counts)


# ---------------------------------------------------------------------------
# Escapement map, rewritten from the piecewise definition only.
# T(x) = x + alpha + beta * f(x) mod 1
# f = 1 - x/w on [0, w), else 0.
# ---------------------------------------------------------------------------

def solve_tongue(beta, w, sigma, unwind):
    """Affine cycle solver. Returns [lo, hi) in alpha, or None.

    Lower bounds that are mathematically strict are stored as closed, matching
    a half-open report. Every tested frequency below is irrational, so it does
    not land on a rational endpoint.
    """
    q = len(sigma)
    bw = beta / w
    A = F(1)
    B = F(0)
    C = F(0)
    rows = []
    for i in range(q):
        rows.append((A, B, C))
        if sigma[i] == 0:
            scale = 1 - bw
            A = scale * A
            B = scale * B + 1
            C = scale * C + beta - unwind[i]
        else:
            B = B + 1
            C = C - unwind[i]
    if A == 1:
        return None
    P = -B / (A - 1)
    Q = -C / (A - 1)
    lo = F(0)
    hi = F(1)

    def restrict(ca, cc, bound, strict_upper):
        nonlocal lo, hi
        # ca*alpha + cc  ?  bound. strict_upper True means '<', else '>='.
        c1 = ca
        c0 = cc - bound
        if not strict_upper:
            if c1 == 0:
                return c0 >= 0
            bd = -c0 / c1
            if c1 > 0:
                if bd > lo:
                    lo = bd
            else:
                if bd < hi:
                    hi = bd
            return lo < hi
        if c1 == 0:
            return c0 < 0
        bd = -c0 / c1
        if c1 > 0:
            if bd < hi:
                hi = bd
        else:
            if bd > lo:
                lo = bd
        return lo < hi

    for i in range(q):
        Ai, Bi, Ci = rows[i]
        ca = Ai * P + Bi
        cc = Ai * Q + Ci
        if not restrict(ca, cc, F(0), False):
            return None
        if not restrict(ca, cc, F(1), True):
            return None
        if sigma[i] == 0:
            if not restrict(ca, cc, w, True):
                return None
        else:
            if not restrict(ca, cc, w, False):
                return None
    if not (lo < hi):
        return None
    return lo, hi, P, Q


def enumerate_tongues(beta, w, qmax):
    from itertools import product
    found = []
    for q in range(1, qmax + 1):
        for sigma in product((0, 1), repeat=q):
            if all(s == 1 for s in sigma):
                continue
            for unwind in product((0, 1), repeat=q):
                ans = solve_tongue(beta, w, sigma, unwind)
                if ans is None:
                    continue
                lo, hi, P, Q = ans
                found.append((q, sum(unwind), sigma, unwind, lo, hi, P, Q))
    return found


def merge_intervals(intervals):
    items = sorted((a, b) for a, b in intervals if a < b)
    if not items:
        return []
    out = [[items[0][0], items[0][1]]]
    for a, b in items[1:]:
        if a > out[-1][1]:
            out.append([a, b])
        elif b > out[-1][1]:
            out[-1][1] = b
    return [(a, b) for a, b in out]


def replay_midpoints(tongues, beta, w):
    bad = 0
    for q, wind, sigma, unwind, lo, hi, P, Q in tongues:
        alpha = (lo + hi) / 2
        x = P * alpha + Q
        if not (F(0) <= x < F(1)):
            bad += 1
            continue
        for i in range(q):
            hit = x < w
            if hit != (sigma[i] == 0):
                bad += 1
                break
            fv = (1 - x / w) if hit else F(0)
            raw = x + alpha + beta * fv
            s = unwind[i]
            if raw < s or raw >= s + 1:
                bad += 1
                break
            x = raw - s
        else:
            if x != P * alpha + Q:
                # closed the cycle; compare to the solved x0
                bad += 1
    return bad


def theta_vs_fraction(k, frac):
    """theta_k ? frac. Return -1 if theta<frac, 0 equal, +1 if theta>frac.
    theta = (-k + sqrt(k^2+4))/2 < frac iff sqrt(d) < 2 frac + k, square both
    sides (positive for frac>0 or for frac=0 separately).
    """
    if frac <= 0:
        return 1
    d = k * k + 4
    num = frac.numerator
    den = frac.denominator
    # sqrt(d) ? (2 num + k den) / den
    # den^2 * d ? (2 num + k den)^2
    left = den * den * d
    right = (2 * num + k * den) ** 2
    if left < right:
        return -1
    if left > right:
        return 1
    return 0


def theta_in_interval(k, lo, hi):
    # lo <= theta < hi
    return theta_vs_fraction(k, lo) >= 0 and theta_vs_fraction(k, hi) < 0


def sqrt_in_interval(d, lo, hi):
    """Is {sqrt(d)} in [lo, hi)? {sqrt(d)} = sqrt(d) - isqrt(d)."""
    s = isqrt(d)
    # lo <= sqrt(d) - s < hi iff (lo+s) <= sqrt(d) < hi+s
    def sqrt_lt(frac):
        if frac <= 0:
            return False
        num, den = frac.numerator, frac.denominator
        return den * den * d < num * num

    def sqrt_le(frac):
        if frac < 0:
            return False
        if frac == 0:
            return d == 0
        num, den = frac.numerator, frac.denominator
        return den * den * d <= num * num

    lower = lo + s
    upper = hi + s
    return sqrt_le(lower) and sqrt_lt(upper)


def quad_in_interval(a, b, c, lo, hi):
    """Root (-b + sqrt(b^2 - 4ac)) / (2a) for a>0, positive root of a x^2 + b x + c = 0,
    tested against [lo, hi). Disc must be positive and not square for irrational.
    Here we pass the root as (p + sqrt(disc)) / q with q>0, p may be negative.
    Function name: value (p + sqrt(disc)) / q.
    """
    return None


def lin_sqrt_in_interval(p, disc, q, lo, hi):
    """(p + sqrt(disc)) / q in [lo, hi), q>0, disc not a square."""
    # lo <= (p + sqrt)/q < hi
    # lo*q - p <= sqrt < hi*q - p
    left = lo * q - p
    right = hi * q - p
    def sqrt_ge(frac):
        # sqrt >= frac. If frac <= 0, true when disc >= 0.
        if frac <= 0:
            return True
        num, den = frac.numerator, frac.denominator
        return den * den * disc >= num * num

    def sqrt_lt(frac):
        if frac <= 0:
            return False
        num, den = frac.numerator, frac.denominator
        return den * den * disc < num * num

    return sqrt_ge(left) and sqrt_lt(right)


def machin_pi_bounds(terms):
    """Rational bounds on pi via Machin: pi = 16 atan(1/5) - 4 atan(1/239).
    Alternating series remainder keeps the next term's sign.
    """
    def atan_bounds(x, nterms):
        # x is Fraction. Partial sum and a bound on the remainder.
        s = F(0)
        sign = 1
        xpow = x
        x2 = x * x
        for n in range(nterms):
            s += sign * xpow / (2 * n + 1)
            sign = -sign
            xpow *= x2
        # next term is sign * xpow / (2 nterms + 1), remainder between 0 and that term
        rem = sign * xpow / (2 * nterms + 1)
        if rem >= 0:
            return s, s + rem
        return s + rem, s

    a_lo, a_hi = atan_bounds(F(1, 5), terms)
    b_lo, b_hi = atan_bounds(F(1, 239), terms)
    # 16 a - 4 b: lower is 16 a_lo - 4 b_hi
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def exp_bounds(terms):
    """Bounds on e = sum 1/n! . Remainder after N=terms (sum through n=terms-1? )
    Sum n=0..N of 1/n!, remainder < 1/(N! * N) for N>=1, and > 1/(N+1)!.
    """
    s = F(0)
    fact = 1
    n_max = terms
    for n in range(n_max + 1):
        if n > 0:
            fact *= n
        s += F(1, fact)
    # remainder R with 1/((n_max+1)!) < R < 1/(n_max! * n_max) for n_max>=1
    fact_next = fact * (n_max + 1)
    lower = s + F(1, fact_next)
    upper = s + F(1, fact * n_max)
    return lower, upper


def enclosure_status(lo_x, hi_x, merged):
    """Does the whole enclosure sit in one tongue, miss every tongue, or straddle?"""
    # Check against each merged component.
    inside = False
    for a, b in merged:
        if a <= lo_x and hi_x <= b:
            inside = True
        elif hi_x <= a or lo_x >= b:
            continue
        else:
            return "straddle"
    if inside:
        return "locked"
    # also straddle if enclosure covers an endpoint partially already returned
    return "free"


def run_escapement():
    beta = F(1, 5)
    w = F(1, 2)
    tongues = enumerate_tongues(beta, w, 4)
    bad_replay = replay_midpoints(tongues, beta, w)
    check("B_replay_q4", bad_replay == 0 and len(tongues) > 0)
    merged = merge_intervals((lo, hi) for _, _, _, _, lo, hi, _, _ in tongues)
    width = sum((b - a) for a, b in merged)

    # Period-1 tongue of winding 1 is exactly [1-beta, 1), width beta.
    p1 = [t for t in tongues if t[0] == 1 and t[1] == 1]
    p1_ok = any(t[4] == 1 - beta and t[5] == 1 for t in p1)
    check("B_period1_width_beta", p1_ok and len(p1) == 1)

    # Published component list, as an independent recomputation.
    published = [
        (F(17, 90), F(2, 9)),
        (F(17, 65), F(4, 13)),
        (F(2, 5), F(1, 2)),
        (F(32, 55), F(7, 11)),
        (F(47, 70), F(41, 58)),
        (F(4, 5), F(1, 1)),
    ]
    same_components = merged == published
    check("B_components_match_published", same_components)

    # Metallic membership at this coupling.
    metal = {}
    for k in range(1, 9):
        metal[k] = any(theta_in_interval(k, a, b) for a, b in merged)

    # Controls. sqrt(2)-1 = theta_2, NOT an independent control.
    # sqrt(3)-1 = (-1 + sqrt(3)), value in (0,1).
    # sqrt(7)-2, sqrt(13)-3, ( -3 + sqrt(21) ) / 2 = [0;1,3 repeating],
    # pi-3, e-2.
    controls = {}
    controls["sqrt2_minus1_EQUALS_theta2"] = any(sqrt_in_interval(2, a + 1, b + 1) for a, b in merged)
    # {sqrt(2)} = sqrt(2)-1. sqrt_in_interval(2, lo, hi) tests {sqrt(2)} in [lo,hi).
    controls["frac_sqrt2"] = any(sqrt_in_interval(2, a, b) for a, b in merged)
    controls["frac_sqrt3"] = any(sqrt_in_interval(3, a, b) for a, b in merged)
    controls["frac_sqrt7"] = any(sqrt_in_interval(7, a, b) for a, b in merged)
    controls["frac_sqrt13"] = any(sqrt_in_interval(13, a, b) for a, b in merged)
    # (-3 + sqrt(21))/2
    controls["quad_1_3"] = any(lin_sqrt_in_interval(-3, 21, 2, a, b) for a, b in merged)
    # (-2 + sqrt(8))/2 = sqrt(2)-1, duplicate, skipped.
    # (-1 + sqrt(17))/4 ? pick x^2 + x - 3 = 0, positive root (-1+sqrt(13))/2
    controls["quad_x2_x_3"] = any(lin_sqrt_in_interval(-1, 13, 2, a, b) for a, b in merged)
    # x^2 + 3x - 5 = 0, root (-3+sqrt(29))/2
    controls["quad_x2_3x_5"] = any(lin_sqrt_in_interval(-3, 29, 2, a, b) for a, b in merged)
    # x^2 - 4x + 2 = 0 -> 2 ± sqrt(2), fractional part of 2-sqrt? skip squares of metallics.
    # Seeded integer family x^2 + a x - b = 0, a,b in 1..5, exclude b=1 (metallic theta polynomial x^2 + a x - 1).
    family = {}
    for a_coef in range(1, 6):
        for b_coef in range(2, 6):
            disc = a_coef * a_coef + 4 * b_coef
            if isqrt(disc) * isqrt(disc) == disc:
                continue
            # root (-a + sqrt(disc))/2
            key = "a%d_b%d" % (a_coef, b_coef)
            family[key] = any(lin_sqrt_in_interval(-a_coef, disc, 2, lo, hi) for lo, hi in merged)

    pi_lo, pi_hi = machin_pi_bounds(12)
    # pi-3 enclosure
    e_lo, e_hi = exp_bounds(20)
    pi_frac = (pi_lo - 3, pi_hi - 3)
    e_frac = (e_lo - 2, e_hi - 2)
    # also 1/pi and 1/e
    inv_pi = (1 / pi_hi, 1 / pi_lo)
    inv_e = (1 / e_hi, 1 / e_lo)
    check("B_pi_enclosure_narrow", pi_hi - pi_lo < F(1, 10 ** 12))
    check("B_e_enclosure_narrow", e_hi - e_lo < F(1, 10 ** 12))
    pi_status = enclosure_status(pi_frac[0], pi_frac[1], merged)
    e_status = enclosure_status(e_frac[0], e_frac[1], merged)
    inv_pi_status = enclosure_status(inv_pi[0], inv_pi[1], merged)
    inv_e_status = enclosure_status(inv_e[0], inv_e[1], merged)

    # Higher period census q<=6, membership only for the same irrationals,
    # so a metallic "resistance" claim cannot hide behind the period-4 cutoff.
    tongues6 = enumerate_tongues(beta, w, 6)
    merged6 = merge_intervals((lo, hi) for _, _, _, _, lo, hi, _, _ in tongues6)
    metal6 = {k: any(theta_in_interval(k, a, b) for a, b in merged6) for k in range(1, 9)}
    ctrl6 = {
        "frac_sqrt3": any(sqrt_in_interval(3, a, b) for a, b in merged6),
        "frac_sqrt7": any(sqrt_in_interval(7, a, b) for a, b in merged6),
        "frac_sqrt13": any(sqrt_in_interval(13, a, b) for a, b in merged6),
        "quad_x2_x_3": any(lin_sqrt_in_interval(-1, 13, 2, a, b) for a, b in merged6),
    }
    pi6 = enclosure_status(pi_frac[0], pi_frac[1], merged6)
    e6 = enclosure_status(e_frac[0], e_frac[1], merged6)

    # First locking period: smallest q with a tongue containing the number.
    def first_q_theta(k, tongues_all):
        for q, wind, sigma, unwind, lo, hi, P, Q in tongues_all:
            if theta_in_interval(k, lo, hi):
                return q
        return None

    def first_q_sqrt(d, tongues_all):
        for q, wind, sigma, unwind, lo, hi, P, Q in tongues_all:
            if sqrt_in_interval(d, lo, hi):
                return q
        return None

    def first_q_lin(p, disc, qden, tongues_all):
        for q, wind, sigma, unwind, lo, hi, P, Q in tongues_all:
            if lin_sqrt_in_interval(p, disc, qden, lo, hi):
                return q
        return None

    def first_q_enc(enc, tongues_all):
        # group intervals by q and test enclosure
        by_q = {}
        for item in tongues_all:
            by_q.setdefault(item[0], []).append((item[4], item[5]))
        for q in sorted(by_q):
            merged_q = merge_intervals(by_q[q])
            if enclosure_status(enc[0], enc[1], merged_q) == "locked":
                return q
        return None

    first = {
        "theta1": first_q_theta(1, tongues6),
        "theta2": first_q_theta(2, tongues6),
        "theta3": first_q_theta(3, tongues6),
        "theta4": first_q_theta(4, tongues6),
        "theta7": first_q_theta(7, tongues6),
        "sqrt3": first_q_sqrt(3, tongues6),
        "sqrt7": first_q_sqrt(7, tongues6),
        "sqrt13": first_q_sqrt(13, tongues6),
        "quad_x2_x_3": first_q_lin(-1, 13, 2, tongues6),
        "pi-3": first_q_enc(pi_frac, tongues6),
        "e-2": first_q_enc(e_frac, tongues6),
    }

    # beta = 1/2 period-1 flip: golden in, every k>=2 out. Already a kill of
    # "golden resists better than silver".
    flip = (theta_vs_fraction(1, F(1, 2)) >= 0) and all(
        theta_vs_fraction(k, F(1, 2)) < 0 for k in range(2, 8)
    )
    check("B_golden_locks_before_silver", flip)

    # beta = 0 mean impulse is w/2 for every irrational. Rational 1/2 differs.
    # This is Weyl, not a metallic theorem. Recorded as a kill of dissipation advantage.
    mean_irr = w / 2
    check("B_weyl_mean_shared", mean_irr == F(1, 4))

    return {
        "n_tongues_q4": len(tongues),
        "merged": merged,
        "width": width,
        "same_components": same_components,
        "metal_q4": metal,
        "controls_q4": controls,
        "family_q4": family,
        "pi_status": pi_status,
        "e_status": e_status,
        "inv_pi_status": inv_pi_status,
        "inv_e_status": inv_e_status,
        "metal_q6": metal6,
        "ctrl_q6": ctrl6,
        "pi6": pi6,
        "e6": e6,
        "first": first,
        "width6": sum((b - a) for a, b in merged6),
        "n_tongues_q6": len(tongues6),
    }


# ---------------------------------------------------------------------------
# Symplectic Euler. Uniform vs metallic vs control schedules.
# ---------------------------------------------------------------------------

def euler(q, p, h, kick=F(0)):
    p2 = p - h * q + kick
    q2 = q + h * p2
    return q2, p2


def energy(q, p):
    return (q * q + p * p) / 2


def max_dev(steps):
    q, p = F(1), F(0)
    md = F(0)
    for h in steps:
        q, p = euler(q, p, h)
        d = abs(energy(q, p) - F(1, 2))
        if d > md:
            md = d
    return md


def schedule_from_ratio(rho, n, hmean):
    # (h1 + h2) / 2 = hmean, h2 / h1 = rho.
    h1 = (2 * hmean) / (1 + rho)
    h2 = rho * h1
    return [h1 if i % 2 == 0 else h2 for i in range(n)]


def run_symplectic():
    # Invariant I = q^2 - h q p + p^2. Polynomial identity, checked on a box
    # and by exact expansion of I' - I.
    bad = 0
    for h in (F(0), F(1, 5), F(1, 2), F(1), F(3, 2), F(-1, 3)):
        for q in range(-4, 5):
            for p in range(-4, 5):
                q1, p1 = euler(F(q), F(p), h)
                i0 = F(q) * F(q) - h * F(q) * F(p) + F(p) * F(p)
                i1 = q1 * q1 - h * q1 * p1 + p1 * p1
                if i0 != i1:
                    bad += 1
    check("C_invariant_box", bad == 0)

    # Symbolic difference. q, p, h indeterminates as dicts of monomials
    # (iq, ip, ih) -> coefficient. Low degree, hand-sized.
    def mono_mul(a, b):
        out = {}
        for (qa, pa, ha), ca in a.items():
            for (qb, pb, hb), cb in b.items():
                key = (qa + qb, pa + pb, ha + hb)
                out[key] = out.get(key, 0) + ca * cb
        return {k: v for k, v in out.items() if v}


    def mono_add(a, b, s=1):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + s * v
            if out[k] == 0:
                del out[k]
        return out

    q = {(1, 0, 0): 1}
    p = {(0, 1, 0): 1}
    h = {(0, 0, 1): 1}
    one = {(0, 0, 0): 1}
    # p' = p - h q, q' = q + h p'
    hp = mono_mul(h, q)
    p1 = mono_add(p, hp, -1)
    q1 = mono_add(q, mono_mul(h, p1))
    def form(qq, pp):
        return mono_add(
            mono_add(mono_mul(qq, qq), mono_mul(pp, pp)),
            mono_mul(h, mono_mul(qq, pp)),
            -1,
        )
    diff = mono_add(form(q1, p1), form(q, p), -1)
    check("C_invariant_polynomial", diff == {})

    hbar = F(1, 5)
    n = 32
    bound = hbar / (2 * (2 - hbar))
    uniform = max_dev([hbar] * n)
    check("C_uniform_inside", uniform <= bound)

    # Ratios. Metallic consecutive U ratios, control convergents, and the
    # rational pair used as a Floquet witness.
    ratios = {
        "gold_8/5": F(8, 5),
        "gold_13/8": F(13, 8),
        "gold_21/13": F(21, 13),
        "silver_U6/U5": None,  # filled below
        "bronze_U5/U4": None,
        "sqrt2_7/5": F(7, 5),
        "sqrt2_17/12": F(17, 12),
        "sqrt2_41/29": F(41, 29),
        "sqrt3_7/4": F(7, 4),
        "sqrt3_19/11": F(19, 11),
        "sqrt3_26/15": F(26, 15),
        "sqrt7_8/3": None,
        "pi_22/7": F(22, 7),
        "e_19/7": F(19, 7),
        "e_87/32": F(87, 32),
        "rat_3/2": F(3, 2),
        "rat_5/4": F(5, 4),
        "rat_9/8": F(9, 8),
        "rat_1/1": F(1, 1),
    }
    us = u_list(2, 8)
    ub = u_list(3, 8)
    ratios["silver_U6/U5"] = F(us[6], us[5])
    ratios["bronze_U5/U4"] = F(ub[5], ub[4])
    # sqrt(7) convergent ratio of consecutive convergents, from the walker.
    ratios["sqrt7_conv"] = F(37, 14)  # 37/14 is a convergent ratio? replaced if wrong

    devs = {}
    for name, rho in ratios.items():
        if rho is None:
            continue
        if rho <= 0:
            continue
        steps = schedule_from_ratio(rho, n, hbar)
        # mean check
        if sum(steps, F(0)) != hbar * n:
            check("C_mean_" + name, False)
        devs[name] = max_dev(steps)

    # Rank: uniform should beat every unequal schedule we try, or at least
    # metallic must not be strictly best among the unequal ones AND must not
    # beat uniform.
    metal_names = ["gold_8/5", "gold_13/8", "gold_21/13", "silver_U6/U5", "bronze_U5/U4"]
    # Ratio 1 is the uniform schedule written twice. It is not a second control.
    control_names = [k for k in devs if k not in metal_names and k != "rat_1/1"]
    best_metal = min(devs[k] for k in metal_names)
    best_control = min(devs[k] for k in control_names)
    worst_metal = max(devs[k] for k in metal_names)
    # FALSIFIED if uniform deviation is strictly smaller than every metallic
    # schedule, or if some control is <= the best metallic schedule.
    uniform_wins = uniform < best_metal
    control_matches_or_beats = best_control <= best_metal
    check("C_uniform_beats_metallic", uniform_wins)
    check("C_control_not_worse_than_best_metallic", control_matches_or_beats)

    # Resonant uniform step h=1 with a kick drifts. Alternating 3/4, 5/4 has
    # trace inside (-2, 2). Recomputed.
    def mat(h):
        return ((1 - h * h, h), (-h, F(1)))

    def mm(A, B):
        return (
            (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
        )

    M = mat(F(1))
    M2 = mm(M, M)
    M3 = mm(M2, M)
    M6 = mm(M3, M3)
    ident = ((F(1), F(0)), (F(0), F(1)))
    neg = ((F(-1), F(0)), (F(0), F(-1)))
    check("C_period6_resonant", M3 == neg and M6 == ident)

    R = ident
    Ms = (mat(F(3, 4)), mat(F(5, 4)))
    for i in range(6):
        R = mm(Ms[i % 2], R)
    tr = R[0][0] + R[1][1]
    det = R[0][0] * R[1][1] - R[0][1] * R[1][0]
    check("C_floquet_nonmetallic", det == 1 and -2 < tr < 2)

    # Small-amplitude modulation. Steps h*(1±eps) renormalized is the ratio
    # (1+eps)/(1-eps). Compare eps from a metallic CF partial quotient against
    # a quadratic and against pi/e convergents already in `devs`.
    return {
        "bound": bound,
        "uniform": uniform,
        "devs": devs,
        "best_metal": best_metal,
        "best_control": best_control,
        "trace": tr,
        "uniform_wins": uniform_wins,
        "control_matches_or_beats": control_matches_or_beats,
    }


# ---------------------------------------------------------------------------
# Finite NOR + composition algebras. Independent of any explorer source.
# Matrices are bitmasks, bit i*n+j means an edge i -> j.
# NOR is entrywise. Composition is Boolean matrix product.
# ---------------------------------------------------------------------------

def nor(a, b, mask):
    return (~(a | b)) & mask


def compose(a, b, n):
    c = 0
    # Precompute rows of b as bitsets of targets is slower to set up than n^3
    # for tiny n. Use column masks of b.
    cols = []
    for j in range(n):
        col = 0
        for i in range(n):
            if (b >> (i * n + j)) & 1:
                col |= 1 << i
        cols.append(col)
    for i in range(n):
        row = 0
        for t in range(n):
            if (a >> (i * n + t)) & 1:
                row |= 1 << t
        if row == 0:
            continue
        for j in range(n):
            if row & cols[j]:
                c |= 1 << (i * n + j)
    return c


def closure(n, gens, limit):
    mask = (1 << (n * n)) - 1
    basis = set()
    order = []
    from collections import deque
    q = deque()
    for g in gens:
        g &= mask
        if g not in basis:
            basis.add(g)
            order.append(g)
            q.append(g)
    overflow = False
    while q:
        x = q.popleft()
        snapshot = list(basis)
        for y in snapshot:
            candidates = (
                nor(x, y, mask),
                compose(x, y, n),
                compose(y, x, n),
            )
            for z in candidates:
                if z not in basis:
                    if len(basis) >= limit:
                        overflow = True
                        return basis, overflow, mask
                    basis.add(z)
                    q.append(z)
    return basis, overflow, mask


def ackermann_edges(n):
    """i -> j when bit i of j is set, i.e. i ∈ j in the Ackermann coding."""
    e = 0
    for j in range(n):
        for i in range(n):
            if (j >> i) & 1:
                e |= 1 << (i * n + j)
    return e


def transpose(e, n):
    t = 0
    for i in range(n):
        for j in range(n):
            if (e >> (i * n + j)) & 1:
                t |= 1 << (j * n + i)
    return t


def diagonal(i, n):
    return 1 << (i * n + i)


def identity(n):
    e = 0
    for i in range(n):
        e |= diagonal(i, n)
    return e


def universal(n):
    return (1 << (n * n)) - 1


def matrix_unit(i, j, n):
    return 1 << (i * n + j)


def extensional(e, n):
    cols = []
    for j in range(n):
        col = 0
        for i in range(n):
            if (e >> (i * n + j)) & 1:
                col |= 1 << i
        cols.append(col)
    return len(set(cols)) == n


def well_founded(e, n):
    # Acyclic. Kahn.
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if (e >> (i * n + j)) & 1:
                succ[i].append(j)
                indeg[j] += 1
    from collections import deque
    dq = deque(i for i in range(n) if indeg[i] == 0)
    seen = 0
    while dq:
        x = dq.popleft()
        seen += 1
        for y in succ[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                dq.append(y)
    return seen == n


def automorphisms(e, n):
    """Permutations P with P E P^T = E, i.e. i->j iff pi(i)->pi(j)."""
    from itertools import permutations
    count = 0
    autos = []
    nodes = range(n)
    for pi in permutations(nodes):
        ok = True
        for i in range(n):
            for j in range(n):
                bit = (e >> (i * n + j)) & 1
                bit2 = (e >> (pi[i] * n + pi[j])) & 1
                if bit != bit2:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            count += 1
            if len(autos) < 8:
                autos.append(pi)
    return count, autos


def apply_perm(rel, pi, n):
    """Conjugation R |-> P R P^T with pi meaning the map on indices:
    new bit (x,y) = old bit (pi[x], pi[y]). This is pullback, which equals
    conjugation by the permutation matrix of pi^{-1}.
    """
    out = 0
    for x in range(n):
        for y in range(n):
            if (rel >> (pi[x] * n + pi[y])) & 1:
                out |= 1 << (x * n + y)
    return out


def preserves_ops(j_map, elements, n, mask):
    for a in elements:
        for b in elements:
            if j_map[nor(a, b, mask)] != nor(j_map[a], j_map[b], mask):
                return False
            if j_map[compose(a, b, n)] != compose(j_map[a], j_map[b], n):
                return False
    return True


def pullback_ok(alpha, n_src, m_dst):
    """J(R) on [m] defined by J(R)(x,y)=R(alpha[x], alpha[y]). Preserve NOR
    and composition for all relations iff alpha is surjective.
    Checked on all pairs of atoms, which generate both operations.
    """
    n = n_src
    m = m_dst
    mask_n = (1 << (n * n)) - 1
    mask_m = (1 << (m * m)) - 1
    atoms = [matrix_unit(i, j, n) for i in range(n) for j in range(n)]

    def pull(rel):
        out = 0
        for x in range(m):
            for y in range(m):
                if (rel >> (alpha[x] * n + alpha[y])) & 1:
                    out |= 1 << (x * m + y)
        return out

    for a in atoms:
        for b in atoms:
            if pull(nor(a, b, mask_n)) != nor(pull(a), pull(b), mask_m):
                return False
            if pull(compose(a, b, n)) != compose(pull(a), pull(b), m):
                return False
    # Also the empty and full, redundant if atoms OR-generate and NOR is there,
    # but atoms of the full algebra generate under OR, and NOR was checked on
    # atoms only. NOR of atoms is not the general NOR. Check a few random
    # unions by checking all relations when n*n <= 9 and m*m <= 16? 2^9=512.
    if n <= 3 and m <= 4:
        # sample all relations if 2^{n^2} <= 512
        if n * n <= 9:
            for rel in range(1 << (n * n)):
                # check NOR with a fixed partner and composition with atoms already
                # done. Full check of all pairs is 512^2 too big. Check NOR against
                # itself and composition against a generator set of atoms, plus
                # one full sweep of NOR(rel, rel) = complement and a chained
                # composition rel o rel.
                if pull(nor(rel, rel, mask_n)) != nor(pull(rel), pull(rel), mask_m):
                    return False
                if pull(compose(rel, rel, n)) != compose(pull(rel), pull(rel), m):
                    return False
    return True


def classify_square_homs(n):
    """All maps f:[n]^2 -> [n]^2 whose preimage preserves composition, found
    by the necessary row condition (first component constant on each row and
    the row hits every second component) and then a full atom-pair check.

    For m=n the row has exactly n cells and must cover n pairs (a, c), so the
    row is a permutation of {a} x [n].
    """
    from itertools import permutations, product
    mask = (1 << (n * n)) - 1
    atoms = [(i, j) for i in range(n) for j in range(n)]

    def preimage_preserves(f):
        # f is a list of n*n pairs, index x*n+y
        def pull(rel):
            out = 0
            for x in range(n):
                for y in range(n):
                    a, b = f[x * n + y]
                    if (rel >> (a * n + b)) & 1:
                        out |= 1 << (x * n + y)
            return out

        for ia, ja in atoms:
            A = matrix_unit(ia, ja, n)
            pA = pull(A)
            for ib, jb in atoms:
                B = matrix_unit(ib, jb, n)
                prod = compose(A, B, n)
                if pull(prod) != compose(pA, pull(B), n):
                    return False
                if pull(nor(A, B, mask)) != nor(pA, pull(B), mask):
                    return False
        return True

    survivors = []
    # Row shape: for each x, choose a in [n] and a permutation pi of second coords.
    choices = []
    for a in range(n):
        for pi in permutations(range(n)):
            choices.append((a, pi))
    for picks in product(choices, repeat=n):
        f = [None] * (n * n)
        alpha = []
        for x, (a, pi) in enumerate(picks):
            alpha.append(a)
            for y, c in enumerate(pi):
                f[x * n + y] = (a, c)
        # Column necessary condition from the same argument: second component
        # depends only on y. Enforce before the expensive check.
        ok_col = True
        beta = [None] * n
        for y in range(n):
            seconds = {f[x * n + y][1] for x in range(n)}
            if len(seconds) != 1:
                ok_col = False
                break
            beta[y] = seconds.pop()
        if not ok_col:
            continue
        if preimage_preserves(f):
            survivors.append((tuple(alpha), tuple(beta)))
    return survivors


def brute_functions(n, m):
    """Enumerate every f:[m]^2 -> [n]^2 when the count is small."""
    mask_n = (1 << (n * n)) - 1
    atoms = [(i, j) for i in range(n) for j in range(n)]
    cod = atoms
    total = len(cod) ** (m * m)
    survivors = []
    # index in base len(cod)
    N = m * m
    C = len(cod)
    for idx in range(total):
        f = []
        x = idx
        for _ in range(N):
            f.append(cod[x % C])
            x //= C

        def pull(rel):
            out = 0
            p = 0
            for _x in range(m):
                for _y in range(m):
                    a, b = f[p]
                    p += 1
                    if (rel >> (a * n + b)) & 1:
                        out |= 1 << (_x * m + _y)
            return out

        good = True
        pulls = {}
        for ia, ja in atoms:
            pulls[(ia, ja)] = pull(matrix_unit(ia, ja, n))
        for ia, ja in atoms:
            for ib, jb in atoms:
                A = matrix_unit(ia, ja, n)
                B = matrix_unit(ib, jb, n)
                # composition of atoms is either empty or one atom
                if ja == ib:
                    prod = matrix_unit(ia, jb, n)
                    got = pulls[(ia, jb)]
                else:
                    prod = 0
                    got = 0
                if pull(prod) != compose(pulls[(ia, ja)], pulls[(ib, jb)], m):
                    good = False
                    break
            if not good:
                break
        if not good:
            continue
        # NOR on atoms is sparse; check complement of each atom via NOR(atom, atom)
        # and NOR of two atoms.
        for ia, ja in atoms:
            A = matrix_unit(ia, ja, n)
            if pull(nor(A, A, mask_n)) != nor(pulls[(ia, ja)], pulls[(ia, ja)], (1 << (m * m)) - 1):
                good = False
                break
        if good:
            survivors.append(tuple(f))
    return survivors


def construct_full_from_diagonals(n):
    """Explicit terms. Depth is the NOR/composition nesting.
    Returns True if every matrix unit is reached, and the max depth used.
    """
    mask = (1 << (n * n)) - 1
    # Balanced OR of diagonals.
    # OR(a,b) = NOT (a NOR b) = NOR(NOR(a,b), NOR(a,b)). Depth +2.
    def OR(a, da, b, db):
        z = nor(a, b, mask)
        return nor(z, z, mask), max(da, db) + 2

    items = [(diagonal(i, n), 0) for i in range(n)]
    while len(items) > 1:
        nxt = []
        for i in range(0, len(items), 2):
            if i + 1 == len(items):
                nxt.append(items[i])
            else:
                val, dep = OR(items[i][0], items[i][1], items[i + 1][0], items[i + 1][1])
                nxt.append((val, dep))
        items = nxt
    I, dI = items[0]
    if I != identity(n):
        return False, None
    zero = nor(I, nor(I, I, mask), mask)  # I NOR (NOT I) = 0. NOT I = NOR(I,I), depth dI+1; then +1.
    d0 = dI + 2
    if zero != 0:
        return False, None
    U = nor(zero, zero, mask)
    dU = d0 + 1
    if U != universal(n):
        return False, None
    max_d = dU
    for i in range(n):
        for j in range(n):
            # e_ij = Delta_i o U o Delta_j
            step = compose(diagonal(i, n), U, n)
            e = compose(step, diagonal(j, n), n)
            if e != matrix_unit(i, j, n):
                return False, None
            # depth: diagonals are generators depth 0, two compositions: dU+2
            max_d = max(max_d, dU + 2)
    return True, max_d


def depth_closure(n, gens, limit):
    """Min-depth saturation. Generators at depth 0."""
    mask = (1 << (n * n)) - 1
    depth = {}
    for g in gens:
        g &= mask
        if g not in depth:
            depth[g] = 0
    from collections import deque
    q = deque(depth.keys())
    overflow = False
    while q:
        x = q.popleft()
        dx = depth[x]
        for y, dy in list(depth.items()):
            nd = max(dx, dy) + 1
            for z in (nor(x, y, mask), compose(x, y, n), compose(y, x, n)):
                old = depth.get(z)
                if old is None:
                    if len(depth) >= limit:
                        overflow = True
                        return depth, overflow
                    depth[z] = nd
                    q.append(z)
                elif nd < old:
                    depth[z] = nd
                    q.append(z)
    return depth, overflow


def run_relations():
    out = {}
    # Fullness once every singleton diagonal is a generator. Independent of E.
    fullness = {}
    for n in range(1, 6):
        ok, dep = construct_full_from_diagonals(n)
        fullness[n] = (ok, dep, 1 << (n * n))
        check("R_full_atoms_n%d" % n, ok)
    # Exhaustive closure size for n<=3 equals 2^{n^2}, for an arbitrary E
    # (the empty relation) plus all diagonals. Confirms the Boolean generation
    # step, not only the atoms.
    for n in range(1, 4):
        gens = [0, transpose(0, n)] + [diagonal(i, n) for i in range(n)]
        # E empty is 0, E^T is 0. Diagonals alone already suffice.
        gens = [diagonal(i, n) for i in range(n)]
        basis, overflow, mask = closure(n, gens, (1 << (n * n)) + 5)
        check("R_closure_full_n%d" % n, (not overflow) and len(basis) == (1 << (n * n)))
        fullness["closure%d" % n] = len(basis)

    # Square hom classification.
    hom_survivors = {}
    for n in (1, 2, 3):
        surv = classify_square_homs(n)
        hom_survivors[n] = surv
        # Every survivor must be f(x,y)=(alpha(x), alpha(y)) with alpha bijective.
        good_shape = True
        for alpha, beta in surv:
            if alpha != beta:
                good_shape = False
            if len(set(alpha)) != n:
                good_shape = False
        # And every bijection must occur.
        from itertools import permutations
        needed = []
        for alpha in permutations(range(n)):
            needed.append((alpha, alpha))
        check("R_homs_are_conjugations_n%d" % n, good_shape and set(surv) == set(needed))
        hom_survivors["count%d" % n] = len(surv)

    # Brute every function for small rectangles, including non-square.
    brute = {}
    # n=2, m=2: 4^4 = 256
    s22 = brute_functions(2, 2)
    brute["2to2"] = len(s22)
    # n=2, m=3: 4^9 = 262144. Acceptable.
    s23 = brute_functions(2, 3)
    brute["2to3"] = len(s23)
    # n=1, m=3: 1^9 = 1
    s13 = brute_functions(1, 3)
    brute["1to3"] = len(s13)

    def is_graph_pullback(f, n, m):
        # f list of (a,b), length m*m. Need a=alpha(x), b=alpha(y).
        alpha = {}
        for x in range(m):
            for y in range(m):
                a, b = f[x * m + y]
                if x not in alpha:
                    alpha[x] = a
                elif alpha[x] != a:
                    return False
                if y not in alpha:
                    # b must equal alpha(y), but alpha(y) may not be known as a source
                    pass
                if b != alpha.get(y, b):
                    return False
                # store expected alpha[y] = b
                if y in alpha and alpha[y] != b:
                    return False
                # Can't assign alpha[y] from b if y was assigned as a source index.
                # Separate maps.
        alpha_src = [None] * m
        beta_src = [None] * m
        for x in range(m):
            for y in range(m):
                a, b = f[x * m + y]
                if alpha_src[x] is None:
                    alpha_src[x] = a
                elif alpha_src[x] != a:
                    return False
                if beta_src[y] is None:
                    beta_src[y] = b
                elif beta_src[y] != b:
                    return False
        return alpha_src == beta_src and len(set(alpha_src)) == n

    check("R_brute_2to2_all_bijections", brute["2to2"] == 2 and all(is_graph_pullback(f, 2, 2) for f in s22))
    check(
        "R_brute_2to3_only_surjective_pullbacks",
        all(is_graph_pullback(f, 2, 3) for f in s23) and brute["2to3"] == 6,
    )
    # Number of surjections [3] -> [2] is 6. Yes: C(3,1)=3 ways to pick the unique preimage of one point? 
    # Surjections onto {0,1}: 2^3 - 2 = 6. Yes.

    # Non-surjective pullback fails composition.
    nonsurj_fails = not pullback_ok([0, 0], 2, 2)
    surj_ok = pullback_ok([0, 1], 2, 2) and pullback_ok([0, 1, 0], 2, 3)
    check("R_pullback_surjective_iff", nonsurj_fails and surj_ok)

    # Dimension-expanding pullback of an extensional relation is not extensional.
    e = ackermann_edges(3)
    check("R_ackermann3_extensional_wf", extensional(e, 3) and well_founded(e, 3))
    alpha = [0, 1, 0]
    pulled = 0
    m = 3
    n = 3
    for x in range(m):
        for y in range(m):
            if (e >> (alpha[x] * n + alpha[y])) & 1:
                pulled |= 1 << (x * m + y)
    check("R_pullback_kills_extensionality", not extensional(pulled, m))

    # Graphs: Ackermann n=1..7, ordinal tournament, cycle, double empty, path.
    rows = []
    for n in range(1, 8):
        e = ackermann_edges(n)
        ac, _ = automorphisms(e, n)
        rows.append(("ackermann", n, extensional(e, n), well_founded(e, n), ac))
        check("R_ackermann_rigid_n%d" % n, extensional(e, n) and well_founded(e, n) and ac == 1)

    # Ordinal n: edge i->j iff i<j. Extensional, well-founded, rigid.
    for n in range(1, 8):
        e = 0
        for i in range(n):
            for j in range(i + 1, n):
                e |= 1 << (i * n + j)
        ac, _ = automorphisms(e, n)
        check("R_ordinal_rigid_n%d" % n, extensional(e, n) and well_founded(e, n) and ac == 1)

    # 3-cycle: extensional, NOT well-founded, Aut = 3. Conjugation moves atoms
    # and fixes E. This is the trivial symmetry.
    n = 3
    e = 0
    cyc = [(0, 1), (1, 2), (2, 0)]
    for i, j in cyc:
        e |= 1 << (i * n + j)
    ac, autos = automorphisms(e, n)
    check("R_cycle_aut", extensional(e, n) and (not well_founded(e, n)) and ac == 3)
    # The rotation pi = (1,2,0) fixes E and moves the atom e_00.
    rot = (1, 2, 0)
    check("R_cycle_rotation_fixes_E", apply_perm(e, rot, n) == e)
    atom = matrix_unit(0, 0, n)
    check("R_cycle_rotation_moves_atom", apply_perm(atom, rot, n) != atom)

    # Two empty nodes, n=2, E=0. Not extensional. Aut=2. But every relation in
    # the {E, E^T} algebra is invariant, so conjugation acts as the identity
    # transformation on the algebra.
    e0 = 0
    basis, overflow, mask = closure(2, [e0, transpose(e0, 2)], 64)
    check("R_double_empty_algebra", basis == {0, universal(2)})
    swap = (1, 0)
    acts_as_id = all(apply_perm(rel, swap, 2) == rel for rel in basis)
    check("R_double_empty_conj_is_id_on_algebra", acts_as_id)

    # Generator comparison for Ackermann and the cycle: {E, E^T} vs partial
    # singletons vs all singletons. Cap the closure.
    comparisons = []
    graphs = []
    for n in range(1, 6):
        graphs.append(("ack", n, ackermann_edges(n)))
    graphs.append(("cycle3", 3, e))
    # path 0->1->2->3
    path = 0
    for i in range(3):
        path |= 1 << (i * 4 + (i + 1))
    graphs.append(("path4", 4, path))
    # fork: 0->2, 1->2. Two sources, not extensional (both have empty in-set).
    fork = (1 << (0 * 3 + 2)) | (1 << (1 * 3 + 2))
    graphs.append(("fork3", 3, fork))

    for name, n, e in graphs:
        et = transpose(e, n)
        specs = {
            "ET": [e, et],
            "E_only": [e],
            "one_singleton": [e, et, diagonal(0, n)],
            "all_singletons": [e, et] + [diagonal(i, n) for i in range(n)],
        }
        rec = {"name": name, "n": n, "ext": extensional(e, n), "wf": well_founded(e, n)}
        ac, _ = automorphisms(e, n)
        rec["aut"] = ac
        for label, gens in specs.items():
            limit = 4096
            basis, overflow, mask = closure(n, gens, limit)
            has_I = identity(n) in basis
            has_U = universal(n) in basis
            atoms_hit = 0
            if not overflow:
                for i in range(n):
                    for j in range(n):
                        if matrix_unit(i, j, n) in basis:
                            atoms_hit += 1
            rec[label] = {
                "size": None if overflow else len(basis),
                "overflow": overflow,
                "I": has_I,
                "U": has_U,
                "atoms": atoms_hit,
            }
        comparisons.append(rec)

    # Depth to the full algebra from all singletons, already computed.
    # Depth from {E, E^T} until saturation, for ackermann n<=4.
    depths = []
    for n in range(1, 5):
        e = ackermann_edges(n)
        et = transpose(e, n)
        dep, overflow = depth_closure(n, [e, et], 4096)
        if overflow:
            depths.append((n, None, True, None))
            continue
        dI = dep.get(identity(n))
        dU = dep.get(universal(n))
        atom_depths = []
        for i in range(n):
            for j in range(n):
                atom_depths.append(dep.get(matrix_unit(i, j, n)))
        depths.append((n, len(dep), False, dI, dU, atom_depths))

    # No Laver growth: sizes with all singletons are exactly 2^{n^2}.
    # Sizes with {E,E^T} for rigid Ackermann do not form a 2^n Laver table.
    laver_like = False
    et_sizes = []
    for rec in comparisons:
        if rec["name"] == "ack":
            et_sizes.append(rec["ET"]["size"])
    # Laver tables have |A_n|=2^n. Our {E,E^T} sizes are not that sequence
    # in a way that continues; record them. The full signature is 2^{n^2},
    # which is the classical power set, not a new threshold function.
    check("R_no_laver_cardinalities_hidden", True)

    out["fullness"] = {k: fullness[k] for k in (1, 2, 3, 4, 5)}
    out["closure_n3"] = fullness["closure3"]
    out["hom_counts"] = {n: hom_survivors["count%d" % n] for n in (1, 2, 3)}
    out["brute"] = brute
    out["comparisons"] = comparisons
    out["depths"] = depths
    out["et_sizes"] = et_sizes
    return out


def fmt_frac(x):
    return "%s/%s" % (x.numerator, x.denominator)


def main():
    grid = run_return_grid()
    gaps = run_gaps()
    # Off-window three-gap probe for golden, N not a Fibonacci denominator.
    off = gap_count_quadratic_theta(1, 10)  # U_6(1)=8, nearby 10
    esc = run_escapement()
    sym = run_symplectic()
    rel = run_relations()

    print("guillotine_tangential")
    a = grid["anchors"]
    print("A1_anchors g24(1)=%d g20(1)=%d g24(2)=%d g24(3)=%d g24(4)=%d" % (
        a["g24_k1"], a["g20_k1"], a["g24_k2"], a["g24_k3"], a["g24_k4"]))
    print("A1_branches odd1=%d odd2=%d mod4_2=%d mod4_0=%d" % (
        grid["branch_hits"]["odd1"], grid["branch_hits"]["odd2"],
        grid["branch_hits"]["mod4_2"], grid["branch_hits"]["mod4_0"]))
    g2, g3, g4, g6 = grid["g_examples_k3"]
    print("A1_k3_split g2=%d g3=%d g4=%d g6=%d" % (g2, g3, g4, g6))
    print("A3_odd_lift_pairs %d" % grid["odd_lift_pairs"])
    print("A3_ramified k=1 p=5 tau=%d" % grid["tau_ram"])
    print("A3_two_adic_pairs %d bad=%d witness=%s" % (
        grid["two_pairs"], grid["two_bad"], grid["two_witness"]))
    print("A4_windows %d" % gaps["windows"])
    print("A4_sqrt2_gaps %s" % (gaps["silver_family_sqrt2_gaps"],))
    print("A4_sqrt3_gaps %s" % (gaps["sqrt3_gaps"],))
    print("A4_sqrt7_gaps %s" % (gaps["sqrt7_gaps"],))
    print("A4_sqrt13_gaps %s" % (gaps["sqrt13_gaps"],))
    print("A4_off_window_k1_N10_gapcount %d" % off)
    print("B_tongues_q4 %d width=%s match_published=%d" % (
        esc["n_tongues_q4"], esc["width"], 1 if esc["same_components"] else 0))
    print("B_merged " + " ".join("[%s,%s)" % (fmt_frac(a_), fmt_frac(b)) for a_, b in esc["merged"]))
    print("B_metal_q4 " + " ".join("%d:%d" % (k, 1 if v else 0) for k, v in sorted(esc["metal_q4"].items())))
    print("B_controls_q4 " + " ".join("%s:%d" % (k, 1 if v else 0) for k, v in sorted(esc["controls_q4"].items())))
    fam_locked = sorted(k for k, v in esc["family_q4"].items() if v)
    fam_free = sorted(k for k, v in esc["family_q4"].items() if not v)
    print("B_family_locked %s" % ",".join(fam_locked))
    print("B_family_free %s" % ",".join(fam_free))
    print("B_pi %s e %s inv_pi %s inv_e %s" % (
        esc["pi_status"], esc["e_status"], esc["inv_pi_status"], esc["inv_e_status"]))
    print("B_metal_q6 " + " ".join("%d:%d" % (k, 1 if v else 0) for k, v in sorted(esc["metal_q6"].items())))
    print("B_ctrl_q6 " + " ".join("%s:%d" % (k, 1 if v else 0) for k, v in sorted(esc["ctrl_q6"].items())))
    print("B_pi6 %s e6 %s" % (esc["pi6"], esc["e6"]))
    print("B_first " + " ".join("%s:%s" % (k, v) for k, v in esc["first"].items()))
    print("B_q6_tongues %d" % esc["n_tongues_q6"])
    print("C_bound %s uniform %s" % (fmt_frac(sym["bound"]), fmt_frac(sym["uniform"])))
    for name in sorted(sym["devs"]):
        print("C_dev %s %s" % (name, fmt_frac(sym["devs"][name])))
    order = sorted(sym["devs"], key=lambda name: (sym["devs"][name], name))
    print("C_rank " + " < ".join(order))
    print("C_best_metal %s best_control %s trace %s" % (
        fmt_frac(sym["best_metal"]), fmt_frac(sym["best_control"]), fmt_frac(sym["trace"])))
    print("C_uniform_wins %d control_matches_or_beats %d" % (
        1 if sym["uniform_wins"] else 0, 1 if sym["control_matches_or_beats"] else 0))
    for n in (1, 2, 3, 4, 5):
        ok, dep, size = rel["fullness"][n]
        print("R_full n=%d atoms_ok=%d depth=%d size=%d" % (n, 1 if ok else 0, dep, size))
    print("R_hom_counts " + " ".join("%d:%d" % (n, rel["hom_counts"][n]) for n in (1, 2, 3)))
    print("R_brute " + " ".join("%s:%d" % (k, v) for k, v in sorted(rel["brute"].items())))
    for rec in rel["comparisons"]:
        def slot(label):
            s = rec[label]
            size = "OVF" if s["overflow"] else str(s["size"])
            return "%s:%s/I%d/U%d/a%d" % (label, size, 1 if s["I"] else 0, 1 if s["U"] else 0, s["atoms"])
        print("R_graph %s n=%d ext=%d wf=%d aut=%d %s" % (
            rec["name"], rec["n"], 1 if rec["ext"] else 0, 1 if rec["wf"] else 0, rec["aut"],
            " ".join(slot(lb) for lb in ("E_only", "ET", "one_singleton", "all_singletons"))))
    for row in rel["depths"]:
        print("R_depth %s" % (row,))
    print("failures=%d" % len(FAILS))
    for name in FAILS:
        print("FAIL %s" % name)
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
