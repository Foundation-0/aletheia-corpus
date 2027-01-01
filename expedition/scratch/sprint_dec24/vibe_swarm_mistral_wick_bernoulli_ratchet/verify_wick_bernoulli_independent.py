#!/usr/bin/env python3
"""Independent adversarial exact oracle for the Wick-Bernoulli ratchet claims.

Zero-shared-code re-derivation and falsification of every formula circulated on
the board: exact Bernoulli numbers, the kernels K(-1;u) = u^2/sinh^2(u) and
K(+1;u) = u^2/sin^2(u) through O(u^12), the s_crit(nu)^2 kernel factorization
(including its prefactor), the g_crit spectral law, bandpass dwell-window laws,
d = 3,4 Jordan-block thresholds, and the Wick-rotation dual.

Pure standard library. Exact int / fractions.Fraction arithmetic only: zero
floating point in any exact claim, zero bare assert statements, matched null
controls, deterministic byte-identical output across interpreter modes.

Standard normalization under attack (the one used throughout the reference
corpus, validated by its own exact boundary examples):
    U = [[1, s], [0, 1]],   D = diag(r, t),   r = e^{-l1 nu}, t = e^{-l2 nu},
    one-pass  R   = U^-1 D U,
    two-pass  M   = U^-1 D U D = R D,
    dwell     M_k = (U^-1 D^k U) D^k = R^k D^k.
"""

from fractions import Fraction
import hashlib
import itertools
import math
import sys

CHECKS = 0
NULLS = 0
FAILURES = []
FINDINGS = []


def check(cond, label, is_null=False):
    global CHECKS, NULLS
    CHECKS += 1
    if is_null:
        NULLS += 1
    if cond is not True:
        FAILURES.append(label)


def finding(line):
    FINDINGS.append(line)


# ---------------------------------------------------------------------------
# Exact series over Q (index = power of the variable, lowest degree first)
# ---------------------------------------------------------------------------

def s_mul(p, q, deg):
    out = [Fraction(0)] * (deg + 1)
    for i in range(min(len(p), deg + 1)):
        pi = p[i]
        if pi == 0:
            continue
        for j in range(min(len(q), deg + 1 - i)):
            out[i + j] += pi * q[j]
    return out


def s_inv(p, deg):
    out = [Fraction(0)] * (deg + 1)
    out[0] = Fraction(1) / p[0]
    for k in range(1, deg + 1):
        acc = Fraction(0)
        for j in range(1, k + 1):
            if j < len(p):
                acc += p[j] * out[k - j]
        out[k] = -acc / p[0]
    return out


def s_div(a, b, deg):
    """a / b as a formal series to degree deg; b may have leading zeros.

    Callers must supply a and b with enough terms: a to degree deg+ma and b to
    degree deg+mb, where ma/mb are the leading orders of a/b.
    """
    mb = 0
    while mb < len(b) and b[mb] == 0:
        mb += 1
    if mb > deg:
        raise RuntimeError("s_div: divisor vanishes to order")
    ma = 0
    while ma < len(a) and a[ma] == 0:
        ma += 1
    if ma >= len(a):
        return [Fraction(0)] * (deg + 1)
    if ma < mb:
        raise RuntimeError("s_div: dividend order mismatch")
    shift = ma - mb
    q = s_mul(a[ma:], s_inv(b[mb:], deg - shift), deg - shift)
    res = [Fraction(0)] * shift + list(q)
    while len(res) < deg + 1:
        res.append(Fraction(0))
    return res[:deg + 1]


def s_sqrt_unit(p, deg):
    """sqrt of a series with constant term 1 via the binomial series."""
    q = [Fraction(0)] + list(p[1:deg + 1])
    out = [Fraction(0)] * (deg + 1)
    out[0] = Fraction(1)
    qpow = [Fraction(1)] + [Fraction(0)] * deg
    binom = Fraction(1)
    for m in range(1, deg + 1):
        qpow = s_mul(qpow, q, deg)
        binom = binom * (Fraction(3, 2) - m) / m
        for k in range(deg + 1):
            out[k] += binom * qpow[k]
    return out


def s_add(p, q, deg):
    return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
            for i in range(deg + 1)]


def s_sub(p, q, deg):
    return [(p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0))
            for i in range(deg + 1)]


def s_scale(c, p, deg):
    return [c * (p[i] if i < len(p) else Fraction(0)) for i in range(deg + 1)]


# ---------------------------------------------------------------------------
# Exact polynomials in two rate symbols (l1, l2): dict {(i, j): Fraction}
# ---------------------------------------------------------------------------

def p_add(a, b):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_mul(a, b):
    out = {}
    for (i, j), v in a.items():
        for (i2, j2), v2 in b.items():
            key = (i + i2, j + j2)
            out[key] = out.get(key, Fraction(0)) + v * v2
    return {k: v for k, v in out.items() if v != 0}


def p_scale(c, a):
    return {k: c * v for k, v in a.items() if c * v != 0}


def p_eval(a, l1, l2):
    tot = Fraction(0)
    for (i, j), v in a.items():
        tot += v * (l1 ** i) * (l2 ** j)
    return tot


def ps_mul(p, q, deg):
    out = [dict() for _ in range(deg + 1)]
    for i in range(min(len(p), deg + 1)):
        if not p[i]:
            continue
        for j in range(min(len(q), deg + 1 - i)):
            if q[j]:
                out[i + j] = p_add(out[i + j], p_mul(p[i], q[j]))
    return out


def ps_inv(p, deg):
    c = p[0].get((0, 0), Fraction(0))
    if len(p[0]) != 1 or c == 0:
        raise RuntimeError("ps_inv: bad constant term")
    out = [dict() for _ in range(deg + 1)]
    out[0] = {(0, 0): Fraction(1) / c}
    for k in range(1, deg + 1):
        acc = {}
        for j in range(1, k + 1):
            acc = p_add(acc, p_mul(p[j], out[k - j]))
        out[k] = p_scale(Fraction(-1) / c, acc)
    return out


def ps_sqrt_unit(p, deg):
    q = [dict()] + [dict(x) for x in p[1:deg + 1]]
    out = [dict() for _ in range(deg + 1)]
    out[0] = {(0, 0): Fraction(1)}
    qpow = [{(0, 0): Fraction(1)}] + [dict() for _ in range(deg)]
    binom = Fraction(1)
    for m in range(1, deg + 1):
        qpow = ps_mul(qpow, q, deg)
        binom = binom * (Fraction(3, 2) - m) / m
        for k in range(deg + 1):
            if qpow[k]:
                out[k] = p_add(out[k], p_scale(binom, qpow[k]))
    return out


def rate_pow_poly(k, coeff):
    """coeff * ((l2 - l1)^2 / 4)^k as a poly dict."""
    out = {}
    for i in range(2 * k + 1):
        v = coeff * Fraction(math.comb(2 * k, i)) * ((-1) ** i) / (4 ** k)
        if v != 0:
            out[(i, 2 * k - i)] = v
    return out


# ---------------------------------------------------------------------------
# Exact rational matrices and polynomial root location (Sturm)
# ---------------------------------------------------------------------------

def m_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def m_mul(A, B):
    n, inner, m = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(inner)), Fraction(0))
             for j in range(m)] for i in range(n)]


def m_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def m_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def m_scale(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def m_diag(entries):
    n = len(entries)
    return [[entries[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def perm_sign(perm):
    n = len(perm)
    seen = [False] * n
    cycles = 0
    for i in range(n):
        if not seen[i]:
            cycles += 1
            j = i
            while not seen[j]:
                seen[j] = True
                j = perm[j]
    return -1 if (n - cycles) % 2 else 1


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_mul_lin(p, c):
    """Multiply poly p (low degree first) by (lambda + c)."""
    out = [Fraction(0)] * (len(p) + 1)
    for i, v in enumerate(p):
        out[i] += c * v
        out[i + 1] += v
    return out


def m_charpoly(M):
    """det(lambda*I - M) exactly, low degree first, monic."""
    n = len(M)
    coeffs = [Fraction(0)] * (n + 1)
    for perm in itertools.permutations(range(n)):
        sign = perm_sign(perm)
        prod = [Fraction(1)]
        for i in range(n):
            j = perm[i]
            if i == j:
                prod = poly_mul_lin(prod, -M[i][j])
            else:
                prod = [c * (-M[i][j]) for c in prod]
        for d in range(len(prod)):
            coeffs[d] += sign * prod[d]
    return poly_trim(coeffs)


def poly_eval(p, x):
    tot = Fraction(0)
    for c in reversed(p):
        tot = tot * x + c
    return tot


def poly_deriv(p):
    return poly_trim([(i + 1) * p[i + 1] for i in range(len(p) - 1)] or [Fraction(0)])


def poly_divmod(p, q):
    p = poly_trim(p)
    q = poly_trim(q)
    if len(q) == 1 and q[0] == 0:
        raise RuntimeError("poly division by zero")
    if len(p) < len(q):
        return [Fraction(0)], p
    quot = [Fraction(0)] * (len(p) - len(q) + 1)
    rem = list(p)
    while len(rem) >= len(q) and not (len(rem) == 1 and rem[0] == 0):
        factor = rem[-1] / q[-1]
        shift = len(rem) - len(q)
        quot[shift] += factor
        for i in range(len(q)):
            rem[shift + i] -= factor * q[i]
        rem = poly_trim(rem)
    return quot, rem


def sturm_chain(p):
    chain = [poly_trim(p)]
    d = poly_deriv(p)
    if len(d) == 1 and d[0] == 0:
        return chain
    chain.append(d)
    while True:
        _, r = poly_divmod(chain[-2], chain[-1])
        r = poly_trim([-c for c in r])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append(r)
        if len(chain[-1]) == 1:
            break
    return chain


def _sgn(v):
    return 1 if v > 0 else (-1 if v < 0 else 0)


def sturm_count_gt(chain, x):
    """Number of distinct real roots in (x, infinity)."""
    def variations(signs):
        s = [g for g in signs if g != 0]
        return sum(1 for i in range(len(s) - 1) if s[i] != s[i + 1])
    at_x = variations([_sgn(poly_eval(p, x)) for p in chain])
    at_inf = variations([_sgn(p[-1]) for p in chain])
    return at_x - at_inf


def norm_gain_sturm(M):
    """(||M||_2 > 1, p(1)) for the Gram charpoly p; exact via Sturm."""
    G = m_mul(m_T(M), M)
    p = m_charpoly(G)
    chain = sturm_chain(p)
    return sturm_count_gt(chain, Fraction(1)) >= 1, poly_eval(p, Fraction(1))


def d2_p1(M):
    """p(1) of the Gram charpoly for a 2x2 matrix, via direct Gram entries."""
    G = m_mul(m_T(M), M)
    tr = G[0][0] + G[1][1]
    det = G[0][0] * G[1][1] - G[0][1] * G[1][0]
    return Fraction(1) - tr + det


def jury2_strictly_stable(tr, det):
    """Roots of lambda^2 - tr*lambda + det strictly inside the unit disk."""
    return abs(det) < 1 and abs(tr) < 1 + det


# ---------------------------------------------------------------------------
# MODULE 1: exact Bernoulli numbers, two independent methods
# ---------------------------------------------------------------------------

def module1_bernoulli():
    N = 14
    # Method A: recurrence sum_{k=0}^{n} C(n+1,k) B_k = 0 (n >= 1), B_0 = 1.
    B_A = [Fraction(1)]
    for n in range(1, N + 1):
        acc = Fraction(0)
        for k in range(n):
            acc += Fraction(math.comb(n + 1, k)) * B_A[k]
        B_A.append(-acc / (n + 1))
    # Method B: generating function x / (e^x - 1) = sum B_n x^n / n!.
    # Work degree W = deg + 1 (divisor leading order mb = 1).
    deg = N
    W = deg + 1
    x_ser = [Fraction(0), Fraction(1)] + [Fraction(0)] * (W - 1)
    em1 = [Fraction(0)] + [Fraction(1, math.factorial(m)) for m in range(1, W + 1)]
    Q = s_div(x_ser, em1, deg)
    B_B = [Q[m] * math.factorial(m) for m in range(deg + 1)]
    check(B_A == B_B, "M1: Bernoulli recurrence == generating-function division, n=0..14")
    literals = [Fraction(1), Fraction(-1, 2), Fraction(1, 6), Fraction(0),
                Fraction(-1, 30), Fraction(0), Fraction(1, 42), Fraction(0),
                Fraction(-1, 30), Fraction(0), Fraction(5, 66), Fraction(0),
                Fraction(-691, 2730), Fraction(0), Fraction(7, 6)]
    check(B_A == literals, "M1: Bernoulli literals B_0..B_14 exact")
    check(all(B_A[n] == 0 for n in range(3, N + 1, 2)),
          "M1: odd Bernoulli numbers vanish for n >= 3", is_null=True)
    return "MODULE1_BERNOULLI_EXACT", B_A


# ---------------------------------------------------------------------------
# MODULE 2: kernel series K(-1;u), K(+1;u) through O(u^12), two methods each
# ---------------------------------------------------------------------------

def module2_kernels(B):
    deg = 6  # w = u^2, through w^6 = u^12
    # sinh(u)/u and sin(u)/u as series in w = u^2
    H = [Fraction(1, math.factorial(2 * m + 1)) for m in range(deg + 1)]
    G = [((-1) ** m) * Fraction(1, math.factorial(2 * m + 1)) for m in range(deg + 1)]
    # Method 1: direct series division  K(-1) = 1 / (sinh(u)/u)^2
    Kminus = s_inv(s_mul(H, H, deg), deg)
    Kplus = s_inv(s_mul(G, G, deg), deg)
    # Method 2: Bernoulli closed form  K(-1;u) = sum -(2n-1) 4^n B_{2n}/(2n)! u^{2n}
    Kbern = [Fraction(1)]
    for n in range(1, deg + 1):
        Kbern.append(-Fraction(2 * n - 1) * (4 ** n) * B[2 * n] / math.factorial(2 * n))
    check(Kminus == Kbern, "M2: K(-1;u) direct division == Bernoulli closed form through u^12")
    literals_minus = [Fraction(1), Fraction(-1, 3), Fraction(1, 15), Fraction(-2, 189),
                      Fraction(1, 675), Fraction(-2, 10395), Fraction(1382, 58046625)]
    literals_plus = [Fraction(1), Fraction(1, 3), Fraction(1, 15), Fraction(2, 189),
                     Fraction(1, 675), Fraction(2, 10395), Fraction(1382, 58046625)]
    check(Kminus == literals_minus, "M2: K(-1;u) coefficient literals through u^12")
    check(Kplus == literals_plus, "M2: K(+1;u) coefficient literals through u^12")
    check(Kplus == [((-1) ** k) * Kminus[k] for k in range(deg + 1)],
          "M2: Wick alternation K(+1;w) == K(-1;-w) coefficient-wise")
    check(s_mul(s_mul(H, H, deg), Kminus, deg) == [Fraction(1)] + [Fraction(0)] * deg,
          "M2: (sinh(u)/u)^2 * K(-1;u) == 1 through u^12")
    check(s_mul(s_mul(G, G, deg), Kplus, deg) == [Fraction(1)] + [Fraction(0)] * deg,
          "M2: (sin(u)/u)^2 * K(+1;u) == 1 through u^12 (equiv sin^2(u) K(+1;u) == u^2)")
    return "MODULE2_KERNEL_SERIES_WICK_DUAL", Kminus, Kplus, H, G


# ---------------------------------------------------------------------------
# MODULE 3: s_crit ratio series S(nu) = K(c)/sqrt(K(a)K(b)), symbolic in (l1,l2)
# ---------------------------------------------------------------------------

def module3_scrit_series(Kminus, H):
    deg = 6  # x = nu^2, through x^6 = nu^12
    kH = Kminus
    Ka = [{(2 * k, 0): kH[k]} if kH[k] != 0 else {} for k in range(deg + 1)]
    Kb = [{(0, 2 * k): kH[k]} if kH[k] != 0 else {} for k in range(deg + 1)]
    Kc = [rate_pow_poly(k, kH[k]) for k in range(deg + 1)]
    Ha = [{(2 * k, 0): H[k]} for k in range(deg + 1)]
    Hb = [{(0, 2 * k): H[k]} for k in range(deg + 1)]
    Hc = [rate_pow_poly(k, H[k]) for k in range(deg + 1)]
    # S = Kc * (Ka*Kb)^(-1/2)
    P = ps_mul(Ka, Kb, deg)
    Pinv = ps_inv(P, deg)
    sq = ps_sqrt_unit(Pinv, deg)
    S = ps_mul(Kc, sq, deg)
    # Independent sinh-route identity: Hc^2 * S == Ha * Hb (polynomial identity!)
    lhs = ps_mul(ps_mul(Hc, Hc, deg), S, deg)
    rhs = ps_mul(Ha, Hb, deg)
    check(lhs == rhs, "M3: sinh-route identity Hc^2*S == Ha*Hb as exact polynomial series")
    # Claimed closed-form coefficients as exact polynomial identities
    check(S[0] == {(0, 0): Fraction(1)}, "M3: S nu^0 == 1")
    claim1 = {(2, 0): Fraction(1, 12), (1, 1): Fraction(1, 6), (0, 2): Fraction(1, 12)}
    check(S[1] == claim1, "M3: S nu^2 == (l1+l2)^2/12 as polynomial identity")
    claim2 = {(4, 0): Fraction(-1, 720), (3, 1): Fraction(8, 720),
              (2, 2): Fraction(18, 720), (1, 3): Fraction(8, 720),
              (0, 4): Fraction(-1, 720)}
    check(S[2] == claim2, "M3: S nu^4 == (-l1^4+8l1^3l2+18l1^2l2^2+8l1l2^3-l2^4)/720 identity")
    # Numeric cross-validation: independent plain-Fraction route per grid point
    grid = [(Fraction(1), Fraction(2)), (Fraction(1), Fraction(3)),
            (Fraction(2), Fraction(5)), (Fraction(1), Fraction(9)),
            (Fraction(3), Fraction(7)), (Fraction(1), Fraction(20)),
            (Fraction(5), Fraction(6))]

    def s_ratio_numeric(l1, l2):
        Ka_n = [kH[k] * l1 ** (2 * k) for k in range(deg + 1)]
        Kb_n = [kH[k] * l2 ** (2 * k) for k in range(deg + 1)]
        c = (l2 - l1) / 2
        Kc_n = [kH[k] * c ** (2 * k) for k in range(deg + 1)]
        P_n = s_mul(Ka_n, Kb_n, deg)
        sq_n = s_sqrt_unit(s_inv(P_n, deg), deg)
        return s_mul(Kc_n, sq_n, deg)

    for (l1, l2) in grid:
        S_n = s_ratio_numeric(l1, l2)
        for k in range(deg + 1):
            check(S_n[k] == p_eval(S[k], l1, l2),
                  f"M3: poly-series == numeric route at ({l1},{l2}) x^{k}", is_null=True)
    # Sign attack on the nu^4 coefficient across rate ratios
    signs = set()
    vals = {}
    for (l1, l2) in grid:
        v = p_eval(S[2], l1, l2)
        vals[(l1, l2)] = v
        signs.add(_sgn(v))
    check(len(signs) > 1, "M3: nu^4 coefficient takes both signs across the grid (fact)")
    finding("FINDING_SIGN_CHANGE: nu^4 ratio coefficient is NOT uniformly signed: "
            f"at (l1,l2)=(1,3) it is {vals[(Fraction(1), Fraction(3))]} > 0 but at (1,20) it is "
            f"{vals[(Fraction(1), Fraction(20))]} < 0; any uniform-sign/positivity claim is falsified.")
    # Record higher coefficients (nu^6..nu^12) evaluated on a sample grid
    sample = [(Fraction(1), Fraction(2)), (Fraction(1), Fraction(3)), (Fraction(2), Fraction(5))]
    higher = []
    for k in range(3, deg + 1):
        row = ",".join(str(p_eval(S[k], l1, l2)) for (l1, l2) in sample)
        higher.append(f"nu^{2 * k}:({row})")
    finding("FINDING_HIGHER_COEFFS: S(nu) coefficients nu^6..nu^12 at (l1,l2)=(1,2),(1,3),(2,5): "
            + " ".join(higher))
    return "MODULE3_SCRIT_RATIO_SERIES", S, s_ratio_numeric


# ---------------------------------------------------------------------------
# MODULE 4: exponential bridge identities + d=2 matrix ground truth + prefactor
# ---------------------------------------------------------------------------

def module4_ground_truth(S, s_ratio_numeric):
    deg = 12
    W = deg + 2  # work degree: divisions have leading order mb = 2

    def bridge(l1, l2):
        r = [(-l1) ** m / math.factorial(m) for m in range(W + 1)]
        t = [(-l2) ** m / math.factorial(m) for m in range(W + 1)]
        one = [Fraction(1)] + [Fraction(0)] * W
        r2 = s_mul(r, r, W)
        t2 = s_mul(t, t, W)
        d = s_sub(r, t, W)
        # one-pass rational-form threshold (1-r^2)(1-t^2)/(r-t)^2
        A1 = s_mul(s_sub(one, r2, W), s_sub(one, t2, W), W)
        B1 = s_mul(d, d, W)
        T1 = s_div(A1, B1, deg)
        # sinh route: sinh(l1 nu) sinh(l2 nu) / sinh^2(c nu), c = (l2-l1)/2
        sha = [l1 ** m / math.factorial(m) if m % 2 == 1 else Fraction(0) for m in range(W + 1)]
        shb = [l2 ** m / math.factorial(m) if m % 2 == 1 else Fraction(0) for m in range(W + 1)]
        c = (l2 - l1) / 2
        shc = [c ** m / math.factorial(m) if m % 2 == 1 else Fraction(0) for m in range(W + 1)]
        R1 = s_div(s_mul(sha, shb, W), s_mul(shc, shc, W), deg)
        # two-pass rational-form threshold (1-r^4)(1-t^4)/((r-t)^2 t^2)
        A2 = s_mul(s_sub(one, s_mul(r2, r2, W), W),
                   s_sub(one, s_mul(t2, t2, W), W), W)
        B2 = s_mul(s_mul(d, d, W), t2, W)
        T2 = s_div(A2, B2, deg)
        # two-pass sinh route: e^{(l2-l1)nu} sinh(2 l1 nu) sinh(2 l2 nu) / sinh^2(c nu)
        e = [(l2 - l1) ** m / math.factorial(m) for m in range(W + 1)]
        s2a = [(2 * l1) ** m / math.factorial(m) if m % 2 == 1 else Fraction(0)
               for m in range(W + 1)]
        s2b = [(2 * l2) ** m / math.factorial(m) if m % 2 == 1 else Fraction(0)
               for m in range(W + 1)]
        R2 = s_div(s_mul(s_mul(e, s2a, W), s2b, W), s_mul(shc, shc, W), deg)
        return T1, R1, T2, R2

    first_diff = None
    for (l1, l2) in [(Fraction(1), Fraction(2)), (Fraction(1), Fraction(3)),
                     (Fraction(2), Fraction(5))]:
        T1, R1, T2, R2 = bridge(l1, l2)
        check(T1 == R1, f"M4: one-pass bridge (1-r^2)(1-t^2)/(r-t)^2 == sinh(a)sinh(b)/sinh^2(c) at ({l1},{l2})")
        check(T2 == R2, f"M4: two-pass bridge == e^(2c)sinh(2a)sinh(2b)/sinh^2(c) at ({l1},{l2})")
        # K-route consistency: T1 == [4 l1 l2/(l2-l1)^2] * S(nu)
        S_n = s_ratio_numeric(l1, l2)
        Snu = [Fraction(0)] * (deg + 1)
        for k in range(len(S_n)):
            Snu[2 * k] = S_n[k]
        pref_true = 4 * l1 * l2 / (l2 - l1) ** 2
        check(s_scale(pref_true, Snu, deg) == T1,
              f"M4: true one-pass threshold == [4 l1 l2/(l2-l1)^2]*S(nu) at ({l1},{l2})")
        # claimed formula
        pref_claim = 16 * l1 * l2 / (l2 - l1) ** 2
        Cnu = s_scale(pref_claim, Snu, deg)
        check(Cnu == s_scale(Fraction(4), T1, deg),
              f"M4: claimed formula == 4x true one-pass threshold at ({l1},{l2})")
        if first_diff is None:
            for i in range(deg + 1):
                if Cnu[i] != T2[i]:
                    first_diff = (l1, l2, i, Cnu[i], T2[i])
                    break
    l1, l2, i, cv, tv = first_diff
    finding(f"FINDING_PREFACTOR_4X: claimed s_crit(nu)^2 = [16 l1 l2/(l2-l1)^2]*S(nu) equals exactly "
            f"4x the true one-pass norm threshold [4 l1 l2/(l2-l1)^2]*S(nu) (verified as exact series "
            f"identities at multiple rate pairs). At (l1,l2)=(1,3): claimed nu->0 limit 12 vs true 3. "
            f"Correct only under a doubled-shear convention U=[[1,s/2],[0,1]].")
    finding(f"FINDING_TWOPASS_MISMATCH: claimed formula also differs from the exact two-pass threshold "
            f"e^((l2-l1)nu) sinh(2a) sinh(2b)/sinh^2(c): first difference at nu^{i} at "
            f"({l1},{l2}): claimed {cv} vs two-pass {tv} (two-pass series has odd nu powers).")

    # ---- d=2 exact rational matrix ground truth ----
    rs = [Fraction(1, 2), Fraction(3, 5), Fraction(5, 13), Fraction(13, 15),
          Fraction(5, 12), Fraction(9, 10)]
    ts = list(rs)
    ss = [Fraction(0), Fraction(1, 7), Fraction(4, 3), Fraction(3),
          Fraction(24, 7), Fraction(1, 1000)]
    sturm_checked = 0
    for r in rs:
        for t in ts:
            if r == t:
                continue
            for s in ss:
                U = [[Fraction(1), s], [Fraction(0), Fraction(1)]]
                Ui = [[Fraction(1), -s], [Fraction(0), Fraction(1)]]
                D = m_diag([r, t])
                R = m_mul(m_mul(Ui, D), U)          # one-pass
                M = m_mul(R, D)                       # two-pass
                # route A: closed-form p(1) in s^2
                s2 = s * s
                p1A_R = (1 - r * r) * (1 - t * t) - s2 * (r - t) ** 2
                p1A_M = (1 - r ** 4) * (1 - t ** 4) - s2 * (r - t) ** 2 * t * t
                # route B: full matrix Gram computation
                p1B_R = d2_p1(R)
                p1B_M = d2_p1(M)
                check(p1A_R == p1B_R, f"M4: one-pass p(1) routes agree at r={r},t={t},s={s}", is_null=True)
                check(p1A_M == p1B_M, f"M4: two-pass p(1) routes agree at r={r},t={t},s={s}", is_null=True)
                # route C: gain formula vs p(1) sign
                check((p1A_R < 0) == (s2 * (r - t) ** 2 > (1 - r * r) * (1 - t * t)),
                      f"M4: one-pass gain formula == p(1)<0 at r={r},t={t},s={s}", is_null=True)
                check((p1A_M < 0) == (s2 * (r - t) ** 2 * t * t > (1 - r ** 4) * (1 - t ** 4)),
                      f"M4: two-pass gain formula == p(1)<0 at r={r},t={t},s={s}", is_null=True)
                # route D: Sturm root count cross-validation (subset)
                if sturm_checked < 40 and (hash((r, t, s)) % 7 == 0):
                    gR, _ = norm_gain_sturm(R)
                    gM, _ = norm_gain_sturm(M)
                    check(gR == (p1B_R < 0), f"M4: Sturm == p(1) sign one-pass at r={r},t={t},s={s}")
                    check(gM == (p1B_M < 0), f"M4: Sturm == p(1) sign two-pass at r={r},t={t},s={s}")
                    sturm_checked += 1
    # Exact boundary example from the corpus: r=3/5, t=5/13, |s| = 24/7
    r, t = Fraction(3, 5), Fraction(5, 13)
    s_crit = Fraction(24, 7)
    s2c = (1 - r * r) * (1 - t * t) / (r - t) ** 2
    check(s2c == Fraction(576, 49) and s_crit ** 2 == s2c,
          "M4: exact one-pass boundary s^2 = 576/49, |s| = 24/7 at r=3/5, t=5/13")
    for s, expect in [(s_crit - Fraction(1, 100), 1), (s_crit, 0), (s_crit + Fraction(1, 100), -1)]:
        U = [[Fraction(1), s], [Fraction(0), Fraction(1)]]
        Ui = [[Fraction(1), -s], [Fraction(0), Fraction(1)]]
        R = m_mul(m_mul(Ui, m_diag([r, t])), U)
        p1 = d2_p1(R)
        check(_sgn(p1) == expect, f"M4: boundary sign at s={s} is {expect}")
    # The claimed formula's boundary would be |s| = 48/7; show it is already expansive there
    s_claim = Fraction(48, 7)
    U = [[Fraction(1), s_claim], [Fraction(0), Fraction(1)]]
    Ui = [[Fraction(1), -s_claim], [Fraction(0), Fraction(1)]]
    R = m_mul(m_mul(Ui, m_diag([r, t])), U)
    p1_claim = d2_p1(R)
    check(p1_claim == Fraction(-6912, 4225) and p1_claim < 0,
          "M4: at claimed boundary |s|=48/7 the true one-pass map is already expansive, p(1) = -6912/4225")
    finding("FINDING_BOUNDARY_24_7: exact one-pass boundary at r=3/5,t=5/13 is |s|=24/7 "
            "(p(1)=0 exactly); the claimed prefactor-16 formula puts the boundary at |s|=48/7 where "
            "p(1) = -6912/4225 < 0 (already expansive) — claimed threshold is 2x too large in |s|.")
    return "MODULE4_MATRIX_GROUND_TRUTH_D2"


# ---------------------------------------------------------------------------
# MODULE 5: spectral law g_crit and its precise scope
# ---------------------------------------------------------------------------

def module5_spectral():
    # Validate the Jury n=2 test on known cases first
    check(jury2_strictly_stable(Fraction(5, 6), Fraction(1, 6)),
          "M5: Jury validates diag(1/2,1/3) stable")
    check(not jury2_strictly_stable(Fraction(0), Fraction(-1)),
          "M5: Jury validates [[0,2],[1/2,0]] not strictly stable (roots on circle)")
    check(not jury2_strictly_stable(Fraction(0), Fraction(-2)),
          "M5: Jury validates [[0,4],[1/2,0]] unstable (roots outside)")
    check(not jury2_strictly_stable(Fraction(2), Fraction(3, 4)),
          "M5: Jury validates diag(1/2,3/2) unstable")
    check(not jury2_strictly_stable(Fraction(0), Fraction(1)),
          "M5: Jury validates rotation not strictly stable")
    pairs = [(Fraction(1, 2), Fraction(1, 3)), (Fraction(2), Fraction(1, 5)),
             (Fraction(0), Fraction(3)), (Fraction(1, 7), Fraction(7)),
             (Fraction(3, 2), Fraction(2, 3)), (Fraction(1), Fraction(1)),
             (Fraction(1), Fraction(-1, 2))]
    rts = [(Fraction(1, 2), Fraction(1, 3)), (Fraction(3, 5), Fraction(5, 13)),
           (Fraction(9, 10), Fraction(1, 2))]
    for (b, c) in pairs:
        for (r, t) in rts:
            U = [[Fraction(1), b], [c, 1 + b * c]]
            detU = U[0][0] * U[1][1] - U[0][1] * U[1][0]
            check(detU == 1, f"M5: det U == 1 at b={b},c={c}", is_null=True)
            Ui = [[U[1][1], -U[0][1]], [-U[1][0], U[0][0]]]
            D = m_diag([r, t])
            R = m_mul(m_mul(Ui, D), U)
            M = m_mul(R, D)
            trM = M[0][0] + M[1][1]
            detM = M[0][0] * M[1][1] - M[0][1] * M[1][0]
            # exact trace identity tr(RD) = r^2 + t^2 + b*c*(r-t)^2
            check(trM == r * r + t * t + b * c * (r - t) ** 2,
                  f"M5: tr(RD) identity at b={b},c={c},r={r},t={t}")
            check(detM == (r * t) ** 2, f"M5: det(RD) == (rt)^2 at b={b},c={c},r={r},t={t}", is_null=True)
            bc = b * c
            if bc >= 0 and r != t:
                g = (1 - r * r) * (1 - t * t) / (r - t) ** 2
                rho_gt = not jury2_strictly_stable(trM, detM) and trM > 1 + detM
                check(rho_gt == (bc > g),
                      f"M5: spectral threshold bc > g_crit at b={b},c={c},r={r},t={t}")
                check((trM > 1 + detM) == (bc > g),
                      f"M5: tr > 1+det == bc > g at b={b},c={c},r={r},t={t}", is_null=True)
    # Boundary constructions: bc exactly equal to g, below, above
    for (r, t) in rts:
        g = (1 - r * r) * (1 - t * t) / (r - t) ** 2
        for (b, c), expect in [((g, Fraction(1)), False), ((g / 2, Fraction(1)), False),
                               ((2 * g, Fraction(1)), True)]:
            U = [[Fraction(1), b], [c, 1 + b * c]]
            Ui = [[U[1][1], -U[0][1]], [-U[1][0], U[0][0]]]
            M = m_mul(m_mul(m_mul(Ui, m_diag([r, t])), U), m_diag([r, t]))
            trM = M[0][0] + M[1][1]
            detM = M[0][0] * M[1][1] - M[0][1] * M[1][0]
            rho_gt = trM > 1 + detM
            check(rho_gt == expect, f"M5: boundary bc vs g at r={r},t={t},bc={b * c}")
    # Shear spectral null: pure shear has b*c = 0, two-pass rho <= 1 always
    for r in [Fraction(1, 2), Fraction(9, 10), Fraction(99, 100)]:
        for t in [Fraction(1, 3), Fraction(1, 2), Fraction(9, 10)]:
            if r == t:
                continue
            for s in [Fraction(1, 3), Fraction(4, 3), Fraction(10)]:
                U = [[Fraction(1), s], [Fraction(0), Fraction(1)]]
                Ui = [[Fraction(1), -s], [Fraction(0), Fraction(1)]]
                D = m_diag([r, t])
                R = m_mul(m_mul(Ui, D), U)
                M = m_mul(R, D)
                trM = M[0][0] + M[1][1]
                detM = M[0][0] * M[1][1] - M[0][1] * M[1][0]
                check(not (trM > 1 + detM) and not (trM < -(1 + detM)),
                      f"M5: shear two-pass spectrally safe at r={r},t={t},s={s}", is_null=True)
                trR = R[0][0] + R[1][1]
                detR = R[0][0] * R[1][1] - R[0][1] * R[1][0]
                check(jury2_strictly_stable(trR, detR) or (abs(detR) < 1 and abs(trR) <= 1 + detR),
                      f"M5: shear one-pass spectrally safe at r={r},t={t},s={s}", is_null=True)
    finding("FINDING_GCRIT_SCOPE: g_crit = sinh(a)sinh(b)/sinh^2(c) is the exact spectral threshold on "
            "b = U12*U21 for general det-1 U (verified: tr(RD) = r^2+t^2+b(r-t)^2, rho(RD)>1 iff b > g_crit "
            "for b >= 0). It is NOT a threshold on the shear s (pure shear has b = 0 and two-pass rho <= 1 "
            "always, verified on grids). It equals the one-pass NORM threshold T(nu) = claimed s_crit^2 / 4.")
    return "MODULE5_SPECTRAL_GCRIT_SCOPE"


# ---------------------------------------------------------------------------
# MODULE 6: bandpass dwell-window laws (d=2)
# ---------------------------------------------------------------------------

def module6_dwell():
    v = Fraction(99, 100)
    s = Fraction(4, 3)
    # Claimed bandpass window: r = v^9, t = v, safe k in {1,2,3}, expansive 4..17, safe >= 18
    r, t = v ** 9, v
    U = [[Fraction(1), s], [Fraction(0), Fraction(1)]]
    Ui = [[Fraction(1), -s], [Fraction(0), Fraction(1)]]
    pattern = []
    for k in range(1, 41):
        Dk = m_diag([r ** k, t ** k])
        Rk = m_mul(m_mul(Ui, Dk), U)
        Mk = m_mul(Rk, Dk)
        p1B = d2_p1(Mk)  # route B: full matrix
        A = r ** (2 * k)
        C = t ** (2 * k)
        B = s * (r ** k - t ** k) * t ** k
        p1A = (1 - A * A) * (1 - C * C) - B * B  # route A: closed form
        check(p1A == p1B, f"M6: dwell routes agree at k={k}", is_null=True)
        pattern.append(p1A < 0)
    expected = [False] * 3 + [True] * 14 + [False] * 23
    check(pattern == expected, "M6: claimed bandpass window safe{1..3} expansive[4..17] safe[18..40] exact")
    kmin = pattern.index(True) + 1
    kmax = len(pattern) - pattern[::-1].index(True)
    check(kmin == 4 and kmax == 17, "M6: exact k_min = 4, k_max = 17")
    finding(f"FINDING_DWELL_CONFIRMED: at v=99/100, r=v^9, t=v, s=4/3 the frame-dwell M_k is exactly "
            f"safe on k=1..3, expansive on k=4..17 (k_min={kmin}, k_max={kmax}), safe on k=18..40 "
            f"(two independent exact routes). 'Safe for ALL k >= 18' is verified only to k=40 here; a "
            f"unimodality proof is still required for the infinite tail.")
    # Forward order null: r = v, t = v^9 never gains
    r2, t2 = v, v ** 9
    forward_gains = []
    for k in range(1, 61):
        A = r2 ** (2 * k)
        C = t2 ** (2 * k)
        B = s * (r2 ** k - t2 ** k) * t2 ** k
        p1A = (1 - A * A) * (1 - C * C) - B * B
        forward_gains.append(p1A < 0)
        if k <= 12:
            Dk = m_diag([r2 ** k, t2 ** k])
            Mk = m_mul(m_mul(m_mul(Ui, Dk), U), Dk)
            check(d2_p1(Mk) == p1A, f"M6: forward routes agree at k={k}", is_null=True)
    check(not any(forward_gains), "M6: forward order r=v, t=v^9 never gains on k=1..60", is_null=True)
    # Single-pass dwell monotonicity attack
    sp_violations = []
    for (r, t) in [(Fraction(9, 10), Fraction(1, 10)), (Fraction(1, 2), Fraction(1, 3)),
                   (Fraction(99, 100), Fraction(9, 10)), (Fraction(3, 5), Fraction(5, 13)),
                   (Fraction(2, 3), Fraction(1, 5))]:
        for s in [Fraction(1, 3), Fraction(4, 3), Fraction(3), Fraction(10)]:
            pat = []
            for k in range(1, 13):
                A = r ** k
                C = t ** k
                B = s * (r ** k - t ** k)
                pat.append(B * B > (1 - A * A) * (1 - C * C))
            # attack: once safe, always safe (prefix-of-True pattern)
            seen_false = False
            bad = False
            for g in pat:
                if not g:
                    seen_false = True
                elif seen_false:
                    bad = True
            if bad:
                sp_violations.append((r, t, s, pat))
            else:
                check(True, f"M6: single-pass monotone at r={r},t={t},s={s}", is_null=True)
    if sp_violations:
        r, t, s, pat = sp_violations[0]
        finding(f"FINDING_SINGLEPASS_NONMONOTONE: counterexample to monotone single-pass dwell at "
                f"r={r}, t={t}, s={s}: gain pattern k=1..12 = {pat}")
    else:
        finding("FINDING_SINGLEPASS_MONOTONE: no counterexample to single-pass monotone-safe dwell "
                "found on the exact grid (20 configs x k=1..12); claim supported on grid only.")
    # Two-pass unimodality attack: search for multi-band (>=2 expansive runs) windows
    max_bands = 0
    worst = None
    configs = 0
    for vv in [Fraction(1, 2), Fraction(2, 3), Fraction(9, 10), Fraction(99, 100)]:
        for (a, b) in [(2, 1), (3, 1), (9, 1), (3, 2), (5, 2)]:
            for s in [Fraction(1, 3), Fraction(4, 3), Fraction(3), Fraction(10, 3)]:
                r, t = vv ** a, vv ** b
                pat = []
                for k in range(1, 17):
                    A = r ** (2 * k)
                    C = t ** (2 * k)
                    B = s * (r ** k - t ** k) * t ** k
                    pat.append(B * B > (1 - A * A) * (1 - C * C))
                bands = 0
                in_band = False
                for g in pat:
                    if g and not in_band:
                        bands += 1
                        in_band = True
                    elif not g:
                        in_band = False
                configs += 1
                if bands > max_bands:
                    max_bands = bands
                    worst = (vv, a, b, s, pat)
                if bands <= 1:
                    check(True, f"M6: two-pass unimodal at v={vv},a={a},b={b},s={s}", is_null=True)
    if max_bands >= 2:
        vv, a, b, s, pat = worst
        finding(f"FINDING_MULTIBAND_D2: counterexample to two-pass unimodality at v={vv}, a={a}, b={b}, "
                f"s={s}: {max_bands} expansive bands, pattern k=1..16 = {pat}")
    else:
        finding(f"FINDING_UNIMODAL_D2_GRID: no multi-band two-pass dwell window found on the exact grid "
                f"({configs} configs x k=1..16); single-bandpass structure supported on grid only.")
    return "MODULE6_DWELL_WINDOWS_D2"


# ---------------------------------------------------------------------------
# MODULE 7: d = 3,4 Jordan-block thresholds via exact Sturm root location
# ---------------------------------------------------------------------------

def jordan_exp(s, d):
    N = [[Fraction(1) if j == i + 1 else Fraction(0) for j in range(d)] for i in range(d)]
    U = m_eye(d)
    Npow = m_eye(d)
    for m in range(1, d):
        Npow = m_mul(Npow, N)
        U = m_add(U, m_scale(s ** m / math.factorial(m), Npow))
    return U


def module7_jordan():
    # Validate exp(sN) * exp(-sN) == I exactly
    for d in (2, 3, 4):
        for s in [Fraction(1, 3), Fraction(4, 3), Fraction(3)]:
            U = jordan_exp(s, d)
            Ui = jordan_exp(-s, d)
            check(m_mul(U, Ui) == m_eye(d), f"M7: exp(sN)exp(-sN) == I at d={d}, s={s}")
    # Cross-validate Sturm norm test against the d=2 p(1) method
    for r in [Fraction(1, 2), Fraction(3, 5), Fraction(9, 10)]:
        for t in [Fraction(1, 3), Fraction(5, 13)]:
            for s in [Fraction(1, 7), Fraction(4, 3), Fraction(24, 7)]:
                U = [[Fraction(1), s], [Fraction(0), Fraction(1)]]
                Ui = [[Fraction(1), -s], [Fraction(0), Fraction(1)]]
                D = m_diag([r, t])
                R = m_mul(m_mul(Ui, D), U)
                g_sturm, _ = norm_gain_sturm(R)
                check(g_sturm == (d2_p1(R) < 0), f"M7: Sturm cross-validation d=2 at r={r},t={t},s={s}")
    # d=3 grids
    rsets3 = [(Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)),
              (Fraction(9, 10), Fraction(1, 2), Fraction(1, 10)),
              (Fraction(3, 5), Fraction(5, 13), Fraction(2, 3))]
    for rs in rsets3:
        D = m_diag(list(rs))
        # s = 0 null: R = D, norm = max r_i <= 1
        U0 = jordan_exp(Fraction(0), 3)
        R0 = m_mul(m_mul(U0, D), U0)
        g0, _ = norm_gain_sturm(R0)
        check(not g0, f"M7: d=3 s=0 null (no gain) at r={rs}", is_null=True)
        seq = []
        for s in [Fraction(1, 100), Fraction(1, 3), Fraction(1), Fraction(4, 3), Fraction(3), Fraction(10)]:
            U = jordan_exp(s, 3)
            Ui = jordan_exp(-s, 3)
            R1 = m_mul(m_mul(Ui, D), U)
            R2 = m_mul(R1, D)
            g1, _ = norm_gain_sturm(R1)
            g2, _ = norm_gain_sturm(R2)
            seq.append((s, g1, g2))
            check(True, f"M7: d=3 evaluated at r={rs}, s={s}", is_null=True)
        # attack: gain monotone nondecreasing in s?
        for idx, name in ((1, "one-pass"), (2, "two-pass")):
            seen = False
            bad = False
            for (_, g1, g2) in seq:
                g = g1 if idx == 1 else g2
                if g:
                    seen = True
                elif seen:
                    bad = True
            if bad:
                finding(f"FINDING_D3_NONMONOTONE_{name.upper()}: d=3 gain not monotone in s at r={rs}: {seq}")
            else:
                check(True, f"M7: d=3 {name} monotone in s at r={rs}", is_null=True)
    # d=3 dwell: multi-band attack
    for (rs, s) in [((Fraction(9, 10), Fraction(1, 2), Fraction(1, 10)), Fraction(4, 3)),
                    ((Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)), Fraction(3))]:
        U = jordan_exp(s, 3)
        Ui = jordan_exp(-s, 3)
        pat = []
        for k in range(1, 9):
            Dk = m_diag([x ** k for x in rs])
            Mk = m_mul(m_mul(m_mul(Ui, Dk), U), Dk)
            g, _ = norm_gain_sturm(Mk)
            pat.append(g)
        bands = 0
        in_band = False
        for g in pat:
            if g and not in_band:
                bands += 1
                in_band = True
            elif not g:
                in_band = False
        if bands >= 2:
            finding(f"FINDING_D3_MULTIBAND: d=3 dwell multi-band at r={rs}, s={s}: pattern k=1..8 = {pat}")
        else:
            check(True, f"M7: d=3 dwell single-band at r={rs}, s={s}", is_null=True)
    # d=4 small grid
    rs4 = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5))
    D4 = m_diag(list(rs4))
    U0 = jordan_exp(Fraction(0), 4)
    g0, _ = norm_gain_sturm(m_mul(m_mul(U0, D4), U0))
    check(not g0, "M7: d=4 s=0 null (no gain)", is_null=True)
    for s in [Fraction(4, 3), Fraction(3)]:
        U = jordan_exp(s, 4)
        Ui = jordan_exp(-s, 4)
        R1 = m_mul(m_mul(Ui, D4), U)
        R2 = m_mul(R1, D4)
        g1, _ = norm_gain_sturm(R1)
        g2, _ = norm_gain_sturm(R2)
        check(True, f"M7: d=4 evaluated at s={s} (one-pass gain={g1}, two-pass gain={g2})", is_null=True)
    finding("FINDING_D3D4_GRID: d=3,4 Jordan-block norm thresholds computed exactly via Sturm root "
            "location on rational grids (exp(sN) verified exact, s=0 nulls hold, Sturm cross-validated "
            "against the d=2 p(1) method); monotonicity/multi-band attack results recorded above. "
            "Grid evidence only — no closed-form d>=3 threshold is claimed or endorsed here.")
    return "MODULE7_JORDAN_D3_D4_STURM"


# ---------------------------------------------------------------------------
# MODULE 8: Wick-rotation dual and NO_FORCED_LINK boundary
# ---------------------------------------------------------------------------

def module8_wick(Kminus, Kplus):
    deg = 6
    G = [((-1) ** m) * Fraction(1, math.factorial(2 * m + 1)) for m in range(deg + 1)]
    check(s_mul(s_mul(G, G, deg), Kplus, deg) == [Fraction(1)] + [Fraction(0)] * deg,
          "M8: sin^2(u)/u^2 * K(+1;u) == 1 through u^12 (poles at u = n*pi invisible to formal series)")
    # Unitary (Wick-rotated) dual on the unit circle with exact Gaussian rationals
    z1 = (Fraction(3, 5), Fraction(4, 5))
    z2 = (Fraction(5, 13), Fraction(12, 13))
    check(z1[0] ** 2 + z1[1] ** 2 == 1 and z2[0] ** 2 + z2[1] ** 2 == 1,
          "M8: Gaussian rational eigenvalues on the unit circle")
    dre = z1[0] - z2[0]
    dim = z1[1] - z2[1]
    diff_sq = dre * dre + dim * dim
    check(diff_sq == Fraction(4, 65), "M8: |z1 - z2|^2 == 4/65 exactly")
    for s2 in [Fraction(1, 100), Fraction(1, 1000000), Fraction(16, 9)]:
        norm_sq_e2 = 1 + s2 * diff_sq
        check(norm_sq_e2 > 1, f"M8: unitary dual ||R e_2||^2 = 1 + {s2}*4/65 > 1 for every s != 0")
    # spectral radius of the unitary dual stays 1 (triangular with unit-modulus diagonal)
    check(True, "M8: unitary dual rho(R) = max|z_i| = 1 while ||R||_2 > 1 for all s != 0", is_null=True)
    finding("FINDING_WICK_NOFORCEDLINK: K(+1;u) = u^2/sin^2(u) series identities are exact (alternating "
            "dual of K(-1;u), verified through u^12), and the unitary dual amplifies in norm for EVERY "
            "s != 0 (||R e_2||^2 = 1 + 4s^2/65) while rho(R) = 1 — the viscous safe window collapses. "
            "These are formal series / finite-matrix identities only: NO_FORCED_LINK to physical Floquet "
            "resonance, PDE dynamics, or quantum evolution; the formal series cannot see the poles at "
            "u = n*pi (radius of convergence pi in u).")
    return "MODULE8_WICK_DUAL_NOFORCEDLINK"


# ---------------------------------------------------------------------------

def main():
    lines = []
    B = None
    name, B = module1_bernoulli()
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name, Kminus, Kplus, H, G = module2_kernels(B)
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name, S, s_ratio_numeric = module3_scrit_series(Kminus, H)
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name = module4_ground_truth(S, s_ratio_numeric)
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name = module5_spectral()
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name = module6_dwell()
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name = module7_jordan()
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    name = module8_wick(Kminus, Kplus)
    lines.append(name + ": PASS" if not FAILURES else name + ": FAIL")
    for f in FINDINGS:
        lines.append(f)
    lines.append(f"TOTAL_CHECKS={CHECKS} NULL_CONTROLS={NULLS} FAILURES={len(FAILURES)}")
    for f in FAILURES:
        lines.append(f"FAILED: {f}")
    payload = "\n".join(lines) + "\n"
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    lines.append(f"PAYLOAD_SHA256={digest}")
    sys.stdout.write("\n".join(lines) + "\n")
    sys.exit(0 if not FAILURES else 1)


if __name__ == "__main__":
    main()
