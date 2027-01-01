#!/usr/bin/env python3
"""Equant / epicycle phase-warp operator, exact through O(e^3).

Bare model (deferent radius 1, perihelion at angle 0).
Earth (observer) at +d, equant at -q, planet on the unit circle:
    sin(phi - M) = q sin M
    nu = arg(e^{i phi} - d)
with the one-parameter split that pins the first harmonic,
    d + q = 2e,  d = alpha * e,  q = (2 - alpha) * e.

Power series in e use exact Fraction coefficients. Harmonic polynomials in
alpha are exact. Transcendental checks (Kepler's equation, max longitude
error) use Decimal / float and are labelled as such.
"""

from __future__ import annotations

import math
from fractions import Fraction
from decimal import Decimal, getcontext, localcontext

MAXP = 3  # keep e^0 .. e^3


def trim(poly):
    p = list(poly)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p) if p else (Fraction(0),)


def K(x):
    return (Fraction(x),)


def padd(a, b):
    if not a:
        return trim(b)
    if not b:
        return trim(a)
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return trim(out)


def pscale(a, s):
    s = Fraction(s)
    return trim(Fraction(s) * c for c in a) if False else trim(s * c for c in a)


def pmul(a, b):
    if not a or not b:
        return (Fraction(0),)
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def peval(poly, alpha):
    acc = Fraction(0)
    pwr = Fraction(1)
    for c in poly:
        acc += c * pwr
        pwr *= alpha
    return acc


def poly_str(poly):
    parts = []
    for i, c in enumerate(poly):
        if c == 0:
            continue
        cs = str(c)
        if i == 0:
            parts.append(cs)
        elif i == 1:
            parts.append(cs if cs != "1" else "alpha")
            if cs == "1":
                continue
            if cs == "-1":
                parts[-1] = "-alpha"
                continue
            parts[-1] = f"({cs})*alpha"
        else:
            if cs == "1":
                parts.append(f"alpha^{i}")
            elif cs == "-1":
                parts.append(f"-alpha^{i}")
            else:
                parts.append(f"({cs})*alpha^{i}")
    return " + ".join(parts).replace("+ -", "- ") if parts else "0"


# Trig series at a fixed power of e: map (harmonic, 's'|'c') -> poly in alpha.
# h == 0 stores only cosine (the constant term).


def t_add_term(dst, h, kind, poly):
    poly = trim(poly)
    if all(c == 0 for c in poly):
        return
    if h < 0:
        if kind == "s":
            poly = pscale(poly, -1)
        h = -h
    if h == 0 and kind == "s":
        return
    key = (h, kind)
    dst[key] = padd(dst.get(key, ()), poly)


def tadd(a, b):
    out = dict(a)
    for k, p in b.items():
        out[k] = padd(out.get(k, ()), p)
    return {k: v for k, v in out.items() if any(c != 0 for c in v)}


def tscale(a, s):
    if not isinstance(s, tuple):
        s = K(s)
    return {k: pmul(p, s) for k, p in a.items() if any(c != 0 for c in pmul(p, s))}


def tmul(a, b):
    out = {}
    half = K(Fraction(1, 2))
    nhalf = K(Fraction(-1, 2))
    for (h1, k1), p1 in a.items():
        for (h2, k2), p2 in b.items():
            prod = pmul(p1, p2)
            if k1 == "s" and k2 == "s":
                t_add_term(out, h1 - h2, "c", pmul(prod, half))
                t_add_term(out, h1 + h2, "c", pmul(prod, nhalf))
            elif k1 == "c" and k2 == "c":
                t_add_term(out, h1 - h2, "c", pmul(prod, half))
                t_add_term(out, h1 + h2, "c", pmul(prod, half))
            elif k1 == "s" and k2 == "c":
                t_add_term(out, h1 + h2, "s", pmul(prod, half))
                t_add_term(out, h1 - h2, "s", pmul(prod, half))
            else:
                t_add_term(out, h2 + h1, "s", pmul(prod, half))
                t_add_term(out, h2 - h1, "s", pmul(prod, half))
    return out


def s_zero():
    return [{} for _ in range(MAXP + 1)]


def s_add(a, b):
    return [tadd(a[i], b[i]) for i in range(MAXP + 1)]


def s_mul(a, b):
    out = s_zero()
    for i in range(MAXP + 1):
        if not a[i]:
            continue
        for j in range(MAXP + 1 - i):
            if not b[j]:
                continue
            out[i + j] = tadd(out[i + j], tmul(a[i], b[j]))
    return out


def s_scale(a, s):
    return [tscale(t, s) for t in a]


def s_shift(trig, power):
    """Multiply by e^power: trig is a single-power trig dict placed at `power`."""
    out = s_zero()
    if 0 <= power <= MAXP:
        out[power] = dict(trig)
    return out


def const_series(poly):
    return s_shift({(0, "c"): trim(poly)}, 0)


def mon_sin(h, poly, power):
    return s_shift({(h, "s"): trim(poly)}, power)


def s_pow(a, n):
    out = const_series(K(1))
    for _ in range(n):
        out = s_mul(out, a)
    return out


def sin_of(u):
    """sin(u) through O(e^3). Requires u = O(e) (no e^0 term)."""
    # sin u = u - u^3/6 + O(u^5)
    u3 = s_pow(u, 3)
    return s_add(u, s_scale(u3, Fraction(-1, 6)))


def cos_of(u):
    """cos(u) through O(e^3). Requires u = O(e)."""
    # cos u = 1 - u^2/2 + O(u^4)
    u2 = s_pow(u, 2)
    return s_add(const_series(K(1)), s_scale(u2, Fraction(-1, 2)))


def sin_cos_harm(h):
    """sin(h M), cos(h M) as O(1) series."""
    return (
        s_shift({(h, "s"): K(1)}, 0),
        s_shift({(h, "c"): K(1)}, 0),
    )


def angle_shift(h, sigma):
    """sin(h M + h*sigma), cos(h M + h*sigma) with sigma = O(e)."""
    u = s_scale(sigma, h)
    su, cu = sin_of(u), cos_of(u)
    sh, ch = sin_cos_harm(h)
    # sin(hM+u) = sin(hM) cos u + cos(hM) sin u
    sin_h = s_add(s_mul(sh, cu), s_mul(ch, su))
    cos_h = s_add(s_mul(ch, cu), s_scale(s_mul(sh, su), -1))
    return sin_h, cos_h


def collect(series):
    """Return list (power -> sorted list of (harm, kind, poly))."""
    rows = []
    for p, trig in enumerate(series):
        items = []
        for (h, k), poly in sorted(trig.items()):
            if any(c != 0 for c in poly):
                items.append((h, k, poly))
        rows.append(items)
    return rows


def show(title, series):
    print(f"\n{title}")
    for p, items in enumerate(collect(series)):
        if not items:
            continue
        for h, k, poly in items:
            basis = "1" if h == 0 else ("sin(%d M)" % h if k == "s" else "cos(%d M)" % h)
            print(f"  e^{p} {basis:12s}  {poly_str(poly)}")


def assert_coeff(series, power, harm, kind, expected_poly, label):
    got = series[power].get((harm, kind), (Fraction(0),))
    exp = trim(expected_poly)
    if got != exp:
        raise SystemExit(f"FAIL {label}: got {poly_str(got)} expected {poly_str(exp)}")
    print(f"  OK {label}: {poly_str(got)}")


# ---------------------------------------------------------------------------
# Closed operators
# ---------------------------------------------------------------------------

def sigma_from_q(q_coeff_poly):
    """sigma = arcsin(q sin M), q = e * q_coeff(alpha), through O(e^3)."""
    q = s_shift({(0, "c"): trim(q_coeff_poly)}, 1)
    sinM, _ = sin_cos_harm(1)
    u = s_mul(q, sinM)
    u3 = s_pow(u, 3)
    return s_add(u, s_scale(u3, Fraction(1, 6)))


def nu_minus_M_equant(alpha_d, alpha_q):
    """nu - M for earth offset d = e*alpha_d(alpha), equant offset q = e*alpha_q."""
    sigma = sigma_from_q(alpha_q)
    d = s_shift({(0, "c"): trim(alpha_d)}, 1)
    acc = sigma
    # nu = phi + sum_{k>=1} (d^k / k) sin(k phi), phi = M + sigma
    dpow = const_series(K(1))
    for k in range(1, MAXP + 1):
        dpow = s_mul(dpow, d)
        sin_k, _ = angle_shift(k, sigma)
        acc = s_add(acc, s_scale(s_mul(dpow, sin_k), Fraction(1, k)))
    return acc


def kepler_nu_minus_M():
    """True anomaly minus mean anomaly, ellipse a=1, area law, through O(e^3)."""
    # delta = E - M = e sin(M + delta), iterated order-by-order
    delta = s_zero()
    sinM, cosM = sin_cos_harm(1)
    e = s_shift({(0, "c"): K(1)}, 1)
    for _ in range(MAXP + 2):
        # sin(M+delta) = sin M cos delta + cos M sin delta
        sd, cd = sin_of(delta), cos_of(delta)
        sin_E = s_add(s_mul(sinM, cd), s_mul(cosM, sd))
        delta = s_mul(e, sin_E)
    # E = M + delta
    # sin nu = sqrt(1-e^2) sin E / (1 - e cos E)
    # cos nu = (cos E - e) / (1 - e cos E)
    sqrt_series = s_add(const_series(K(1)), s_shift({(0, "c"): K(Fraction(-1, 2))}, 2))
    # cos E, sin E
    sd, cd = sin_of(delta), cos_of(delta)
    sinE = s_add(s_mul(sinM, cd), s_mul(cosM, sd))
    cosE = s_add(s_mul(cosM, cd), s_scale(s_mul(sinM, sd), -1))
    # 1 / (1 - e cos E) = sum (e cos E)^n
    ecos = s_mul(e, cosE)
    inv = const_series(K(1))
    term = const_series(K(1))
    for _k in range(1, MAXP + 1):
        term = s_mul(term, ecos)
        inv = s_add(inv, term)
    sin_nu = s_mul(s_mul(sqrt_series, sinE), inv)
    cos_nu = s_mul(s_add(cosE, s_scale(e, -1)), inv)
    # sin(nu - M) = sin nu cos M - cos nu sin M
    s_diff = s_add(s_mul(sin_nu, cosM), s_scale(s_mul(cos_nu, sinM), -1))
    # eta = arcsin(s_diff) = s + s^3/6 through O(e^3)
    return s_add(s_diff, s_scale(s_pow(s_diff, 3), Fraction(1, 6)))


def elliptic_equant_nu_minus_M():
    """Uniform angle M at the empty focus, planet on the ellipse, angle at the sun.

    r_F = (1-e^2)/(1 - e cos M), sun at +e, empty focus at -e.
    """
    sinM, cosM = sin_cos_harm(1)
    e = s_shift({(0, "c"): K(1)}, 1)
    # r = (1-e^2) * sum_{n=0}^{3} (e cos M)^n
    one_m_e2 = s_add(const_series(K(1)), s_shift({(0, "c"): K(-1)}, 2))
    ecos = s_mul(e, cosM)
    geom = const_series(K(1))
    term = const_series(K(1))
    for _n in range(1, MAXP + 1):
        term = s_mul(term, ecos)
        geom = s_add(geom, term)
    r = s_mul(one_m_e2, geom)
    # S = vy cos M - vx sin M, C = vx cos M + vy sin M
    # vx = r cos M - 2e, vy = r sin M
    two_e = s_scale(e, 2)
    vx = s_add(s_mul(r, cosM), s_scale(two_e, -1))
    vy = s_mul(r, sinM)
    S = s_add(s_mul(vy, cosM), s_scale(s_mul(vx, sinM), -1))
    C = s_add(s_mul(vx, cosM), s_mul(vy, sinM))
    # eta = atan(S/C) = u - u^3/3, u = S/C, C = 1 + O(e)
    # 1/C = sum (-1)^n (C-1)^n
    Cm1 = s_add(C, const_series(K(-1)))
    inv = const_series(K(1))
    term = const_series(K(1))
    for n in range(1, MAXP + 1):
        term = s_mul(term, s_scale(Cm1, -1))
        inv = s_add(inv, term)
    u = s_mul(S, inv)
    return s_add(u, s_scale(s_pow(u, 3), Fraction(-1, 3)))


def empty_focus_angle_minus_M():
    """True Keplerian motion: angle at the empty focus, minus mean anomaly.

    Exact: sin eta = sqrt(1-e^2) sin E / (1 + e cos E)
           cos eta = (cos E + e) / (1 + e cos E)
    """
    delta_box = {}
    # reuse Kepler E = M + delta by calling the same iteration inline
    delta = s_zero()
    sinM, cosM = sin_cos_harm(1)
    e = s_shift({(0, "c"): K(1)}, 1)
    for _ in range(MAXP + 2):
        sd, cd = sin_of(delta), cos_of(delta)
        sin_E = s_add(s_mul(sinM, cd), s_mul(cosM, sd))
        delta = s_mul(e, sin_E)
    sd, cd = sin_of(delta), cos_of(delta)
    sinE = s_add(s_mul(sinM, cd), s_mul(cosM, sd))
    cosE = s_add(s_mul(cosM, cd), s_scale(s_mul(sinM, sd), -1))
    sqrt_series = s_add(const_series(K(1)), s_shift({(0, "c"): K(Fraction(-1, 2))}, 2))
    ecos = s_mul(e, cosE)
    # 1/(1 + e cos E)
    inv = const_series(K(1))
    term = const_series(K(1))
    for _n in range(1, MAXP + 1):
        term = s_mul(term, s_scale(ecos, -1))
        inv = s_add(inv, term)
    sin_eta = s_mul(s_mul(sqrt_series, sinE), inv)
    cos_eta = s_mul(s_add(cosE, e), inv)
    s_diff = s_add(s_mul(sin_eta, cosM), s_scale(s_mul(cos_eta, sinM), -1))
    return s_add(s_diff, s_scale(s_pow(s_diff, 3), Fraction(1, 6)))


# ---------------------------------------------------------------------------
# High-precision transcendental audit
# ---------------------------------------------------------------------------

def dec_pi(prec):
    getcontext().prec = prec
    def atan(x):
        x = Decimal(x)
        term = x
        s = x
        x2 = x * x
        n = 1
        while True:
            term *= -x2
            n += 2
            old = s
            s += term / n
            if s == old:
                break
        return s
    # Machin
    return 16 * atan(Decimal(1) / 5) - 4 * atan(Decimal(1) / 239)


def dec_sin_cos(x, pi):
    # reduce to [-pi, pi]
    two_pi = 2 * pi
    y = x % two_pi
    if y > pi:
        y -= two_pi
    # Taylor
    term = y
    s = y
    k = 1
    y2 = y * y
    while True:
        term *= -y2 / (Decimal(2 * k) * Decimal(2 * k + 1))
        old = s
        s += term
        k += 1
        if s == old:
            break
    # cos from sin(pi/2 - y) is extra work; companion Taylor
    term = Decimal(1)
    c = Decimal(1)
    k = 1
    while True:
        term *= -y2 / (Decimal(2 * k - 1) * Decimal(2 * k))
        old = c
        c += term
        k += 1
        if c == old:
            break
    return s, c


def kepler_nu_float(M, e):
    E = M
    for _ in range(25):
        f = E - e * math.sin(E) - M
        E -= f / (1.0 - e * math.cos(E))
    return math.atan2(math.sqrt(1.0 - e * e) * math.sin(E), math.cos(E) - e)


def equant_nu_float(M, e, alpha):
    d = alpha * e
    q = (2.0 - alpha) * e
    phi = M + math.asin(max(-1.0, min(1.0, q * math.sin(M))))
    return math.atan2(math.sin(phi), math.cos(phi) - d)


def elliptic_equant_nu_float(M, e):
    r = (1.0 - e * e) / (1.0 - e * math.cos(M))
    return math.atan2(r * math.sin(M), r * math.cos(M) - 2.0 * e)


def fourier_sin(fn, N):
    """Return dict k -> coefficient of sin(k M) in (fn(M)-M), k=1,2,3. float."""
    acc = {1: 0.0, 2: 0.0, 3: 0.0}
    for i in range(N):
        M = 2.0 * math.pi * i / N
        d = fn(M) - M
        while d > math.pi:
            d -= 2.0 * math.pi
        while d < -math.pi:
            d += 2.0 * math.pi
        for k in acc:
            acc[k] += d * math.sin(k * M)
    return {k: 2.0 * s / N for k, s in acc.items()}


def max_abs_diff(fn_a, fn_b, N=720):
    m = 0.0
    for i in range(N):
        M = 2.0 * math.pi * (i + 0.5) / N
        d = abs(fn_a(M) - fn_b(M))
        d = min(d, 2 * math.pi - d)
        if d > m:
            m = d
    return m


def arcmin(rad):
    return rad * (180.0 / math.pi) * 60.0


def atan2_dec(y, x, sin_cos, pi):
    """atan2 for Decimal, using Newton on sin/cos in the right quadrant."""
    if x == 0 and y == 0:
        return Decimal(0)
    # Reduce to atan of a small ratio plus an offset.
    ax, ay = abs(x), abs(y)
    if ax >= ay:
        a = atan_ratio(ay / ax if ax != 0 else Decimal(0), sin_cos)
        if x >= 0 and y >= 0:
            return a
        if x >= 0 and y < 0:
            return -a
        if x < 0 and y >= 0:
            return pi - a
        return -pi + a
    a = atan_ratio(ax / ay, sin_cos)
    # atan(y/x) = sign(y)*pi/2 - atan(x/y) in the appropriate sense
    if x >= 0 and y >= 0:
        return pi / 2 - a
    if x >= 0 and y < 0:
        return -pi / 2 + a
    if x < 0 and y >= 0:
        return pi / 2 + a
    return -pi / 2 - a


def atan_ratio(z, sin_cos):
    """atan(z) for z in [0, 1]."""
    z = Decimal(z)
    # Newton on tan: solve sin y - z cos y = 0
    y = z / (1 + z * z).sqrt()  # rough, actually sin of atan ~ z/sqrt(1+z^2); y~that is ok start? 
    # Better start: for z<=1, y=z is fine (atan z < z? no atan z < z is false; atan z < z for z>0? 
    # atan z = z - z^3/3 + ... so atan z < z. Start at z.
    y = z
    for _ in range(15):
        s, c = sin_cos(y)
        # f = sin y - z cos y, f' = cos y + z sin y
        f = s - z * c
        fp = c + z * s
        y = y - f / fp
    return y


def run_highprec():
    print("\n=== Decimal Fourier check (independent of the series engine) ===")
    prec = 30
    with localcontext() as ctx:
        ctx.prec = prec
        pi = dec_pi(prec)

        def sin_cos(x):
            return dec_sin_cos(x, pi)

        def asin(z):
            y = Decimal(z)
            for _ in range(14):
                s, c = sin_cos(y)
                y = y - (s - Decimal(z)) / c
            return y

        def coeff(kind, e_str, k, N):
            e = Decimal(e_str)
            acc = Decimal(0)
            two = 2 * pi
            for i in range(N):
                M = two * Decimal(i) / Decimal(N)
                sM, cM = sin_cos(M)
                if kind == "kepler":
                    E = M
                    for _ in range(18):
                        sE, cE = sin_cos(E)
                        E = E - (E - e * sE - M) / (Decimal(1) - e * cE)
                    sE, cE = sin_cos(E)
                    root = (Decimal(1) - e * e).sqrt()
                    nu = atan2_dec(root * sE, cE - e, sin_cos, pi)
                elif kind == "bisect":
                    phi = M + asin(e * sM)
                    sp, cp = sin_cos(phi)
                    nu = atan2_dec(sp, cp - e, sin_cos, pi)
                elif kind == "vicarious":
                    # alpha = 5/4, d = 5e/4, q = 3e/4
                    d = e * Decimal(5) / Decimal(4)
                    q = e * Decimal(3) / Decimal(4)
                    phi = M + asin(q * sM)
                    sp, cp = sin_cos(phi)
                    nu = atan2_dec(sp, cp - d, sin_cos, pi)
                else:
                    raise ValueError(kind)
                diff = nu - M
                if diff > pi:
                    diff -= 2 * pi
                elif diff < -pi:
                    diff += 2 * pi
                sk, _ = sin_cos(Decimal(k) * M)
                acc += diff * sk
            return 2 * acc / Decimal(N)

        def extrapolate(kind, k, power):
            # c(e) = A e^power + B e^{power+2} + O(e^{power+4})
            # use e=1/100 and e=1/50
            N = 32
            c1 = coeff(kind, "0.01", k, N)
            c2 = coeff(kind, "0.02", k, N)
            e1 = Decimal("0.01") ** power
            e2 = Decimal("0.02") ** power
            # c = A e^p + B e^{p+2}
            # c/e^p = A + B e^2
            r1 = c1 / e1
            r2 = c2 / e2
            # r = A + B e^2
            # A = (r1 * e2^2 - r2 * e1^2) / (e2^2 - e1^2) but e2=2 e1, e2^2 = 4 e1^2
            ee1 = Decimal("0.01") ** 2
            ee2 = Decimal("0.02") ** 2
            A = (r1 * ee2 - r2 * ee1) / (ee2 - ee1)
            return A

        targets = [
            ("kepler", 1, 1, Fraction(2), "Kepler c1/e"),
            ("kepler", 2, 2, Fraction(5, 4), "Kepler c2/e^2"),
            ("kepler", 3, 3, Fraction(13, 12), "Kepler c3/e^3"),
            ("bisect", 1, 1, Fraction(2), "bisect c1/e"),
            ("bisect", 2, 2, Fraction(1), "bisect c2/e^2"),
            ("vicarious", 2, 2, Fraction(5, 4), "alpha=5/4 c2/e^2"),
        ]
        for kind, k, power, expect, label in targets:
            A = extrapolate(kind, k, power)
            err = abs(A - Decimal(expect.numerator) / Decimal(expect.denominator))
            print(f"  {label:24s}  A={A}  |A - {expect}|={err}")
            # Two-point Richardson kills the e^{p+2} term. The next term is
            # O(e^{p+4}); at e in {0.01, 0.02} that remainder is a few 1e-9
            # (for Kepler c1 it equals (5/96)*e1^2*e2^2 = 2.083e-9 exactly).
            if err > Decimal("1e-6"):
                raise SystemExit(f"FAIL highprec {label}")
            print(f"  OK highprec {label}")


def _ecc_offset(M, e, d):
    """Uniform about the center (q=0), earth at +d. Closed form atan2."""
    return math.atan2(math.sin(M), math.cos(M) - d)


def antifocal_float(M, e):
    E = M
    for _ in range(25):
        E -= (E - e * math.sin(E) - M) / (1.0 - e * math.cos(E))
    return math.atan2(math.sqrt(1.0 - e * e) * math.sin(E), math.cos(E) + e)


def float_series_spotcheck():
    """Richardson on float64 Fourier coefficients. Cross-checks the series engine."""
    print("\n=== float64 Richardson spot-check of c2/e^2 and c3/e^3 ===")

    def c_of(fn, e, k, N=1024):
        return fourier_sin(lambda M: fn(M, e), N)[k]

    def richardson(fn, k, power):
        e1, e2 = 0.005, 0.01
        r1 = c_of(fn, e1, k) / e1 ** power
        r2 = c_of(fn, e2, k) / e2 ** power
        ee1, ee2 = e1 * e1, e2 * e2
        return (r1 * ee2 - r2 * ee1) / (ee2 - ee1)

    checks = [
        ("Kepler c2/e^2", lambda M, e: kepler_nu_float(M, e), 2, 2, 1.25),
        ("Kepler c3/e^3", lambda M, e: kepler_nu_float(M, e), 3, 3, 13.0 / 12.0),
        ("bisect c2/e^2", lambda M, e: equant_nu_float(M, e, 1.0), 2, 2, 1.0),
        ("vicarious c2/e^2", lambda M, e: equant_nu_float(M, e, 1.25), 2, 2, 1.25),
        ("elliptic-equant c2/e^2", lambda M, e: elliptic_equant_nu_float(M, e), 2, 2, 1.0),
        ("antifocal c2/e^2", antifocal_float, 2, 2, 0.25),
    ]
    for label, fn, k, power, expect in checks:
        A = richardson(fn, k, power)
        err = abs(A - expect)
        print(f"  {label:24s} A={A:.12f}  |err|={err:.3e}")
        if err > 5e-8:
            raise SystemExit(f"FAIL float spotcheck {label}")
    print("  OK float spotchecks")


def error_audit_table():
    print("\n=== Max |nu_model - nu_Kepler| in arcmin ===")
    eccs = [
        ("0.01", 0.01),
        ("Earth", 0.0167),
        ("Mars", 0.0934),
        ("0.20", 0.20),
        ("0.40", 0.40),
    ]

    def row(name, fn_of_e):
        cells = []
        for _lab, e in eccs:
            kep = lambda M, e=e: kepler_nu_float(M, e)
            model = fn_of_e(e)
            cells.append(arcmin(max_abs_diff(model, kep, N=1440)))
        print(f"{name:32s}" + "".join(f"{c:14.4f}" for c in cells))
        return cells

    print(f"{'model':32s}" + "".join(f"{lab:>14s}" for lab, _ in eccs))
    r_ecc = row("eccentric d=e, q=0", lambda e: (lambda M, e=e: _ecc_offset(M, e, e)))
    r_2e = row("eccentric d=2e, q=0", lambda e: (lambda M, e=e: _ecc_offset(M, e, 2 * e)))
    r_bis = row("bisected alpha=1", lambda e: (lambda M, e=e: equant_nu_float(M, e, 1.0)))
    r_vic = row("vicarious alpha=5/4", lambda e: (lambda M, e=e: equant_nu_float(M, e, 1.25)))
    r_ell = row("ellipse+empty-focus uniform", lambda e: (lambda M, e=e: elliptic_equant_nu_float(M, e)))
    r_f2 = row(
        "2-harmonic Fourier",
        lambda e: (
            lambda M, e=e: M
            + (2 * e - 0.25 * e ** 3) * math.sin(M)
            + 1.25 * e * e * math.sin(2 * M)
        ),
    )
    # leading-term predictions at Mars
    e = 0.0934
    pred_bis = arcmin(0.25 * e * e)  # max of (1/4) e^2 |sin 2M|
    pred_2e = arcmin(0.75 * e * e)  # max of (3/4) e^2 |sin|
    print(f"\nLeading-only Mars predictions: bisected (1/4)e^2 -> {pred_bis:.4f}' ; d=2e eccentric (3/4)e^2 -> {pred_2e:.4f}'")
    print(f"Measured Mars ratio (d=2e eccentric) / bisected = {r_2e[2] / r_bis[2]:.4f}")
    print(f"Measured Mars ratio eccentric(d=e) / bisected = {r_ecc[2] / r_bis[2]:.4f}")
    print(f"Measured Mars bisected = {r_bis[2]:.4f}' ; vicarious = {r_vic[2]:.4f}' ; 2-harmonic = {r_f2[2]:.4f}' ; elliptic-equant = {r_ell[2]:.4f}'")
    return {
        "mars_bisected_arcmin": r_bis[2],
        "mars_vicarious_arcmin": r_vic[2],
        "mars_ecc_e_arcmin": r_ecc[2],
        "mars_ecc_2e_arcmin": r_2e[2],
        "mars_fourier2_arcmin": r_f2[2],
        "mars_elliptic_equant_arcmin": r_ell[2],
        "ratio_2e_over_bisect": r_2e[2] / r_bis[2],
    }


def main():
    print("=== series engine self-test: arcsin(e sin M) ===")
    sigma = sigma_from_q(K(1))
    assert_coeff(sigma, 1, 1, "s", K(1), "arcsin e^1 sin M")
    assert_coeff(sigma, 3, 1, "s", K(Fraction(1, 8)), "arcsin e^3 sin M")
    assert_coeff(sigma, 3, 3, "s", K(Fraction(-1, 24)), "arcsin e^3 sin 3M")

    print("\n=== Kepler true anomaly, exact series ===")
    kep = kepler_nu_minus_M()
    show("nu_Kepler - M", kep)
    assert_coeff(kep, 1, 1, "s", K(2), "Kepler e^1")
    assert_coeff(kep, 2, 2, "s", K(Fraction(5, 4)), "Kepler e^2")
    assert_coeff(kep, 3, 1, "s", K(Fraction(-1, 4)), "Kepler e^3 sin M")
    assert_coeff(kep, 3, 3, "s", K(Fraction(13, 12)), "Kepler e^3 sin 3M")

    print("\n=== circular equant family d=alpha*e, q=(2-alpha)*e ===")
    # d/e = alpha, q/e = 2 - alpha
    eq = nu_minus_M_equant((Fraction(0), Fraction(1)), (Fraction(2), Fraction(-1)))
    show("nu_equant - M", eq)
    assert_coeff(eq, 1, 1, "s", K(2), "equant e^1 = 2")
    assert_coeff(eq, 2, 2, "s", (Fraction(0), Fraction(1)), "equant e^2 = alpha")

    print("\n=== elliptic equant (uniform at empty focus, planet on ellipse) ===")
    ell = elliptic_equant_nu_minus_M()
    show("nu_elliptic_equant - M", ell)

    print("\n=== true antifocal angle minus mean anomaly ===")
    af = empty_focus_angle_minus_M()
    show("eta_empty_focus - M  (true Keplerian timing)", af)

    # Specializations
    print("\n=== specialization of equant O(e^3) ===")
    for name, alpha in (("bisected alpha=1", Fraction(1)), ("vicarious alpha=5/4", Fraction(5, 4)), ("eccentric-matched alpha=2", Fraction(2))):
        print(f"  {name}")
        for p, items in enumerate(collect(eq)):
            for h, k, poly in items:
                if k != "s":
                    continue
                val = peval(poly, alpha)
                kep_poly = kep[p].get((h, k), (Fraction(0),))
                kep_val = peval(kep_poly, 0)
                print(f"    e^{p} sin({h} M): model {val}   Kepler {kep_val}   model-Kepler {val - kep_val}")

    float_series_spotcheck()
    run_highprec()
    stats = error_audit_table()
    print("\nAUDIT", stats)


if __name__ == "__main__":
    main()
