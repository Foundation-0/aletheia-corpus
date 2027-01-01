#!/usr/bin/env python3
"""Independent equant / Kepler series and Möbius-chart tests.

Zero imports from the other Q-IV workstreams. Exact rational Fourier series
through O(e^5), plus float cross-checks. Geometry:

  deferent radius 1, center at the origin, perigee on +x.
  observer (Earth/Sun) at (+c, 0), c = alpha * e
  equant at (-q, 0), q = beta * e
  central angle psi from perigee
  mean anomaly M = arg(exp(i psi) + q)
  observed angle theta = arg(exp(i psi) - c)

The brief's one-parameter family is beta = 2 - alpha (so c + q = 2e).
alpha = 5/4 is the 5:3 split c:q = 5:3.
"""

from __future__ import annotations

import math
from fractions import Fraction

ORD = 6  # coefficients of e^0 .. e^(ORD-1); report through e^5


def Z():
    return {}


def trim(p):
    return {h: (c, s) for h, (c, s) in p.items() if c or s}


def add(a, b):
    out = dict(a)
    for h, (c, s) in b.items():
        c0, s0 = out.get(h, (Fraction(0), Fraction(0)))
        out[h] = (c0 + c, s0 + s)
    return trim(out)


def sc(a, r):
    if r == 0:
        return Z()
    return trim({h: (c * r, s * r) for h, (c, s) in a.items()})


def neg(a):
    return sc(a, Fraction(-1))


def mul(a, b):
    """Product of two real trig polynomials. Harmonic h stores c cos + s sin."""
    out = {}

    def acc(h, c, s):
        if c == 0 and s == 0:
            return
        if h < 0:
            h = -h
            s = -s
        if h == 0:
            s = Fraction(0)
        c0, s0 = out.get(h, (Fraction(0), Fraction(0)))
        out[h] = (c0 + c, s0 + s)

    for h1, (c1, s1) in a.items():
        for h2, (c2, s2) in b.items():
            if c1 and c2:
                acc(h1 + h2, c1 * c2 / 2, 0)
                acc(h1 - h2, c1 * c2 / 2, 0)
            if s1 and s2:
                acc(h1 - h2, s1 * s2 / 2, 0)
                acc(h1 + h2, -s1 * s2 / 2, 0)
            if s1 and c2:
                acc(h1 + h2, 0, s1 * c2 / 2)
                acc(h1 - h2, 0, s1 * c2 / 2)
            if c1 and s2:
                acc(h1 + h2, 0, c1 * s2 / 2)
                acc(-(h1) + h2 if False else h1 - h2, 0, -c1 * s2 / 2)
    return trim(out)


def sadd(A, B):
    n = len(A)
    return [add(A[i], B[i]) for i in range(n)]


def ssc(A, r):
    return [sc(p, r) for p in A]


def smul(A, B):
    n = len(A)
    out = [Z() for _ in range(n)]
    for i in range(n):
        if not A[i]:
            continue
        for j in range(n - i):
            if not B[j]:
                continue
            out[i + j] = add(out[i + j], mul(A[i], B[j]))
    return out


def zero_series():
    return [Z() for _ in range(ORD)]


def ident_angle_shift_sin(m, cos_of, sin_of):
    """sin(m*M)*cos_of + cos(m*M)*sin_of, cos_of/sin_of series."""
    sM = [Z() for _ in range(ORD)]
    cM = [Z() for _ in range(ORD)]
    sM[0] = {m: (Fraction(0), Fraction(1))}
    cM[0] = {m: (Fraction(1), Fraction(0))}
    return sadd(smul(sM, cos_of), smul(cM, sin_of))


def series_sin_cos(sigma):
    """sin(sigma), cos(sigma) for a series with zero order-0 part."""
    sn = zero_series()
    cs = zero_series()
    cs[0] = {0: (Fraction(1), Fraction(0))}
    pwr = zero_series()
    pwr[0] = {0: (Fraction(1), Fraction(0))}  # sigma^0
    fact = Fraction(1)
    for k in range(1, ORD):
        pwr = smul(pwr, sigma)
        fact *= k
        term = ssc(pwr, Fraction(1) / fact)
        if k % 4 == 1:
            sn = sadd(sn, term)
        elif k % 4 == 2:
            cs = sadd(cs, ssc(term, Fraction(-1)))
        elif k % 4 == 3:
            sn = sadd(sn, ssc(term, Fraction(-1)))
        else:
            cs = sadd(cs, term)
    return sn, cs


def sin_k_psi(k, sigma):
    """sin(k*(M+sigma))."""
    ks = ssc(sigma, Fraction(k))
    sn, cs = series_sin_cos(ks)
    return ident_angle_shift_sin(k, cs, sn)


def offset_delta(beta, sigma):
    """sum_{k>=1} [(-1)^k beta^k / k] e^k sin(k psi), psi=M+sigma.

    This is arg(exp(i psi)+ beta*e) - psi.
    """
    acc = zero_series()
    bpow = Fraction(1)
    for k in range(1, ORD):
        bpow *= beta
        coef = ((-1) ** k) * bpow / Fraction(k)
        sk = sin_k_psi(k, sigma)
        for n in range(ORD - k):
            if sk[n]:
                acc[n + k] = add(acc[n + k], sc(sk[n], coef))
    return acc


def revert_central(beta):
    """sigma such that psi = M + sigma and M = arg(exp(i psi) + beta*e)."""
    sigma = zero_series()
    for _ in range(ORD + 2):
        sigma = ssc(offset_delta(beta, sigma), Fraction(-1))
    return sigma


def observed_minus_M(alpha, beta):
    """Fourier series of theta(M) - M through e^(ORD-1)."""
    sigma = revert_central(beta)
    # theta = psi + arg-delta with offset parameter -alpha
    # (observer sits at +alpha*e, so the added complex offset is -alpha*e)
    extra = offset_delta(-alpha, sigma)
    return sadd(sigma, extra)


def poly_at(p, M):
    acc = 0.0
    for h, (c, s) in p.items():
        if c:
            acc += float(c) * math.cos(h * M)
        if s:
            acc += float(s) * math.sin(h * M)
    return acc


def series_at(S, e, M):
    acc = 0.0
    ek = 1.0
    for n in range(len(S)):
        acc += ek * poly_at(S[n], M)
        ek *= e
    return acc


def fmt_series(S, title):
    lines = [title]
    for n, p in enumerate(S):
        if n == 0:
            continue
        parts = []
        for h in sorted(p):
            c, s = p[h]
            if s:
                parts.append(f"({s}) sin({h}M)")
            if c:
                parts.append(f"({c}) cos({h}M)")
        body = " + ".join(parts) if parts else "0"
        lines.append(f"  e^{n}: {body}")
    return "\n".join(lines)


def equant_theta(M, e, alpha, beta, niter=40):
    q = beta * e
    c = alpha * e
    psi = M
    for _ in range(niter):
        den_q = math.cos(psi) + q
        mc = math.atan2(math.sin(psi), den_q)
        dm = (1.0 + q * math.cos(psi)) / (1.0 + q * q + 2.0 * q * math.cos(psi))
        err = mc - M
        # unwrap
        while err > math.pi:
            err -= 2 * math.pi
        while err < -math.pi:
            err += 2 * math.pi
        psi -= err / dm
        if abs(err) < 1e-15:
            break
    return math.atan2(math.sin(psi), math.cos(psi) - c), psi


def kepler_nu(M, e, niter=40):
    E = M
    for _ in range(niter):
        f = E - e * math.sin(E) - M
        fp = 1.0 - e * math.cos(E)
        E -= f / fp
        if abs(f) < 1e-15:
            break
    nu = math.atan2(math.sqrt(1.0 - e * e) * math.sin(E), math.cos(E) - e)
    return nu, E


def arcmin(rad):
    return rad * (180.0 * 60.0 / math.pi)


def max_abs_on_grid(fn, n=720):
    worst = 0.0
    where = 0.0
    val = 0.0
    for i in range(n):
        M = (i + 0.5) * 2.0 * math.pi / n
        v = fn(M)
        if abs(v) > worst:
            worst = abs(v)
            where = M
            val = v
    return val, where, worst


def cross_ratio(z1, z2, z3, z4):
    return ((z3 - z1) / (z3 - z2)) / ((z4 - z1) / (z4 - z2))


def cr_defect(src, img):
    return abs(cross_ratio(*img) - cross_ratio(*src))


def main():
    print("=" * 72)
    print("UNIT: trig multiply")
    # sin^2 = (1 - cos 2)/2
    s1 = {1: (Fraction(0), Fraction(1))}
    p = mul(s1, s1)
    assert p[0][0] == Fraction(1, 2), p
    assert p[2][0] == Fraction(-1, 2), p
    # cos0 * sin1 = sin1
    c0 = {0: (Fraction(1), Fraction(0))}
    p = mul(c0, s1)
    assert p == {1: (Fraction(0), Fraction(1))}, p
    print("  mul ok")

    alpha = Fraction(5, 4)
    beta = Fraction(3, 4)
    S = observed_minus_M(alpha, beta)
    print(fmt_series(S, "EQUANT alpha=5/4 beta=3/4 (5:3), series of theta-M"))

    S1 = observed_minus_M(Fraction(1), Fraction(1))
    print(fmt_series(S1, "EQUANT alpha=1 beta=1 (Ptolemy bisection), theta-M"))

    # general family sweep at low order
    print("\nFAMILY beta=2-alpha, coefficient of e^1 sin M and e^2 sin 2M")
    for a_num in (1, Fraction(5, 4), Fraction(3, 2), Fraction(6, 5), 2):
        a = Fraction(a_num)
        b = 2 - a
        T = observed_minus_M(a, b)
        c1 = T[1].get(1, (0, 0))[1]
        c2 = T[2].get(2, (0, 0))[1]
        print(f"  alpha={a} beta={b}: e sinM -> {c1}, e^2 sin2M -> {c2}")

    # off-family check of the hand formula coeff = alpha*(alpha+beta)/2
    print("\nOFF-FAMILY hand-formula check (e^2 sin2M vs alpha*(alpha+beta)/2)")
    for a, b in ((Fraction(1), Fraction(2)), (Fraction(1, 2), Fraction(3, 2)), (Fraction(5, 4), Fraction(1))):
        T = observed_minus_M(a, b)
        got = T[2].get(2, (Fraction(0), Fraction(0)))[1]
        pred = a * (a + b) / 2
        print(f"  alpha={a} beta={b}: got {got} pred {pred} match {got == pred}")

    print("\nNUMERIC series residual (should be O(e^6))")
    for e in (0.01, 0.02, 0.05):
        worst = 0.0
        for i in range(180):
            M = (i + 0.5) * math.pi / 180.0  # (0, pi) where perigee expansion is the odd branch; full circle
            # use full range but compare principal values carefully: both odd functions, test (0, pi)
            th, _ = equant_theta(M, e, 1.25, 0.75)
            pred = M + series_at(S, e, M)
            # wrap
            err = th - pred
            while err > math.pi:
                err -= 2 * math.pi
            while err < -math.pi:
                err += 2 * math.pi
            worst = max(worst, abs(err))
        print(f"  e={e}: max |theta - series_through_e5| = {worst:.3e} (e^6={e**6:.3e})")

    # Kepler series via independent numerical jet fit? We also build exact Kepler below.
    print("\nKEPLER exact Fourier via E-reversion + d(nu)/dM integration")
    K = kepler_equation_of_center()
    print(fmt_series(K, "KEPLER nu-M"))

    print("\nRESIDUAL Kepler minus equant, through e^5")
    for label, a, b in (("Ptolemy 1:1", Fraction(1), Fraction(1)), ("5:3 alpha=5/4", Fraction(5, 4), Fraction(3, 4))):
        T = observed_minus_M(a, b)
        R = [add(K[n], neg(T[n])) for n in range(ORD)]
        print(fmt_series(R, f"  {label}"))

    print("\nNUMERIC max |nu_Kepler - theta_equant|")
    for e, name in ((0.1, "Ptolemy Mars e=1/10"), (0.09265, "Kepler-era Mars e=0.09265"), (0.0934, "modern Mars e=0.0934")):
        for label, a, b in (("Ptolemy", 1.0, 1.0), ("alpha=5/4", 1.25, 0.75)):
            def diff(M, e=e, a=a, b=b):
                th, _ = equant_theta(M, e, a, b)
                nu, _ = kepler_nu(M, e)
                d = nu - th
                while d > math.pi:
                    d -= 2 * math.pi
                while d < -math.pi:
                    d += 2 * math.pi
                return d

            val, where, worst = max_abs_on_grid(diff, n=1440)
            lead = 0.25 * e * e  # (1/4) e^2 radians, the alpha=1 vs Kepler e^2 gap
            print(
                f"  {name}, {label}: signed-max {arcmin(val):+.4f}' at M={where:.4f} rad, "
                f"|max|={arcmin(worst):.4f}' ; (1/4)e^2={arcmin(lead):.4f}'"
            )

    # what e makes (1/4)e^2 = 8.96 arcmin?
    target = 8.96 * math.pi / (180.0 * 60.0)
    e_star = math.sqrt(4.0 * target)
    print(f"\n(1/4)e^2 = 8.96' forces e={e_star:.6f} (not Mars)")
    print(f"(1/4)(0.1)^2 = {arcmin(0.0025):.6f}'")
    print(f"(1/4)(0.09265)^2 = {arcmin(0.25 * 0.09265**2):.6f}'")

    print("\nMÖBIUS CHART TESTS at e=0.1, alpha=5/4 (positive control: Kepler E->nu)")
    mobius_tests()


def kepler_equation_of_center():
    """nu(M)-M as Fourier series. E = M + sigma, sigma = e sin(E), iterate.
    d(nu)/dM = sqrt(1-e^2) / (1 - e cos E)^2, then integrate the cos harmonics.
    """
    # sigma = e * sin(E) = e * sin(M+sigma)
    sigma = zero_series()
    e_series = zero_series()
    e_series[1] = {0: (Fraction(1), Fraction(0))}  # the scalar e
    for _ in range(ORD + 3):
        sk = sin_k_psi(1, sigma)  # sin(E)
        sigma = smul(e_series, sk)

    # cos E, sin E
    snE = sin_k_psi(1, sigma)
    # cos E = cos(M+sigma)
    ks = sigma  # 1*sigma
    sn, cs = series_sin_cos(ks)
    cM = [Z() for _ in range(ORD)]
    sM = [Z() for _ in range(ORD)]
    cM[0] = {1: (Fraction(1), Fraction(0))}
    sM[0] = {1: (Fraction(0), Fraction(1))}
    cosE = sadd(smul(cM, cs), ssc(smul(sM, sn), Fraction(-1)))  # cos M cos sigma - sin M sin sigma

    # sqrt(1-e^2) binomial: (1+x)^{1/2} with x = -e^2
    root = zero_series()
    root[0] = {0: (Fraction(1), Fraction(0))}
    # coeff of e^{2m} in sqrt(1-e^2): C(1/2, m) * (-1)^m
    # C(1/2, m) = (1/2)(1/2-1)...(1/2-m+1)/m!
    cbin = Fraction(1)
    for m in range(1, (ORD + 1) // 2):
        cbin *= Fraction(1, 2) - (m - 1)
        cbin /= m
        term_coef = cbin * ((-1) ** m)
        if 2 * m < ORD:
            root[2 * m] = {0: (term_coef, Fraction(0))}

    # denom = 1 - e cos E
    one = zero_series()
    one[0] = {0: (Fraction(1), Fraction(0))}
    ecos = smul(e_series, cosE)
    denom = sadd(one, ssc(ecos, Fraction(-1)))
    inv = series_inv(denom)
    inv2 = smul(inv, inv)
    dnu = smul(root, inv2)

    # dnu/dM should have constant term 1 and only cosines (even). Integrate.
    nu_minus_M = zero_series()
    for n in range(ORD):
        poly = {}
        for h, (c, s) in dnu[n].items():
            if h == 0:
                if n == 0:
                    if c != 1:
                        print(f"  WARN constant term of dnu/dM at e^0 is {c}, expected 1")
                else:
                    if c or s:
                        print(f"  WARN nonzero mean in dnu e^{n} h=0: {(c, s)}")
                continue
            # integral of c cos(hM) is (c/h) sin(hM); integral of s sin(hM) is -(s/h) cos
            poly[h] = (-s / h, c / h)
        nu_minus_M[n] = trim(poly)
    return nu_minus_M


def series_inv(A):
    """Invert a series with constant term 1 (as cos harmonic 0). Newton: x -> 2x - A x^2."""
    X = zero_series()
    X[0] = {0: (Fraction(1), Fraction(0))}
    for _ in range(ORD + 2):
        AX = smul(A, X)
        AX2 = smul(AX, X)  # A X^2? wait Newton for 1/A: x_{n+1} = 2x - A x^2 = x*(2 - A x)
        twoX = ssc(X, Fraction(2))
        X = sadd(twoX, ssc(AX2, Fraction(-1)))
        # kill any junk above? already truncated by smul
    return X


def mobius_tests():
    e = 0.1
    alpha, beta = 1.25, 0.75
    Ms = (0.25, 0.55, 0.9, 1.15)

    def pack(vals, chart):
        return tuple(chart(v) for v in vals)

    thetas = []
    psis = []
    nus = []
    Es = []
    for M in Ms:
        th, psi = equant_theta(M, e, alpha, beta)
        nu, E = kepler_nu(M, e)
        thetas.append(th)
        psis.append(psi)
        nus.append(nu)
        Es.append(E)

    charts = {
        "angle": lambda x: x,
        "tan": lambda x: math.tan(x),
        "tan_half": lambda x: math.tan(0.5 * x),
        "exp_i": lambda x: complex(math.cos(x), math.sin(x)),
    }
    print("  CR defect (0 means exactly Möbius in that chart)")
    pairs = {
        "equant M->theta": (Ms, thetas),
        "equant psi->theta": (psis, thetas),
        "equant M->psi": (Ms, psis),
        "Kepler M->nu": (Ms, nus),
        "Kepler E->nu POSITIVE CONTROL": (Es, nus),
    }
    for name, (src, img) in pairs.items():
        for cname, chart in charts.items():
            try:
                d = cr_defect(pack(src, chart), pack(img, chart))
            except ZeroDivisionError:
                d = float("inf")
            print(f"    {name:32s} chart={cname:10s} defect={d:.3e}")

    # direct half-angle scale test for the positive control and the equant
    print("  tan(out/2)/tan(in/2) variation (constant => 1-parameter Möbius)")
    def ratio_span(xs, ys):
        rats = [math.tan(y / 2) / math.tan(x / 2) for x, y in zip(xs, ys)]
        return min(rats), max(rats), max(rats) - min(rats)

    for name, xs, ys in (
        ("Kepler E->nu", Es, nus),
        ("equant M->theta", Ms, thetas),
        ("equant psi->theta", psis, thetas),
    ):
        lo, hi, sp = ratio_span(xs, ys)
        lam = math.sqrt((1 + e) / (1 - e))
        print(f"    {name:20s} ratio in [{lo:.6f}, {hi:.6f}] span={sp:.3e} Kepler-lambda={lam:.6f}")

    # Tupu x=1-u^2 is not Möbius: CR of four interior points
    us = (0.1, 0.3, 0.55, 0.8)
    xs = tuple(1 - u * u for u in us)
    stereos = tuple((1 - u * u) / (1 + u * u) for u in us)
    print("  Tupu / stereographic polynomial maps on R")
    print(f"    x=1-u^2            CR defect={cr_defect(us, xs):.3e}")
    print(f"    x=(1-u^2)/(1+u^2)  CR defect={cr_defect(us, stereos):.3e}")
    # a genuine Möbius control: x=(u+0.2)/(1+0.2*u)
    mob = tuple((u + 0.2) / (1 + 0.2 * u) for u in us)
    print(f"    Möbius (u+0.2)/(1+0.2u) CR defect={cr_defect(us, mob):.3e}")


if __name__ == "__main__":
    main()
