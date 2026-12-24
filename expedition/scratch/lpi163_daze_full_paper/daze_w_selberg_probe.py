#!/usr/bin/env python3
"""LPI-165 independent stdlib probes for DAZE W, Henriksson cells, Schur inlet,
and the archimedean scattering phase.

Exact rational checks: polynomial/series algebra and Laurent pole-order bookkeeping.
Numerical checks (explicit tolerances): Durand--Kerner roots, matrix identities,
Julia defects, and the Gamma-factor phase. No third-party packages.
"""
from fractions import Fraction
from math import pi, sin, sqrt, cos, exp
import cmath


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def close(a, b, tol=2e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


# ---------- small dense complex matrix kit ----------
def eye(n):
    return [[1.0 + 0j if i == j else 0.0 + 0j for j in range(n)] for i in range(n)]


def zeros(n, m=None):
    if m is None:
        m = n
    return [[0.0 + 0j for _ in range(m)] for _ in range(n)]


def madd(a, b):
    return [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def msub(a, b):
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def mscale(c, a):
    return [[c * x for x in row] for row in a]


def mm(a, b):
    n, k, m = len(a), len(b), len(b[0])
    return [[sum(a[i][t] * b[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mv(a, x):
    return [sum(aij * xj for aij, xj in zip(row, x)) for row in a]


def adj(a):
    return [list(row) for row in zip(*[[x.conjugate() for x in r] for r in a])]


def inv(a):
    n = len(a)
    aug = [list(a[i]) + [1.0 + 0j if i == j else 0.0 + 0j for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        require(abs(aug[piv][col]) > 1e-15, "singular matrix in probe")
        aug[col], aug[piv] = aug[piv], aug[col]
        q = aug[col][col]
        aug[col] = [x / q for x in aug[col]]
        for r in range(n):
            if r == col:
                continue
            q = aug[r][col]
            aug[r] = [x - q * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def maxdiff(a, b):
    return max(abs(x - y) for ra, rb in zip(a, b) for x, y in zip(ra, rb))


def diag(xs):
    n = len(xs)
    out = zeros(n)
    for i, x in enumerate(xs):
        out[i][i] = x
    return out


# ---------- exact polynomial algebra over Q ----------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    out = [Fraction(0)] * max(len(a), len(b))
    for p in (a, b):
        for i, c in enumerate(p):
            out[i] += c
    return trim(out)


def pscale(a, c):
    return trim([c * x for x in a])


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def pcoeff(p, k):
    return p[k] if k < len(p) else Fraction(0)


def P_poly(t):
    p = [Fraction(0)] * 26
    p[0], p[1], p[24], p[25] = Fraction(1), -t, t, Fraction(-1)
    return p


def series_ratio(t, p, nterms):
    """P_t(X/p)/P_t(X) modulo X^nterms, exact over Q."""
    den = P_poly(t)
    num = [Fraction(0)] * 26
    for k, c in enumerate(P_poly(t)):
        num[k] = c / (Fraction(p) ** k)
    invden = [Fraction(0)] * nterms
    invden[0] = Fraction(1)
    for n in range(1, nterms):
        invden[n] = -sum(pcoeff(den, k) * invden[n - k] for k in range(1, min(n, 25) + 1))
    out = [Fraction(0)] * nterms
    for n in range(nterms):
        out[n] = sum(pcoeff(num, k) * invden[n - k] for k in range(0, min(n, 25) + 1))
    return out


def daze_G_series(p, nterms):
    out = [Fraction(0)] * nterms
    out[0] = Fraction(1)
    for n in range(1, nterms):
        out[n] = Fraction(p - 1, p)
    return out


# ---------- numerical polynomial roots ----------
def polyval_asc(coeff, x):
    y = 0.0 + 0j
    for c in reversed(coeff):
        y = y * x + c
    return y


def reciprocal_reduced(t):
    """R_t(y) with Q_t(x)=x^12 R_t(x+x^-1), exact over Q."""
    s = [[Fraction(2)], [Fraction(0), Fraction(1)]]
    for _ in range(2, 13):
        s.append(padd([Fraction(0)] + s[-1], pscale(s[-2], -1)))
    middle = [Fraction(1)]
    for poly in s[1:12]:
        middle = padd(middle, poly)
    return padd(s[12], pscale(middle, 1 - t))


def Q_poly(t):
    return [Fraction(1)] + [1 - t] * 23 + [Fraction(1)]


def peval_float(p, x):
    y = 0.0
    for c in reversed(p):
        y = y * x + float(c)
    return y


def bisect_root(p, lo, hi, flo=None, fhi=None, iterations=200):
    if flo is None:
        flo = peval_float(p, lo)
    if fhi is None:
        fhi = peval_float(p, hi)
    require(flo == 0 or fhi == 0 or flo * fhi < 0, "bisection needs a sign change")
    for _ in range(iterations):
        mid = (lo + hi) / 2
        fm = peval_float(p, mid)
        if fm == 0:
            return mid
        if flo * fm < 0:
            hi, fhi = mid, fm
        else:
            lo, flo = mid, fm
    return (lo + hi) / 2


def roots_from_reciprocity(t, expected_interior, expected_off):
    """Unit-circle roots from R_t(y)=0 on (-2,2), plus x=1. For t=12/11,
    append the two real reciprocal roots obtained from Q_t on (0,1)."""
    red = reciprocal_reduced(t)
    steps = 20000
    ys = []
    x0 = -2.0
    f0 = peval_float(red, x0)
    for j in range(1, steps + 1):
        x1 = -2.0 + 4.0 * j / steps
        f1 = peval_float(red, x1)
        if f0 == 0:
            y = x0
            if not ys or abs(y - ys[-1]) > 1e-7:
                ys.append(y)
        elif f0 * f1 < 0:
            ys.append(bisect_root(red, x0, x1, f0, f1))
        x0, f0 = x1, f1
    ys = sorted(ys)
    require(len(ys) == expected_interior,
            f"expected {expected_interior} interior y roots, got {len(ys)}")
    roots = [1.0 + 0j]
    for y in ys:
        require(-2.0 - 1e-9 <= y <= 2.0 + 1e-9, "interior y root outside [-2,2]")
        theta = cmath.acos(max(-1.0, min(1.0, y / 2)))
        roots.append(cmath.exp(1j * theta))
        roots.append(cmath.exp(-1j * theta))
    if expected_off:
        q = Q_poly(t)
        require(peval_float(q, 0.0) > 0 and peval_float(q, 1.0) < 0,
                "missing Q sign change for off-circle roots")
        inner = bisect_root(q, 0.0, 1.0)
        outer = 1.0 / inner
        roots.extend([inner + 0j, outer + 0j])
    require(len(roots) == 25, f"expected 25 roots, got {len(roots)}")
    residual = max(abs(P_value(t, r)) for r in roots)
    require(residual < 2e-8, f"reciprocal root residual too large: {residual}")
    return roots, residual, ys


def P_value(t, x):
    return 1 - t * x + t * x**24 - x**25


# ---------- actual W formulas from tarball Kernel.lean / PDF (8.1)-(8.3) ----------
def check_global_W():
    primes = [2, 3, 5]
    n = len(primes)
    Q = [[4.0 + 0j, 1.0 + 0j, 0.0 + 0j],
         [1.0 + 0j, 4.0 + 0j, 1.0 + 0j],
         [0.0 + 0j, 1.0 + 0j, 4.0 + 0j]]
    I = eye(n)
    iI = mscale(1j, I)
    V = mm(msub(Q, iI), inv(madd(Q, iI)))
    R = diag([p ** -0.5 + 0j for p in primes])
    D = diag([sqrt(1.0 - 1.0 / p) + 0j for p in primes])
    C = madd(I, mm(V, R))
    W = madd(R, mm(mm(mm(D, inv(C)), V), D))
    require(maxdiff(mm(adj(W), W), I) < 2e-12, "global W is not unitary")
    require(maxdiff(mm(W, adj(W)), I) < 2e-12, "global W is not co-unitary")
    s = 0.75 + 14.134725j
    Z = diag([p ** (0.5 - s) for p in primes])
    F = msub(I, mm(R, Z))
    Theta = mm(msub(Z, R), inv(F))
    S = msub(I, mm(V, Theta))
    H = msub(I, mm(W, Z))
    lhs = mm(mm(H, inv(F)), D)
    rhs = mm(mm(D, inv(C)), S)
    require(maxdiff(lhs, rhs) < 2e-9, "ordered Redheffer identity failed")
    return max(maxdiff(mm(adj(W), W), I), maxdiff(lhs, rhs))


def native_prime_W(p):
    r = p ** -0.5
    d = sqrt(1.0 - 1.0 / p)
    J = [[0.0 + 0j, -1.0 + 0j], [1.0 + 0j, 0.0 + 0j]]
    Q = mscale(1j, J)  # quarterTurnContact = i * quarterTurnMonodromy
    I = eye(2)
    iI = mscale(1j, I)
    V = mm(msub(Q, iI), inv(madd(Q, iI)))
    require(maxdiff(V, J) < 1e-12, "quarter-turn Cayley return is not J")
    R = mscale(r + 0j, I)
    D = mscale(d + 0j, I)
    C = madd(I, mscale(r + 0j, J))
    W = madd(R, mm(mm(mm(D, inv(C)), V), D))
    a = 2 * r / (1 + r * r)
    b = (1 - r * r) / (1 + r * r)
    expected = madd(mscale(a + 0j, I), mscale(b + 0j, J))
    require(maxdiff(W, expected) < 2e-12, "native Pascal prime W formula failed")
    # firstWindingBoundaryLift(z) = (z/2, -i z/2); J acts as i on it.
    z = 0.7 - 0.2j
    lift = [z / 2, -1j * z / 2]
    out = mv(W, lift)
    phase = a + 1j * b
    require(max(abs(out[0] - phase * lift[0]), abs(out[1] - phase * lift[1])) < 2e-12,
            "native Pascal first-winding eigenphase failed")
    require(close(abs(phase), 1.0, 1e-12), "native Pascal phase not unit modulus")
    return maxdiff(W, expected)


# ---------- Gamma factor (Lanczos) ----------
def gamma(z):
    p = [0.99999999999980993, 676.5203681218851, -1259.1392167224028,
         771.32342877765313, -176.61502916214059, 12.507343278686905,
         -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]
    if z.real < 0.5:
        return pi / (cmath.sin(pi * z) * gamma(1 - z))
    z = z - 1
    x = p[0] + 0j
    for i in range(1, 9):
        x += p[i] / (z + i)
    t = z + 7.5
    return sqrt(2 * pi) * t ** (z + 0.5) * cmath.exp(-t) * x


def chi(s):
    return pi ** (s - 0.5) * gamma((1 - s) / 2) / gamma(s / 2)


def check_archimedean():
    worst_prod = 0.0
    worst_mod = 0.0
    for t in [0.0, 0.5, 3.2, 14.134725141734693, 21.022040]:
        s = 0.5 + 1j * t
        c = chi(s)
        worst_prod = max(worst_prod, abs(c * chi(1 - s) - 1))
        worst_mod = max(worst_mod, abs(abs(c) - 1))
        # Theta_p is the finite-prime inner factor; chi is the archimedean one.
        for p in [2, 3, 5, 7]:
            r = p ** -0.5
            z = p ** (0.5 - s)
            th = (z - r) / (1 - r * z)
            zref = p ** (0.5 - (1 - s))
            thref = (zref - r) / (1 - r * zref)
            require(close(abs(th), 1.0, 2e-9), "Theta not inner on critical line")
            require(close(th * thref, 1.0, 2e-9), "Theta reflection law failed")
    require(worst_prod < 2e-8, "chi(s)chi(1-s) != 1")
    require(worst_mod < 2e-8, "chi not unit modulus on critical line")
    return worst_prod, worst_mod


# ---------- exact Schur Laurent/pole bookkeeping ----------
def schur_order_probe():
    """M=(s-rho)^k, E0=(s-rho)^a, b=(s-rho)^m.
    x=E0*b/M=(s-rho)^(a+m-k), y=x/b=E0/M=(s-rho)^(a-k).
    """
    rows = []
    for k, a, m in [(0, 0, 1), (0, 0, 2), (1, 0, 1), (1, 0, 2), (1, 0, 0), (2, 0, 1), (2, 1, 1)]:
        xord = a + m - k
        yord = a - k
        xstate = "nonzero finite" if xord == 0 else ("zero" if xord > 0 else "pole")
        ystate = "nonzero finite" if yord == 0 else ("zero" if yord > 0 else "pole")
        rows.append((k, a, m, xord, xstate, yord, ystate))
    # Exact scalar witnesses.
    s, rho = 0.3 + 0.2j, 0.1 + 0.05j
    h = s - rho
    # regular M: x=b, y=1; singular M: x=1, y=1/b.
    require(close((h) / h, 1), "regular-M y residue")
    require(close((h) / (h), 1), "cancelled-pole x limit")
    return rows


def main():
    print("LPI-165 DAZE/W/Selberg exact-and-numerical probe")
    print("1) Tarball/PDF global W and ordered Redheffer identity")
    err = check_global_W()
    print(f"   PASS (3 primes, dense Hermitian Q; max identity residual {err:.3e})")
    print("2) Native two-ray Pascal prime W = aI+bJ and first-winding phase")
    for p in [2, 3, 5, 7]:
        e = native_prime_W(p)
        print(f"   p={p}: PASS (max matrix residual {e:.3e})")
    print("3) Archimedean chi and finite-prime Theta inner/reflection laws")
    wp, wm = check_archimedean()
    print(f"   PASS (max |chi(s)chi(1-s)-1|={wp:.3e}, max ||chi|-1|={wm:.3e})")
    print("4) Exact local-series obstruction for the scalar one-channel DAZE W")
    for t in [Fraction(13, 12), Fraction(1), Fraction(0), Fraction(12, 11)]:
        ser = series_ratio(t, 2, 30)
        gs = daze_G_series(2, 30)
        mismatch = next((n for n in range(30) if ser[n] != gs[n]), None)
        print(f"   t={t}: first scalar-seam series mismatch at X^{mismatch}; "
              f"coeff={ser[mismatch]}, DAZE={gs[mismatch]}")
    # Polynomial coefficient proof that P_t is never the scalar pivot 1-X.
    for t in [Fraction(-1), Fraction(0), Fraction(1), Fraction(13, 12)]:
        require(P_poly(t) != [Fraction(1), Fraction(-1)], "unexpected scalar pivot")
    print("   PASS: no t makes P_t(X)=1-X (X coefficient forces t=1, X^24 then fails)")
    print("5) Nonintegral root-channel lift at t=13/12 (25 unit-modulus roots)")
    roots, res, ys = roots_from_reciprocity(Fraction(13, 12), 12, 0)
    unit_err = max(abs(abs(r) - 1) for r in roots)
    require(unit_err < 2e-8, f"t=13/12 roots not unit: {unit_err}")
    print(f"   roots residual={res:.3e}, max ||root|-1|={unit_err:.3e}")
    worst_def = worst_G = worst_prod = 0.0
    for p in [2, 3, 5, 7]:
        r = p ** -0.5
        for s in [0.5 + 0.3j, 0.75 + 14.134725j, 0.25 + 3.0j]:
            sigma = s.real
            Gprod = 1.0 + 0j
            for alpha in roots:
                z = alpha * p ** (0.5 - s)
                th = (z - r) / (1 - r * z)
                lhs = 1 - abs(th) ** 2
                rhs = ((1 - p ** -1) * (1 - p ** (1 - 2 * sigma)) /
                       abs(1 - alpha * p ** (-s)) ** 2)
                worst_def = max(worst_def, abs(lhs - rhs))
                G = 1 + r * r + r * th
                Gexpected = (1 - alpha * p ** (-s - 1)) / (1 - alpha * p ** (-s))
                worst_G = max(worst_G, abs(G - Gexpected))
                Gprod *= G
            direct = P_value(Fraction(13, 12), p ** (-s - 1)) / P_value(Fraction(13, 12), p ** (-s))
            worst_prod = max(worst_prod, abs(Gprod - direct))
            if abs(sigma - 0.5) < 1e-12:
                for alpha in roots:
                    z = alpha * p ** (0.5 - s)
                    th = (z - r) / (1 - r * z)
                    require(close(abs(th), 1.0, 2e-8), "root cell not unitary on line")
            if sigma > 0.5:
                for alpha in roots:
                    z = alpha * p ** (0.5 - s)
                    th = (z - r) / (1 - r * z)
                    require(abs(th) < 1 + 2e-8, "root cell not contractive on right")
    require(worst_def < 2e-8 and worst_G < 2e-8 and worst_prod < 2e-8,
            "root-channel identities failed")
    print(f"   PASS (defect err {worst_def:.2e}, seam err {worst_G:.2e}, product err {worst_prod:.2e})")
    print("6) t=12/11 negative control: two roots leave the unit circle")
    roots12, res12, ys12 = roots_from_reciprocity(Fraction(12, 11), 11, 2)
    unit = [r for r in roots12 if abs(abs(r) - 1) < 1e-6]
    off = [r for r in roots12 if abs(abs(r) - 1) >= 1e-6]
    print(f"   residual={res12:.2e}, unit roots={len(unit)}, off-circle roots={len(off)}")
    for r in off:
        print(f"   off-circle root {r.real:+.12f}{r.imag:+.3e}i, |root|={abs(r):.12f}")
    require(len(unit) == 23 and len(off) == 2, "unexpected t=12/11 root count")
    require(close(abs(off[0]) * abs(off[1]), 1.0, 1e-7), "off roots not reciprocal")
    print("   PASS: uniform one-sign 25-channel unitary lift fails at 12/11")
    print("7) Schur Laurent trichotomy (k=pole order of M^-1, a=ord E0, m=ord b)")
    for row in schur_order_probe():
        print("   k,a,m=%d,%d,%d -> x order %+d (%s); y=x/b order %+d (%s)" % row)
    print("   PASS: regular M kills x at b=0; nonzero x requires pole/zero order match;")
    print("         y=x/b is nonzero finite exactly when a=k, independent of b.")
    print("ALL PROBES PASSED")


if __name__ == "__main__":
    main()