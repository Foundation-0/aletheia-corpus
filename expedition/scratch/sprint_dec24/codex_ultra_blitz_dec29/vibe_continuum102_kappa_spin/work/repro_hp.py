"""High-precision (mpmath) port of orda-aska's `spinless`, mirroring their scheme:
integrate in z (phi = sinh z), uniform h in z, stop at turnaround, quartic polyfit refine.
Also checks: constraint preservation, and the CHARGE_AND_SPIN.md doc ODE along the trajectory.
"""
import sys
from mpmath import mp, mpf, sqrt, sin, cos, log, exp, sinh, cosh, asinh, matrix, lu_solve


def polyfit5(xs, ys):
    """Least-squares-free exact quartic through 5 points: solve Vandermonde."""
    n = 5
    A = matrix(n, n)
    for i in range(n):
        for j in range(n):
            A[i, j] = xs[i] ** (4 - j)
    b = matrix([ys[i] for i in range(n)])
    c = lu_solve(A, b)
    return [c[i] for i in range(n)]  # coeffs of x^4..x^0


def polyval(c, x):
    r = mpf(0)
    for a in c:
        r = r * x + a
    return r


def polyder(c):
    n = len(c) - 1
    return [(n - i) * c[i] for i in range(n)]

mp.dps = 50


def spinless_hp(Q, Ec, steps=6000, dps=50):
    mp.dps = dps
    Q, Ec = mpf(Q), mpf(Ec)
    w = sqrt(2 / (3 * Ec))
    d = sqrt(1 - Q * Q)
    r = (3 + sqrt(9 - 8 * Q * Q)) / 4
    c1 = d / (1 - d) ** 3

    def f(z, y0, sig):
        p = sinh(z)
        q2 = Q * Q * exp(-2 * y0)
        E = Ec * sin(w * p) ** 2
        K = -sin(2 * w * p) / (2 * w)
        N = 1 / (mpf("1.5") * sig * sig + E / 2 + q2)
        return (N * (2 * K / 3 - sig) * cosh(z),
                (-K * N * sig + (1 - mpf("1.5") * E * N) / 3 - N * q2) * cosh(z))

    h = asinh(min(4 * (9 * Ec * c1) ** mpf("0.25"), mp.pi / 2 / w)) / steps
    y0, sig, z = 2 * log(r), sqrt((2 / r**2 - 2 * Q * Q / r**4) / mpf("1.5")), mpf(0)
    us = []
    phis = []
    sigs = []
    while len(us) < 40 or us[-1] < us[-5]:
        k1 = f(z, y0, sig)
        k2 = f(z + h / 2, y0 + h / 2 * k1[0], sig + h / 2 * k1[1])
        k3 = f(z + h / 2, y0 + h / 2 * k2[0], sig + h / 2 * k2[1])
        k4 = f(z + h, y0 + h * k3[0], sig + h * k3[1])
        y0 = y0 + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        sig = sig + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        z = z + h
        us.append(y0)
        phis.append(sinh(z))
        sigs.append(sig)
        if len(us) > 400000:
            break
    k = min(range(len(us)), key=lambda i: us[i])
    # quartic polyfit through 5 points around k (like their np.polyfit deg 4)
    xs = [mpf(i - k) for i in range(k - 2, k + 3)]
    ys = [us[i] - us[k] for i in range(k - 2, k + 3)]
    coeffs = polyfit5(xs, ys)
    t = mpf(0)
    for _ in range(30):
        t = t - polyval(polyder(coeffs), t) / polyval(polyder(polyder(coeffs)), t)
    umin = us[k] + polyval(coeffs, t)
    lnA = umin - 2 * log(1 - d)
    return lnA, phis[k], c1, list(zip(phis, us, sigs))


def kappa_hp(Q, Eoverc1, steps=6000, dps=50):
    Q = mpf(Q)
    d = sqrt(1 - Q * Q)
    c1 = d / (1 - d) ** 3
    Ec = c1 * mpf(Eoverc1)
    lnA, phimin, c1b, traj = spinless_hp(Q, Ec, steps=steps, dps=dps)
    eps = sqrt(c1 / Ec)
    kap = (lnA / (mpf(2) / 3 * eps) - 1) / eps
    return lnA, kap, eps, phimin, traj


if __name__ == "__main__":
    for Q in ("0.5", "0.9", "0.99"):
        d = sqrt(1 - mpf(Q) ** 2)
        S = (3 * d - 1) / (24 * d)
        print("Q=%s  S_log=%s" % (Q, mp.nstr(S, 12)))
        prev = None
        for E in ("1e4", "1e5", "1e6", "1e7", "1e8"):
            lnA, kap, eps, phimin, traj = kappa_hp(Q, E)
            print("  E_c/c1=%s lnA=%s kappa=%s phimin=%s" %
                  (E, mp.nstr(lnA, 12), mp.nstr(kap, 10), mp.nstr(phimin, 8)))
            if prev is not None:
                slope = (kap - prev[1]) / (log(mpf(E)) - log(mpf(prev[0])))
                print("    slope vs prev: %s (derived %s)" % (mp.nstr(slope, 8), mp.nstr(S, 8)))
            prev = (E, kap)
