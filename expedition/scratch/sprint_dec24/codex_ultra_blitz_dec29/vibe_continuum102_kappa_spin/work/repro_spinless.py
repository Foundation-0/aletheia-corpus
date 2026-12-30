"""High-precision reproduction of orda-aska's `spinless` ODE system (a=0).

Primary source: verify_charge_and_spin.py::spinless on PR #102 head (9e1dea3).
System (phi independent variable, y0 = ln R^2, sig = y1 = 2s):
  w = sqrt(2/(3 Ec)); E = Ec sin^2(w phi); K = -sin(2 w phi)/(2 w)
  q2 = Q^2 exp(-2 y0) = Q^2/R^4
  N = 1/(1.5 sig^2 + E/2 + q2)
  dy0/dphi = N (2K/3 - sig)
  dsig/dphi = -K N sig + (1 - 1.5 E N)/3 - N q2
init: y0 = 2 ln r_start, r_start = (3+sqrt(9-8Q^2))/4,
      sig0 = sqrt((2/r^2 - 2Q^2/r^4)/1.5)
ln(A_min/A_-) = min(y0) - 2 ln(1-d), d = sqrt(1-Q^2).
"""
import sys
from mpmath import mp, mpf, sqrt, sin, cos, log, exp, findroot

mp.dps = 60


def spinless_min(Q, Ec, rtol=mpf("1e-40")):
    Q, Ec = mpf(Q), mpf(Ec)
    w = sqrt(2 / (3 * Ec))
    d = sqrt(1 - Q * Q)
    r0 = (3 + sqrt(9 - 8 * Q * Q)) / 4
    y0 = 2 * log(r0)
    sig = sqrt((2 / r0**2 - 2 * Q * Q / r0**4) / mpf("1.5"))

    def rhs(phi, y0, sig):
        E = Ec * sin(w * phi) ** 2
        K = -sin(2 * w * phi) / (2 * w)
        q2 = Q * Q * exp(-2 * y0)
        N = 1 / (mpf("1.5") * sig * sig + E / 2 + q2)
        return (N * (2 * K / 3 - sig),
                -K * N * sig + (1 - mpf("1.5") * E * N) / 3 - N * q2,
                E, K, N, q2)

    # integrate with RK4, adaptive-ish: fixed small steps in phi, refine near min
    # phi scale of bounce: phi* ~ (9 Ec c1)^{1/4}; c1 = d/(1-d)^3
    c1 = d / (1 - d) ** 3
    phi_star = (9 * Ec * c1) ** mpf("0.25")
    # integrate from 0 to ~4*phi_star with steps ~ phi_star/2000, then locate min
    nsteps = 4000
    h = 4 * phi_star / nsteps
    phi = mpf(0)
    traj = [(phi, y0, sig)]
    umin = y0
    phimin = phi
    prev_u = y0
    rising = 0
    for i in range(nsteps):
        k1 = rhs(phi, y0, sig)
        k2 = rhs(phi + h / 2, y0 + h / 2 * k1[0], sig + h / 2 * k1[1])
        k3 = rhs(phi + h / 2, y0 + h / 2 * k2[0], sig + h / 2 * k2[1])
        k4 = rhs(phi + h, y0 + h * k3[0], sig + h * k3[1])
        y0n = y0 + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        sign = sig + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        phi = phi + h
        y0, sig = y0n, sign
        traj.append((phi, y0, sig))
        if y0 < umin:
            umin, phimin = y0, phi
        if y0 > prev_u:
            rising += 1
            if rising > 50 and phi > 1.5 * phimin:
                break
        else:
            rising = 0
        prev_u = y0
    # refine minimum by golden section on interpolation? use fine re-integration
    # around phimin with tiny steps
    h2 = h / 50
    # re-integrate from a bit before phimin
    i0 = max(0, int(phimin / h) - 100)
    phi = traj[i0][0]
    y0, sig = traj[i0][1], traj[i0][2]
    best = (y0, phi)
    for i in range(300):
        k1 = rhs(phi, y0, sig)
        k2 = rhs(phi + h2 / 2, y0 + h2 / 2 * k1[0], sig + h2 / 2 * k1[1])
        k3 = rhs(phi + h2 / 2, y0 + h2 / 2 * k2[0], sig + h2 / 2 * k2[1])
        k4 = rhs(phi + h2, y0 + h2 * k3[0], sig + h2 * k3[1])
        y0 = y0 + h2 / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        sig = sig + h2 / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        phi = phi + h2
        if y0 < best[0]:
            best = (y0, phi)
        if y0 > best[0] + mpf("1e-30") and phi > best[1] + 20 * h2:
            break
    lnA = best[0] - 2 * log(1 - d)
    return lnA, best[1], c1, traj


def kappa_of(Q, Ec_over_c1):
    Q = mpf(Q)
    d = sqrt(1 - Q * Q)
    c1 = d / (1 - d) ** 3
    Ec = c1 * mpf(Ec_over_c1)
    lnA, phimin, c1b, traj = spinless_min(Q, Ec)
    eps = sqrt(c1 / Ec)
    kap = (lnA / (mpf(2) / 3 * eps) - 1) / eps
    return lnA, kap, eps, phimin


if __name__ == "__main__":
    for Q in ("0.5", "0.9", "0.99"):
        d = sqrt(1 - mpf(Q) ** 2)
        S = (3 * d - 1) / (24 * d)
        row = []
        for E in ("1e4", "1e5", "1e6", "1e7", "1e8"):
            lnA, kap, eps, phimin = kappa_of(Q, E)
            row.append((E, kap))
        print("Q=%s d=%s S_log=%s" % (Q, mp.nstr(d, 10), mp.nstr(S, 10)))
        for E, kap in row:
            print("   E_c/c1=%s kappa=%s" % (E, mp.nstr(kap, 12)))
        # slope between 1e6 and 1e7
        k6 = dict(row)["1e6"]
        k7 = dict(row)["1e7"]
        slope = (k7 - k6) / log(10)
        print("   slope per ln10 (1e6->1e7): %s  derived S*ln10=%s" %
              (mp.nstr(slope, 8), mp.nstr(S * log(10), 8)))
