"""Run orda-aska's exact `spinless` (numpy) as ground truth + compare with doc ODE."""
import numpy as np


def spinless(Q, Ec, steps=6000):
    """Verbatim from verify_charge_and_spin.py (PR #102 head 9e1dea3)."""
    w, d = np.sqrt(2 / (3 * Ec)), np.sqrt(1 - Q * Q)
    r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4

    def f(z, y):                                                    # phi = sinh(z)
        p, q2 = np.sinh(z), Q * Q * np.exp(-2 * y[0])
        E, K = Ec * np.sin(w * p)**2, -np.sin(2 * w * p) / (2 * w)
        N = 1 / (1.5 * y[1]**2 + E / 2 + q2)
        return np.array([N * (2 * K / 3 - y[1]), -K * N * y[1] + (1 - 1.5 * E * N) / 3 - N * q2]) * np.cosh(z)
    h = np.arcsinh(min(4 * (9 * Ec * d / (1 - d)**3)**.25, np.pi / 2 / w)) / steps
    y, z, u = np.array([2 * np.log(r), np.sqrt((2 / r**2 - 2 * Q * Q / r**4) / 1.5)]), 0., []
    while len(u) < 40 or u[-1] < u[-5]:
        k1 = f(z, y)
        k2 = f(z + h / 2, y + h / 2 * k1)
        k3 = f(z + h / 2, y + h / 2 * k2)
        y, z = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + f(z + h, y + h * k3)), z + h
        u.append(y[0])
        if len(u) > 200000:
            break
    k = int(np.argmin(u))
    x = np.arange(k - 2, k + 3)
    p = np.polyfit(x - k, np.array(u)[x] - u[k], 4)
    t = 0.
    for _ in range(20):
        t -= np.polyval(np.polyder(p), t) / np.polyval(np.polyder(p, 2), t)
    return u[k] + np.polyval(p, t) - 2 * np.log(1 - d), np.array(u), z


def next_order():
    """Verbatim from verify_charge_and_spin.py."""
    for Q in (.5, .9, .99):
        d = np.sqrt(1 - Q * Q)
        c1, k = d / (1 - d)**3, []
        for e in (1e-3, 10**-3.5):
            k.append((spinless(Q, c1 / e**2)[0] / (2 / 3 * e) - 1) / e)
        slope, want = (k[1] - k[0]) / np.log(10), (3 * d - 1) / (24 * d)
        print("next order without spin, Q = %g: kappa = %.4f at E_c/c1 = 1e6 and %.4f at 1e7; per unit of ln E_c %.4f, derived %.4f" % (Q, *k, slope, want))


if __name__ == "__main__":
    next_order()
    # also kappa at 1e4..1e8 for Q=0.5
    for Q in (.5, .9, .99):
        d = np.sqrt(1 - Q * Q)
        c1 = d / (1 - d)**3
        for E in (1e4, 1e5, 1e6, 1e7, 1e8):
            lnA, u, zend = spinless(Q, c1 * E)
            eps = np.sqrt(c1 / (c1 * E))
            kap = (lnA / (2 / 3 * eps) - 1) / eps
            print("Q=%g E_c/c1=%.0e lnA=%.10e (2/3)eps=%.10e kappa=%.6f npts=%d zend=%.3f" % (Q, E, lnA, 2/3*eps, kap, len(u), zend))
