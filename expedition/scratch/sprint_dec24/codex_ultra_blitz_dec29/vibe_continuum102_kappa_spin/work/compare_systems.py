"""Compare kappa from (a) the code's spinless 2-ODE system and (b) the doc's 1-ODE
du/dphi = sqrt(2E/3)[sqrt(1+V/E) - sqrt(1-E/Ec)]/(3E/2 + V + Q^2/R^4), R^2 = rm^2 e^u.
Also (c) a variant with the opposite sign of the K term, to identify conventions."""
from mpmath import mp, mpf, sqrt, sin, cos, log, exp, sinh, cosh, asinh, matrix, lu_solve

mp.dps = 40


def polyfit5(xs, ys):
    n = 5
    A = matrix(n, n)
    for i in range(n):
        for j in range(n):
            A[i, j] = xs[i] ** (4 - j)
    b = matrix([ys[i] for i in range(n)])
    c = lu_solve(A, b)
    return [c[i] for i in range(n)]


def polyval(c, x):
    r = mpf(0)
    for a in c:
        r = r * x + a
    return r


def polyder(c):
    n = len(c) - 1
    return [(n - i) * c[i] for i in range(n)]


def refine_min(us):
    k = min(range(len(us)), key=lambda i: us[i])
    if k < 2 or k > len(us) - 3:
        return us[k]
    xs = [mpf(i - k) for i in range(k - 2, k + 3)]
    ys = [us[i] - us[k] for i in range(k - 2, k + 3)]
    coeffs = polyfit5(xs, ys)
    t = mpf(0)
    for _ in range(30):
        t = t - polyval(polyder(coeffs), t) / polyval(polyder(polyder(coeffs)), t)
    return us[k] + polyval(coeffs, t)


def spinless_kappa(Q, Eover, steps=6000):
    """Code's 2-ODE system, integrated in z like the original."""
    Q, Eover = mpf(Q), mpf(Eover)
    d = sqrt(1 - Q * Q)
    c1 = d / (1 - d) ** 3
    Ec = c1 * Eover
    w = sqrt(2 / (3 * Ec))
    r = (3 + sqrt(9 - 8 * Q * Q)) / 4
    rm = 1 - d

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
    while len(us) < 40 or us[-1] < us[-5]:
        k1 = f(z, y0, sig)
        k2 = f(z + h / 2, y0 + h / 2 * k1[0], sig + h / 2 * k1[1])
        k3 = f(z + h / 2, y0 + h / 2 * k2[0], sig + h / 2 * k2[1])
        k4 = f(z + h, y0 + h * k3[0], sig + h * k3[1])
        y0 = y0 + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        sig = sig + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        z = z + h
        us.append(y0)
        if len(us) > 400000:
            break
    lnA = refine_min(us) - 2 * log(rm)
    eps = sqrt(c1 / Ec)
    return (lnA / (mpf(2) / 3 * eps) - 1) / eps


def doc_kappa(Q, Eover, steps=20000, sign=+1):
    """Doc's 1-ODE for u = ln(R^2/rm^2). sign=+1: as printed; sign=-1: K term flipped."""
    Q, Eover = mpf(Q), mpf(Eover)
    d = sqrt(1 - Q * Q)
    c1 = d / (1 - d) ** 3
    Ec = c1 * Eover
    w = sqrt(2 / (3 * Ec))
    rm = 1 - d
    r0 = (3 + sqrt(9 - 8 * Q * Q)) / 4

    def f(phi, u):
        R2 = rm * rm * exp(u)
        V = 2 / R2 - 2 * Q * Q / (R2 * R2)
        E = Ec * sin(w * phi) ** 2
        if E <= 0:
            # limit phi->0: sqrt(2E/3)*sqrt(1+V/E) -> sqrt(2V/3); second term -> 0
            num = sqrt(2 * V / 3) if V > 0 else -sqrt(-2 * V / 3)
            den = mpf("1.5") * E + V + Q * Q / (R2 * R2)
            return num / den
        num = sqrt(2 * E / 3) * (sqrt(1 + V / E) - sign * sqrt(1 - E / Ec))
        den = mpf("1.5") * E + V + Q * Q / (R2 * R2)
        return num / den

    phi_star = (9 * Ec * c1) ** mpf("0.25")
    # integrate in phi with RK4, adaptive: uniform h = phi_star/steps up to 3*phi_star
    h = 3 * phi_star / steps
    u = 2 * log(r0 / rm)
    phi = mpf(0)
    us = []
    umin = u
    rising = 0
    prev = u
    for i in range(steps * 3):
        k1 = f(phi, u)
        k2 = f(phi + h / 2, u + h / 2 * k1)
        k3 = f(phi + h / 2, u + h / 2 * k2)
        k4 = f(phi + h, u + h * k3)
        u = u + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        phi = phi + h
        us.append(u)
        if u < umin:
            umin = u
        if u > prev:
            rising += 1
            if rising > 200:
                break
        else:
            rising = 0
        prev = u
    lnA = refine_min(us)
    eps = sqrt(c1 / Ec)
    return (lnA / (mpf(2) / 3 * eps) - 1) / eps


if __name__ == "__main__":
    for Q in ("0.5", "0.9", "0.99"):
        print("Q =", Q)
        for E in ("1e4", "1e5", "1e6", "1e7"):
            ka = spinless_kappa(Q, E)
            kb = doc_kappa(Q, E, sign=+1)
            kc = doc_kappa(Q, E, sign=-1)
            print("  E_c/c1=%s  code=%s  doc(+)=%s  doc(-)=%s" %
                  (E, mp.nstr(ka, 8), mp.nstr(kb, 8), mp.nstr(kc, 8)))
