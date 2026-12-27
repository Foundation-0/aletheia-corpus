"""Symbolic identities and finite exact regression cases for the derivative."""
import json
import random
import sys

import sympy as sp

R = sp.Rational
ok = {}


def zero(name, *ex):
    ok[name] = all(sp.simplify(sp.expand(e)) == 0 for e in ex)


x, y, s, eps, a, r, g, u, n0, V, b, G, q, ch = sp.symbols('x y s eps a r gamma u n0 V b G q chi', positive=True)
xr, yr = sp.symbols('xr yr', real=True)
# T1: on |i|=I the normal-cone multiplier removes exactly the outward part of the drive W
i1, i2, w1, w2 = sp.symbols('i1 i2 w1 w2', real=True)
I2 = i1 ** 2 + i2 ** 2
out = i1 * w1 + i2 * w2
zero('T1_radial_velocity_vanishes', i1 * (w1 - i1 * out / I2) + i2 * (w2 - i2 * out / I2))
zero('T1_Cauchy', I2*(w1*w1+w2*w2)-out**2-(i1*w2-i2*w1)**2)
# T2: amplitude restoring term, w = x + j y, s = |w|^2
S = xr ** 2 + yr ** 2
w = xr + sp.I * yr
N = (1 - (1 + w) * (1 + sp.conjugate(w))) * (1 + w)
zero('T2_amplitude_supply', sp.re(sp.expand(sp.conjugate(w) * N)) + (2 * xr + S) * (xr + S))
zero('T2_cubic_completion', 2 * xr ** 2 + 3 * xr * s + s ** 2 - (2 * (1 - eps) * xr ** 2 + 2 * eps * (xr + 3 * s / (4 * eps)) ** 2 - (9 / (8 * eps) - 1) * s ** 2))
zero('T2_remainder', sp.expand(N + 2 * xr + S + (2 * xr + S) * w))
zero('T2_worst_amplitude_supply', -(2 * xr ** 2 + 3 * xr * s + s ** 2) - (s ** 2 / 8 - 2 * (xr + 3 * s / 4) ** 2))
# retraction: chi = gamma u/(1+gamma u), u = n - n0 > 0, is at most gamma n/(1+sqrt(gamma n0))^2
zero('T2_retraction_sector', (u + n0) * (1 + g * u) - (1 + sp.sqrt(g * n0)) ** 2 * u - (sp.sqrt(g) * u - sp.sqrt(n0)) ** 2)
zero('T2_retraction_supply', sp.re(sp.expand(sp.conjugate(w) * (-sp.I * q * ch * (1 + w)))) + q * ch * yr)
# T3: power received over one line, |v_j| = u, and its maximiser; lossless witness attains V^2/X
zero('T3_line_completion', V * u * b - G * u ** 2 - (V ** 2 * b ** 2 / (4 * G) - G * (u - V * b / (2 * G)) ** 2))
X = sp.symbols('X', positive=True)
zero('T3_lossless_witness', sp.re(V * sp.conjugate((sp.I * V - V) / (sp.I * X))) - V ** 2 / X)


# Universal pairing identity, including the inverse defect. Finite exact
# complex instances below also test the mapping from matrices to pairings.
f,p,z,defect,nd,nv,cross,gain = sp.symbols("f p z defect nd nv cross gain",real=True)
zero('T2_storage_pairings',gain-p+(1-a)*(p-f-nd)-a*(cross+z-p-defect-nv)
     -(gain-(1-a)*f-a*z+a*defect-a*cross-(1-a)*nd+a*nv))
zero('T2_Young', (x*eps-y)**2-(eps**2*x*x+y*y-2*eps*x*y))
def cq(rnd):
    return R(rnd.randint(-9, 9), rnd.randint(1, 7)) + sp.I * R(rnd.randint(-9, 9), rnd.randint(1, 7))


def identity(n, seed):
    rnd = random.Random(seed)
    M = lambda m: sp.Matrix(n, m, lambda *_: cq(rnd))
    pos = lambda: sp.diag(*[R(rnd.randint(1, 9), rnd.randint(1, 9)) for _ in range(n)])
    D, T, H, Am = M(n) + 12 * sp.eye(n), pos(), pos(), pos()
    io, e, d, nu = M(1), M(1), M(1), M(1)
    E0, k, Y = D * io, R(rnd.randint(1, 8), 9), M(n)
    qc = pos() * sp.I * sp.diag(*[R(rnd.randint(0, 5), 5) for _ in range(n)])
    E = E0 + e
    sig = sp.diag(*[io[t] / E0[t] for t in range(n)])
    Nl = sp.Matrix(n, 1, lambda t, _: Am[t, t] * (1 - sp.expand(E[t] * sp.conjugate(E[t])) / sp.expand(E0[t] * sp.conjugate(E0[t]))) * E[t])
    de = H * (sig * e - d + Nl - qc * E)
    dd = T.inv() * (E - D * (io + d) - nu)
    ip = lambda p, q_: sp.re(sp.expand((p.H * q_)[0]))
    lhs = ip(H.inv() * e, de) + (1 - k) * ip(T * d, dd) - k * ip(de, Y * T * d) - k * ip(e, Y * T * dd)
    rhs = (ip(e, sig * e) + ip(e, Nl) - (1 - k) * ip(d, D * d) - k * ip(e, Y * e) - k * ip(de, Y * T * d)
           - (1 - k) * ip(d, nu) + k * ip(e, Y * nu) - ip(e, qc * E) + k * ip(e,(Y*D-sp.eye(n))*d))
    return sp.simplify(lhs - rhs) == 0


ok['T2_exact_examples_n1_to_n3'] = all(identity(n, 10 * n + t) for n, t in ((1, 0), (1, 1), (2, 0), (2, 1), (3, 0)))
if __name__ == '__main__':
    json.dump(ok, sys.stdout)
    sys.exit(0 if all(ok.values()) else 1)
