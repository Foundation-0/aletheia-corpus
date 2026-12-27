"""Usage: find_certificates.py OUT.json [network] [workers].  Float search for certificate parameters (needs numpy).  Not trusted: every result is re-proved by certificate.check."""
import cmath
import json
import math
import os
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from fractions import Fraction as F
from multiprocessing import Pool

os.environ['OPENBLAS_NUM_THREADS'] = os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np

import certificate as C
import grid

rat = lambda x, d=6: str(F(float('%.*g' % (d, x))).limit_denominator(10 ** 12))


def pd(M, s=1e-7):
    return np.linalg.eigvalsh(np.array(M))[0] > s


def post_eq(fp, D0):
    """equilibrium after a trip with the pre-fault LOCAL set-points"""
    n, eta, S = fp['n'], fp['eta'], fp['S']

    def f(x):
        E = [complex(x[2 * k], x[2 * k + 1]) for k in range(n)]
        A = np.array(D0) + 1j * x[-1] * np.diag(fp['tau'])
        io = np.linalg.solve(A, np.array(E))
        G = [(fp['cset'][k] + 10 * S[k] * (1 - abs(E[k]) ** 2 / fp['r2'][k]) - 1j * x[-1] / eta[k]) * E[k] - io[k] for k in range(n)]
        return [z for a in G for z in (a.real, a.imag)] + [E[0].imag * fp['E'][0].real - E[0].real * fp['E'][0].imag]
    x, res = grid.newton(f, [z for e in fp['E'] for z in (e.real, e.imag)] + [0.0], tol=1e-12)
    E = np.array([complex(x[2 * k], x[2 * k + 1]) for k in range(n)])
    E = E * cmath.exp(-1j * cmath.phase(sum(np.conj(np.array(fp['E'])) * E / np.array(eta))))
    return np.linalg.solve(np.array(D0) + 1j * x[-1] * np.diag(fp['tau']), E), x[-1], res


def job(a):
    name, load, trip, gam = a
    net = C.raw_network(name, load)
    g = grid.Grid(name, load)
    i, v, res = grid.dispatch_prop(g.z()[0], g.Imax)
    s = lambda z: [str(C.dec(z.real, 14)), str(C.dec(z.imag, 14))]
    rot = cmath.exp(1j * grid.PHI)
    cert = dict(net=net, trip=list(trip), Omega='0', gamma=str(gam), iota_pre=[s(rot * z) for z in i])
    pre = C.plant(net, (), [C.Q(F(a), F(b)) for a, b in cert['iota_pre']], F(0))
    if trip:
        fp = C.to_float(pre)
        D0 = C.to_float(C.plant(net, trip, [C.Q(F(a), F(b)) for a, b in cert['iota_pre']], F(0)))['D']
        io, Om, res = post_eq(fp, D0)
        if res > 1e-9:
            return a, 'no post-trip equilibrium'
        cert.update(Omega=str(C.dec(Om, 14)), iota=[s(z) for z in io])
    pre, p = C.rebuild(cert)
    if min(I * I - C.ab2(z) for I, z in zip(p['I'], p['io'])) <= 0:
        return a, 'post-trip equilibrium saturated'
    f = C.to_float(p)
    dist = [math.sqrt(C.ab2(a - b)) for a, b in zip(pre['E'], p['E'])]
    m = float(C.m_bound(F(gam), C.N0))
    best = None
    for kap in (.03, .05, .08, .12, .16, .2, .25, .3, .4):
        YT = np.array(f['Y']) @ np.diag(f['tau']) @ np.array(f['Y']).conj().T
        eh = np.sqrt(np.array(f['eta']))
        zeta = float('%.3g' % (1.01 * kap ** 2 / (1 - kap) * np.linalg.eigvalsh(eh[:, None] * YT * eh)[-1] + 1e-6))
        for eps in (.5, .8, .95):
            for th in (.001, .01, .1):
                def ok(c):
                    sl, PH, G, x = C.assemble(f, kap, c, eps, th, .05, zeta, m)
                    return min(sl) > 0 and pd(G)
                lo, hi = math.log(best[0]) + .02 if best else -16., 2.
                if not ok(math.exp(lo)):
                    continue
                for _ in range(9):
                    md = (lo + hi) / 2
                    lo, hi = (md, hi) if ok(math.exp(md)) else (lo, md)
                best = (math.exp(lo), kap, eps, th, zeta)
    if not best:
        return a, 'no certificate'
    c, kap, eps, th, zeta = best
    lo, hi = .05, 50.
    for _ in range(12):
        md = math.sqrt(lo * hi)
        sl, PH, G, x = C.assemble(f, kap, c * .99, eps, th, md, zeta, m)
        lo, hi = (md, hi) if pd(G) else (lo, md)
    cert.update(kappa=rat(kap), c=rat(c * .99, 4), eps=rat(eps), theta=rat(th), zeta=rat(zeta), lam=rat(lo * .98, 3))
    x = C.assemble(f, kap, float(F(cert['c'])), eps, th, lo * .98, zeta, m)[3]
    t = 0
    while C.clearing(f, x, kap, float(F(cert['c'])) * (1 - 1e-9), dist, (t + 1) * 1e-4):
        t += 1
    cert['t_clear'] = str(F(t, 10000))
    cert.update(C.claims(pre, p))
    return a, cert


JOBS = [(n, l, t, g) for n, ts in (('tri3', ((), (0,))), ('case9', ((), (5,))), ('case14', ((), (3,))), ('case39', ((), (23,), (23, 30))))
        for t in ts for l in (.6, .8, .9) for g in (0, 5)]
if __name__ == '__main__':
    jobs = [j for j in JOBS if len(sys.argv) < 3 or j[0] == sys.argv[2]]
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 8) as P:
        R = P.map(job, jobs, chunksize=1)
    good, bad = [], []
    for a, c in R:
        (bad.append([a[0], a[1], list(a[2]), a[3], c]) if isinstance(c, str) else good.append(c))
        print(a, c if isinstance(c, str) else {k: float(F(c[k])) for k in ('kappa', 'c', 'eps', 'theta', 'lam', 't_clear')}, flush=True)
    json.dump(dict(certificates=good, not_certified=bad), open(sys.argv[1], 'w'), indent=0)
