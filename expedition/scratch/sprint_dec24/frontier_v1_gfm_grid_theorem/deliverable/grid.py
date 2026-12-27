"""Network data (3-, 9-, 14-, 39-bus), dispatch, stress scenarios and the driver of gfm_kernel.c."""
import cmath
import ctypes
import math
import os
import random

os.environ['OPENBLAS_NUM_THREADS'] = os.environ['OMP_NUM_THREADS'] = '1'        # one BLAS thread per worker
import numpy as np

D, I32 = ctypes.c_double, ctypes.c_int
NM, NB, NL, W0 = 16, 48, 80, 377.0
_K = None


def load_kernel(path):
    global _K
    _K = ctypes.CDLL(path)


def kernel():
    return _K


PHI = math.atan2(60, 11)            # rational rotation: cos = 11/61, sin = 60/61
# Fixed comparison settings. No optimality or tuning parity is assumed.
TUNED = {
    'droop': dict(ctrl=0, mp=.003, mq=.1, wc=31.4),
    'dvoc': dict(ctrl=1, mp=.01, alpha=2., phi=math.pi / 2),
    'dvoc_stiff': dict(ctrl=1, mp=.003, alpha=10., phi=math.pi / 2),
    'spro': dict(ctrl=2, mp=.003, alpha=10., phi=PHI, gam=5., n0=.1),
    'spro_nofilter': dict(ctrl=2, mp=.003, alpha=10., phi=PHI, gam=5., n0=.1, wf=0.),   # exactly the model of Theorem 2
    'spro_noretract': dict(ctrl=2, mp=.003, alpha=10., phi=PHI, gam=0., n0=.1),         # ablation
}
CASES = {
    'tri3': dict(
        load={1: (60, 20), 2: (90, 30), 3: (50, 25)}, shunt={}, nbus=3, gen={1: 80, 2: 60, 3: 70},
        branch=[(1, 2, 0.02, 0.10, 0.02, 1), (2, 3, 0.10, 0.08, 0.01, 1), (1, 3, 0.03, 0.20, 0.02, 1)]),
    'case9': dict(
        load={5: (90, 30), 7: (100, 35), 9: (125, 50)},
        shunt={}, nbus=9,
        gen={1: 72.3, 2: 163, 3: 85},
        branch=[(1, 4, 0, 0.0576, 0, 1), (4, 5, 0.017, 0.092, 0.158, 1), (5, 6, 0.039, 0.17, 0.358, 1),
                (3, 6, 0, 0.0586, 0, 1), (6, 7, 0.0119, 0.1008, 0.209, 1), (7, 8, 0.0085, 0.072, 0.149, 1),
                (8, 2, 0, 0.0625, 0, 1), (8, 9, 0.032, 0.161, 0.306, 1), (9, 4, 0.01, 0.085, 0.176, 1)]),
    'case14': dict(
        load={2: (21.7, 12.7), 3: (94.2, 19), 4: (47.8, -3.9), 5: (7.6, 1.6), 6: (11.2, 7.5), 9: (29.5, 16.6), 10: (9, 5.8), 11: (3.5, 1.8), 12: (6.1, 1.6), 13: (13.5, 5.8), 14: (14.9, 5)},
        shunt={9: 19}, nbus=14,
        gen={1: 120, 2: 50, 3: 40, 6: 30, 8: 30},
        branch=[(1, 2, 0.01938, 0.05917, 0.0528, 1), (1, 5, 0.05403, 0.22304, 0.0492, 1), (2, 3, 0.04699, 0.19797, 0.0438, 1),
                (2, 4, 0.05811, 0.17632, 0.034, 1), (2, 5, 0.05695, 0.17388, 0.0346, 1), (3, 4, 0.06701, 0.17103, 0.0128, 1),
                (4, 5, 0.01335, 0.04211, 0, 1), (4, 7, 0, 0.20912, 0, 0.978), (4, 9, 0, 0.55618, 0, 0.969),
                (5, 6, 0, 0.25202, 0, 0.932), (6, 11, 0.09498, 0.1989, 0, 1), (6, 12, 0.12291, 0.25581, 0, 1),
                (6, 13, 0.06615, 0.13027, 0, 1), (7, 8, 0, 0.17615, 0, 1), (7, 9, 0, 0.11001, 0, 1),
                (9, 10, 0.03181, 0.0845, 0, 1), (9, 14, 0.12711, 0.27038, 0, 1), (10, 11, 0.08205, 0.19207, 0, 1),
                (12, 13, 0.22092, 0.19988, 0, 1), (13, 14, 0.17093, 0.34802, 0, 1)]),
    'case39': dict(
        load={1: (97.6, 44.2), 3: (322, 2.4), 4: (500, 184), 7: (233.8, 84), 8: (522, 176.6), 9: (6.5, -66.6), 12: (8.53, 88), 15: (320, 153), 16: (329, 32.3), 18: (158, 30), 20: (680, 103), 21: (274, 115), 23: (247.5, 84.6), 24: (308.6, -92.2), 25: (224, 47.2), 26: (139, 17), 27: (281, 75.5), 28: (206, 27.6), 29: (283.5, 26.9), 31: (9.2, 4.6), 39: (1104, 250)},
        shunt={}, nbus=39,
        gen={30: 250, 31: 677.871, 32: 650, 33: 632, 34: 508, 35: 650, 36: 560, 37: 540, 38: 830, 39: 1000},
        branch=[(1, 2, 0.0035, 0.0411, 0.6987, 1), (1, 39, 0.001, 0.025, 0.75, 1), (2, 3, 0.0013, 0.0151, 0.2572, 1),
                (2, 25, 0.007, 0.0086, 0.146, 1), (2, 30, 0, 0.0181, 0, 1.025), (3, 4, 0.0013, 0.0213, 0.2214, 1),
                (3, 18, 0.0011, 0.0133, 0.2138, 1), (4, 5, 0.0008, 0.0128, 0.1342, 1), (4, 14, 0.0008, 0.0129, 0.1382, 1),
                (5, 6, 0.0002, 0.0026, 0.0434, 1), (5, 8, 0.0008, 0.0112, 0.1476, 1), (6, 7, 0.0006, 0.0092, 0.113, 1),
                (6, 11, 0.0007, 0.0082, 0.1389, 1), (6, 31, 0, 0.025, 0, 1.07), (7, 8, 0.0004, 0.0046, 0.078, 1),
                (8, 9, 0.0023, 0.0363, 0.3804, 1), (9, 39, 0.001, 0.025, 1.2, 1), (10, 11, 0.0004, 0.0043, 0.0729, 1),
                (10, 13, 0.0004, 0.0043, 0.0729, 1), (10, 32, 0, 0.02, 0, 1.07), (12, 11, 0.0016, 0.0435, 0, 1.006),
                (12, 13, 0.0016, 0.0435, 0, 1.006), (13, 14, 0.0009, 0.0101, 0.1723, 1), (14, 15, 0.0018, 0.0217, 0.366, 1),
                (15, 16, 0.0009, 0.0094, 0.171, 1), (16, 17, 0.0007, 0.0089, 0.1342, 1), (16, 19, 0.0016, 0.0195, 0.304, 1),
                (16, 21, 0.0008, 0.0135, 0.2548, 1), (16, 24, 0.0003, 0.0059, 0.068, 1), (17, 18, 0.0007, 0.0082, 0.1319, 1),
                (17, 27, 0.0013, 0.0173, 0.3216, 1), (19, 20, 0.0007, 0.0138, 0, 1.06), (19, 33, 0.0007, 0.0142, 0, 1.07),
                (20, 34, 0.0009, 0.018, 0, 1.009), (21, 22, 0.0008, 0.014, 0.2565, 1), (22, 23, 0.0006, 0.0096, 0.1846, 1),
                (22, 35, 0, 0.0143, 0, 1.025), (23, 24, 0.0022, 0.035, 0.361, 1), (23, 36, 0.0005, 0.0272, 0, 1),
                (25, 26, 0.0032, 0.0323, 0.531, 1), (25, 37, 0.0006, 0.0232, 0, 1.025), (26, 27, 0.0014, 0.0147, 0.2396, 1),
                (26, 28, 0.0043, 0.0474, 0.7802, 1), (26, 29, 0.0057, 0.0625, 1.029, 1), (28, 29, 0.0014, 0.0151, 0.249, 1),
                (29, 38, 0.0008, 0.0156, 0, 1.025)]),
}
class CC(ctypes.Structure):
    _fields_ = [('re', D), ('im', D)]


class Par(ctypes.Structure):
    _fields_ = [('n', I32), ('ctrl', I32), ('w0', D), ('Imax', D * NM), ('S', D * NM), ('Rv', D), ('Xv', D),
                ('mp', D), ('mq', D), ('wc', D), ('P', D * NM), ('Q', D * NM), ('V', D * NM),
                ('eta', D), ('alpha', D), ('phi', D), ('cset', CC * NM), ('rset', D * NM),
                ('R', D), ('kc', D), ('wf', D), ('gam', D), ('n0', D), ('dw', D * NM), ('cpl', D)]


class Net(ctypes.Structure):
    _fields_ = [('nb', I32), ('nl', I32), ('gb', I32 * NM), ('a', I32 * NL), ('b', I32 * NL), ('R', D * NL),
                ('X', D * NL), ('tap', D * NL), ('Cb', D * NB), ('Rl', D * NB), ('Xl', D * NB), ('Scpl', CC * NB)]


class St(ctypes.Structure):
    _fields_ = [('v', CC * NB), ('l', CC * NL), ('il', CC * NB), ('i', CC * NM), ('E', CC * NM), ('vf', CC * NM),
                ('th', D * NM), ('pf', D * NM), ('qf', D * NM)]


def carr(xs):
    a = (CC * len(xs))()
    for k, x in enumerate(xs):
        a[k].re, a[k].im = x.real, x.imag
    return a


def put(slot, z):
    slot.re, slot.im = z.real, z.imag


# ----------------------------------------------------------------------------- linear algebra (float/complex)
def solve(A, B):
    return np.linalg.solve(np.array(A), np.array(B)).tolist()


def eye(n, one=1.0 + 0j):
    return [[one if i == j else one * 0 for j in range(n)] for i in range(n)]


def matvec(M, x):
    return [sum(a * b for a, b in zip(r, x)) for r in M]


def newton(f, x, tol=1e-12, it=60):
    for _ in range(it):
        F = f(x)
        if max(map(abs, F)) < tol:
            break
        cols = []
        for j in range(len(x)):
            y = list(x)
            y[j] += 1e-7
            cols.append([(a - b) / 1e-7 for a, b in zip(f(y), F)])
        dx = solve([list(r) for r in zip(*cols)], [[-a] for a in F])
        s = min(1.0, 0.3 / max(1e-9, max(abs(d[0]) for d in dx)))
        x = [a + s * d[0] for a, d in zip(x, dx)]
    return x, max(map(abs, f(x)))


# ----------------------------------------------------------------------------- physical network
class Grid:
    """Bus-level network: heterogeneous lossy branches, constant-impedance loads, charging, R/X floor 0.02."""

    def __init__(self, name, scale=1.0, rx=None, imax=None):
        c = CASES[name]
        self.name, self.nb = name, c['nbus']
        self.gb = [g - 1 for g in c['gen']]
        self.n = len(self.gb)
        S0 = abs(sum(complex(*l) for l in c['load'].values())) / 100      # total apparent load at scale 1
        self.S0 = S0
        tot = sum(c['gen'].values())
        # Nominal demand multiplier. Actual impedance load power varies with voltage.
        self.Imax = list(imax) if imax else [S0 * g / tot for g in c['gen'].values()]
        self.S = [x / 1.2 for x in self.Imax]
        rx = rx or [1.0] * len(c['branch'])
        self.br = [(a - 1, b - 1, max(r * m, x / 50), x, bc, t) for (a, b, r, x, bc, t), m in zip(c['branch'], rx)]
        self.Cb = [0.02 * S0 / 3 + c['shunt'].get(k + 1, 0) / 100 for k in range(self.nb)]
        for a, b, r, x, bc, t in self.br:
            self.Cb[a] += bc / 2 / t ** 2
            self.Cb[b] += bc / 2
        self.zl = [None] * self.nb
        self.sl = [0j] * self.nb
        for k, (p, q) in c['load'].items():
            s = scale * complex(p, q) / 100
            self.sl[k - 1] = s
            if s.imag < 0.02 * s.real:                   # leading loads: capacitor + slightly inductive R
                self.Cb[k - 1] += max(0.0, -s.imag)
                s = complex(s.real, 0.02 * s.real)
            self.zl[k - 1] = 1 / s.conjugate()

    def ybus(self, out=(), fault=None):
        Y = [[0j] * self.nb for _ in range(self.nb)]
        for k, (a, b, r, x, bc, t) in enumerate(self.br):
            if k in out:
                continue
            y = 1 / complex(r, x)
            Y[a][a] += y / t ** 2
            Y[b][b] += y
            Y[a][b] -= y / t
            Y[b][a] -= y / t
        for k in range(self.nb):
            Y[k][k] += 1j * self.Cb[k] + (1 / self.zl[k] if self.zl[k] else 0)
        if fault:
            Y[fault[0]][fault[0]] += fault[1]
        return Y

    def z(self, out=(), fault=None):
        """(inverter-to-inverter impedance matrix, inverter-to-all-bus impedance)"""
        B = [[complex(i == g) for g in self.gb] for i in range(self.nb)]
        if fault and fault[1] == math.inf:
            Y = self.ybus(out)
            Y[fault[0]] = eye(self.nb)[fault[0]]
            B[fault[0]] = [0j]*self.n
        else:
            Y = self.ybus(out, fault)
        X = solve(Y, B)
        return [X[g] for g in self.gb], X

    def connected(self, out):
        adj = [[] for _ in range(self.nb)]
        for k, b in enumerate(self.br):
            if k not in out:
                adj[b[0]].append(b[1])
                adj[b[1]].append(b[0])
        seen, st = {0}, [0]
        while st:
            for y in adj[st.pop()]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return len(seen) == self.nb


def dispatch_prop(Z, Imax):
    """All inverters at the same |i|/Imax and the same power factor, mean terminal voltage 1 pu."""
    n = len(Z)

    def cur(x):
        i = [x[0] * Imax[k] * cmath.exp(1j * ([0.0] + list(x[2:]))[k]) for k in range(n)]
        return i, matvec(Z, i)

    def f(x):
        i, v = cur(x)
        return [cmath.phase(v[k] * i[k].conjugate() * cmath.exp(-1j * x[1])) for k in range(n)] + [sum(map(abs, v)) / n - 1]
    x, res = newton(f, [0.5, 0.3] + [0.0] * (n - 1))
    return cur(x) + (res,)


def dispatch_pv(Z, P, V):
    n = len(P)
    Y = solve(Z, eye(n))

    def cur(x):
        v = [cmath.rect(V[k], ([0.0] + list(x))[k]) for k in range(n)]
        return matvec(Y, v), v

    def f(x):
        i, v = cur(x)
        return [(v[k] * i[k].conjugate()).real - P[k] for k in range(1, n)]
    x, res = newton(f, [0.0] * (n - 1))
    return cur(x) + (res,)


# ----------------------------------------------------------------------------- simulation driver
def simulate(g, i0, v0, stages, tune, plant='dae', h=None, theta0=None, e0=None, dw=None, cpl=0.0, scale_set=1.0, certified=None):
    """stages: [(t_end, tripped branches, fault or None, Grid or None)].  All set-points are LOCAL pre-fault values."""
    n, p, s = g.n, Par(), St()
    if plant not in ('dae','emt') or not (0 < n <= NM and g.nb <= NB and len(g.br) <= NL):
        raise ValueError("invalid plant or dimensions")
    if plant == 'emt' and any(st[3] is not None for st in stages):
        raise ValueError("EMT does not implement network replacement")
    if any(abs(z) > I * (1 + 1e-12) for z, I in zip(i0, g.Imax)):
        raise ValueError("infeasible initial currents")
    t = dict(TUNED[tune]) if isinstance(tune, str) else dict(tune)
    p.n, p.ctrl, p.w0, p.cpl = n, t['ctrl'], W0, cpl
    p.Rv, p.Xv = 0.04, 0.2
    p.mp, p.mq, p.wc = t['mp'], t.get('mq', 0), t.get('wc', 0)
    p.eta, p.alpha, p.phi = t['mp'] * W0, t.get('alpha', 0), t.get('phi', 0)
    p.R, p.kc, p.wf, p.gam, p.n0 = t.get('R', 0.2), t.get('kc', W0), t.get('wf', 300.0), t.get('gam', 0), t.get('n0', 0)
    rot = cmath.exp(1j * p.phi)
    for k in range(n):
        S = g.S[k]
        zv = (complex(p.Rv, p.Xv) if p.ctrl < 2 else p.R * rot) / S
        e = v0[k] + zv * i0[k]
        p.Imax[k], p.S[k], p.V[k], p.rset[k] = g.Imax[k], S, abs(e), abs(e)
        sp = v0[k] * i0[k].conjugate()
        p.P[k], p.Q[k] = scale_set * sp.real, scale_set * sp.imag
        put(p.cset[k], rot * i0[k] / e)
        if theta0:
            e = abs(e) * cmath.exp(1j * theta0[k])
        if e0:
            e = e0 * cmath.exp(1j * cmath.phase(e))
        if dw:
            p.dw[k] = dw[k]
        put(s.i[k], 0j if theta0 or e0 else i0[k])
        put(s.E[k], e)
        put(s.vf[k], 0j if theta0 or e0 else v0[k])
        s.th[k], s.pf[k], s.qf[k] = cmath.phase(e), sp.real, sp.imag
    if certified:
        for k in range(n):
            put(s.E[k], certified['initial'][k])
            put(p.cset[k], certified['cset'][k])
            p.rset[k] = abs(certified['initial'][k])
    ns = len(stages)
    te = (D * ns)(*[a[0] for a in stages])
    every = 4 if certified else 40
    if plant == 'dae':
        h = h or 5e-5
        Zs = []
        for stage, (_, out, fault, g2) in enumerate(stages):
            for row in (certified['Z'][stage] if certified else (g2 or g).z(out, fault)[0]):
                Zs.extend(row)
        args = (None, ns, te, carr(Zs), None, None, None)
    else:
        h = h or 1e-5
        every = int(round(2e-3 / h))
        N = Net()
        N.nb, N.nl = g.nb, len(g.br)
        X = g.z()[1]
        vb = matvec(X, i0)
        for k, b in enumerate(g.gb):
            N.gb[k] = b
        for k, (a, b, r, x, bc, tp) in enumerate(g.br):
            N.a[k], N.b[k], N.R[k], N.X[k], N.tap[k] = a, b, r, x, tp
            put(s.l[k], (vb[a] / tp - vb[b]) / complex(r, x))
        for k in range(g.nb):
            N.Cb[k] = g.Cb[k]
            put(s.v[k], vb[k])
            if g.zl[k]:
                z = g.zl[k] / (1 - cpl) if cpl < 1 else 1e9 * (1 + 1j)
                N.Rl[k], N.Xl[k] = z.real, z.imag
                put(s.il[k], vb[k] / z)
                put(N.Scpl[k], cpl * abs(vb[k]) ** 2 / g.zl[k].conjugate())
        on = (I32 * (ns * N.nl))(*[0 if k in a[1] else 1 for a in stages for k in range(N.nl)])
        args = (ctypes.byref(N), ns, te, None, on, (I32 * ns)(*[a[2][0] if a[2] else -1 for a in stages]),
                (D * ns)(*[a[2][1] if a[2] else 0.0 for a in stages]))
    nout = int(stages[-1][0] / h / every) + ns + 2
    w = 7 * n + 1
    out, peak = (D * (nout * w))(), (D * NM)()
    m = kernel().simulate(ctypes.byref(p), args[0], args[1], args[2], args[3], args[4], args[5], args[6], D(h),
                          ctypes.byref(s), nout, out, every, peak)
    if m == -2:
        raise ValueError("invalid stage duration or output capacity")
    rows = None if m < 0 else [out[a * w:(a + 1) * w] for a in range(m)]
    return rows, max(peak[:n]) if m >= 0 else None


def judge(rows, n, v0, tclear, peak, slip_matters=True):
    """Compare sampled internal frequency and all pairwise phase excursions."""
    if not rows or peak is None or not math.isfinite(peak) or not np.isfinite(rows).all():
        return dict(ok=False, resync=False, slip=False, ts=None, dang=None, peak=peak, diverged=True)
    A = np.asarray(rows)
    times, q = A[:, 0], A[:, 1:].reshape(len(rows), n, 7)
    df = np.ptp(q[:, :, 2], axis=1)/(2*math.pi)
    dv = np.max(np.abs(q[:, :, 1]-np.abs(v0)), axis=1)
    ang = np.unwrap(q[:, :, 3], axis=0)
    dang = float(np.ptp(ang-ang[0], axis=1).max())
    resync = (df[times > times[-1]-1].max() < .02 and dv[times > times[-1]-.5].max() < .1)
    bad = np.flatnonzero((times > tclear + 1e-10) & ((df > .1) | (dv > .1)))
    ts = float(times[min(bad[-1]+1, len(rows)-1)]-tclear) if len(bad) else 0.
    slip = dang > math.pi
    return dict(ok=bool(resync and not (slip and slip_matters) and peak <= 1+1e-9), resync=bool(resync),
                slip=slip, ts=ts, dang=dang, peak=peak, diverged=False, dv=float(dv[-1]), dfmax=float(df.max()))


def scenarios(seed, N, names, het=0.5, tcs=(0.15, 0.3, 0.5, 1.0, 2.0), loads=(0.6, 0.7, 0.8, 0.9, 0.95), rxspan=4.0):
    """Random fault + N-1/N-2 trip + per-branch R/X multiplier in [1/rxspan, rxspan] + dispatch."""
    rnd, out = random.Random(seed), []
    while len(out) < N:
        nm = rnd.choice(names)
        nbr = len(CASES[nm]['branch'])
        rx = [math.exp(rnd.uniform(-1, 1) * math.log(rxspan)) for _ in range(nbr)]
        hetero = rnd.random() < het
        s = rnd.choice(loads)
        g = Grid(nm, s, rx)
        trip = tuple(sorted(rnd.sample(range(nbr), 1 if nm == 'tri3' else rnd.choice((1, 1, 2)))))
        if not g.connected(trip):
            continue
        if hetero:      # unequal set-points: some units near rating, some idle or charging
            f = rnd.uniform(0.5, 0.75)
            I = [x * math.exp(rnd.uniform(-0.4, 0.4)) for x in g.Imax]
            I = [x * s / f * g.S0 / sum(I) for x in I]
            g = Grid(nm, s, rx, I)
            PL = 1.02 * sum(x.real for x in g.sl)
            u = [rnd.uniform(-0.3, 0.95) for _ in I]
            for _ in range(60):
                e = PL - sum(a * b for a, b in zip(u, g.S))
                u = [min(0.95, max(-0.3, a + 0.5 * e / sum(g.S))) for a in u]
            i, v, res = dispatch_pv(g.z()[0], [a * b for a, b in zip(u, g.S)], [1.02] * g.n)
        else:
            i, v, res = dispatch_prop(g.z()[0], g.Imax)
        if res > 1e-8 or max(abs(a) / b for a, b in zip(i, g.Imax)) > 0.99:
            continue
        rf = rnd.choice((1e4, 1e4, 1e4, 20.0, 5.0)) * g.S0 / 3
        out.append(dict(name=nm, load=s, het=hetero, rx=rx, imax=g.Imax, trip=trip, fault=(rnd.randrange(g.nb), rf),
                        tc=rnd.choice(tcs), i=i, v=v))
    return out


def run_scenario(job):
    sc, tune, plant, post = job
    g = Grid(sc['name'], sc['load'], sc['rx'], sc['imax'])
    t0 = 0.1 + sc['tc']
    rows, peak = simulate(g, sc['i'], sc['v'], [(0.1, (), None, None), (t0, (), sc['fault'], None),
                                              (t0 + post, sc['trip'], None, None)], tune, plant)
    return judge(rows, g.n, sc['v'], t0, peak)
