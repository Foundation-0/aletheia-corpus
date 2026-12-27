"""Periodic cells: true (union-area) density, homogenised stiffness of rigid-jointed frames, Bloch buckling.
Units: E_s = 1, lattice spacing 1, plane stress, unit depth."""
import itertools
import math
import numpy as np
import scipy.linalg as sl
from kfield import weight_rule, STEPS, S3


def cell(rule, m):
    """m x m cell of the triangular point set: nodes, cell vectors, struts (a, b, (c1, c2), weight)"""
    raw = []
    for j in range(m):
        for i in range(m):
            for f, d in enumerate(STEPS):
                w = rule(f, i, j)
                if w > 0:
                    p, q = i + d[0], j + d[1]
                    raw.append(((i, j), (p % m, q % m), (p // m, q // m), w))
    names = sorted({x for r in raw for x in r[:2]}, key=lambda v: (v[1], v[0]))
    idx = {v: k for k, v in enumerate(names)}
    P = np.array([(i + 0.5 * j, j * S3 / 2) for i, j in names])
    A = np.array([[m, 0.0], [0.5 * m, m * S3 / 2]])
    return P, A, [(idx[a], idx[b], c, w) for a, b, c, w in raw]


def nominal(A, S):
    """centre-line density per unit thickness (all struts here have length 1)"""
    return sum(s[3] for s in S) / abs(np.linalg.det(A))


def clip(poly, n, c):
    """keep the part of a convex polygon with n.x <= c"""
    out = []
    for k, p in enumerate(poly):
        q = poly[(k + 1) % len(poly)]
        fp, fq = n[0] * p[0] + n[1] * p[1] - c, n[0] * q[0] + n[1] * q[1] - c
        if fp <= 0:
            out.append(p)
        if fp * fq < 0:
            s = fp / (fp - fq)
            out.append((p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1])))
    return out


def shoelace(p):
    return 0.5 * abs(sum(p[k][0] * p[(k + 1) % len(p)][1] - p[(k + 1) % len(p)][0] * p[k][1] for k in range(len(p)))) if len(p) > 2 else 0.0


def true_density(P, A, S, T):
    """area of the union of the strut rectangles (inclusion-exclusion of the rectangles at each node)"""
    area = nominal(A, S) * T * abs(np.linalg.det(A))
    for n in range(len(P)):
        half = []
        for a, b, c, w in S:
            r = P[b] + c[0] * A[0] + c[1] * A[1] - P[a]
            if a == n:
                half.append((r[0], r[1], w * T))
            if b == n:
                half.append((-r[0], -r[1], w * T))
        for k in range(2, len(half) + 1):
            for sub in itertools.combinations(half, k):
                poly = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
                for x, y, t in sub:
                    for nn, cc in (((-y, x), t / 2), ((y, -x), t / 2), ((-x, -y), 0.0)):
                        poly = clip(poly, nn, cc)
                        if len(poly) < 3:
                            break
                    if len(poly) < 3:
                        break
                area += (-1) ** (k + 1) * shoelace(poly)
    return area / abs(np.linalg.det(A))


def thickness_for(P, A, S, rho):
    """thickness of a weight-1 strut that gives union-area density rho"""
    lo, hi = 0.0, 2 * rho / nominal(A, S)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if true_density(P, A, S, mid) < rho else (lo, mid)
    return 0.5 * (lo + hi)


def hs_young(rho):
    """Hashin-Shtrikman upper bound on E/E_s, isotropic 2D solid with voids, plane stress"""
    return rho / (3 - 2 * rho)


class Frame:
    def __init__(s, P, A, S, ne=1):
        s.A, s.area = A, abs(np.linalg.det(A))
        X, el = [tuple(p) for p in P], []
        for a, b, c, t in S:
            pa, pb = np.array(P[a]), P[b] + c[0] * A[0] + c[1] * A[1]
            prev = (a, (0, 0))
            for k in range(1, ne + 1):
                if k < ne:
                    X.append(tuple(pa + (pb - pa) * k / ne))
                    cur = (len(X) - 1, (0, 0))
                else:
                    cur = (b, c)
                el.append((prev[0], cur[0], np.array(cur[1]) - np.array(prev[1]), t, (pb - pa) / ne))
                prev = cur
        s.n = len(X)
        s.t = np.array([e[3] for e in el])
        d = np.array([e[4] for e in el])
        s.L = L = np.hypot(d[:, 0], d[:, 1])
        s.c, s.s = d[:, 0] / L, d[:, 1] / L
        s.R = np.array([e[2] for e in el])
        a, b = np.array([e[0] for e in el]), np.array([e[1] for e in el])
        s.I = np.concatenate([3 * a[:, None] + np.arange(3), 3 * b[:, None] + np.arange(3)], 1)
        m = len(el)
        T = np.zeros((m, 6, 6))
        for o in (0, 3):
            T[:, o, o] = T[:, o + 1, o + 1] = s.c
            T[:, o, o + 1], T[:, o + 1, o], T[:, o + 2, o + 2] = s.s, -s.s, 1
        EI = s.t ** 3 / 12
        k, g, u = np.zeros((m, 6, 6)), np.zeros((m, 6, 6)), np.ones(m)
        k[:, 0, 0] = k[:, 3, 3] = s.t / L
        k[:, 0, 3] = k[:, 3, 0] = -s.t / L
        for i, j, v, gv in ((1, 1, 12 / L ** 3, 1.2 / L), (1, 2, 6 / L ** 2, .1 * u), (1, 4, -12 / L ** 3, -1.2 / L),
                            (1, 5, 6 / L ** 2, .1 * u), (2, 2, 4 / L, 2 * L / 15), (2, 4, -6 / L ** 2, -.1 * u),
                            (2, 5, 2 / L, -L / 30), (4, 4, 12 / L ** 3, 1.2 / L), (4, 5, -6 / L ** 2, -.1 * u),
                            (5, 5, 4 / L, 2 * L / 15)):
            k[:, i, j] = k[:, j, i] = EI * v
            g[:, i, j] = g[:, j, i] = gv
        s.ke, s.kg = np.einsum('eji,ejk,ekl->eil', T, k, T), np.einsum('eji,ejk,ekl->eil', T, g, T)

    def assemble(s, k, q=None):
        ph = np.exp(1j * (s.R @ s.A @ q)) if q is not None else np.ones(len(s.t))
        K = np.zeros((3 * s.n, 3 * s.n), ph.dtype)
        D = np.ones((len(s.t), 6), ph.dtype)
        D[:, 3:] = ph[:, None]
        np.add.at(K, (s.I[:, :, None], s.I[:, None, :]), np.conj(D)[:, :, None] * k * D[:, None, :])
        return K

    def homogenise(s):
        """Voigt stiffness (engineering shear) and strut axial forces under the three unit strains"""
        K, full = s.assemble(s.ke), []
        for eps in ([[1, 0], [0, 0]], [[0, 0], [0, 1]], [[0, .5], [.5, 0]]):
            du = np.zeros((len(s.t), 6))
            du[:, 3:5] = np.stack([s.c * s.L, s.s * s.L], 1) @ np.array(eps, float)
            f = np.zeros(3 * s.n)
            np.add.at(f, s.I, np.einsum('eij,ej->ei', s.ke, du))
            u = np.zeros(3 * s.n)
            u[2:] = np.linalg.solve(K[2:, 2:], -f[2:])
            full.append(du + u[s.I])
        C = np.array([[np.einsum('ei,eij,ej', x, s.ke, y) for y in full] for x in full]) / s.area
        N = np.array([s.t / s.L * ((x[:, 3] - x[:, 0]) * s.c + (x[:, 4] - x[:, 1]) * s.s) for x in full])
        return C, N

    def buckling_strain(s, axis, nk=6, witness=False):
        """sampled static bifurcation strain, including the translation-free Gamma problem"""
        C, N = s.homogenise()
        sig = np.zeros(3)
        sig[axis] = -1.0
        e = np.linalg.solve(C, sig)
        kg = s.kg * (e @ N)[:, None, None]
        B, best = 2 * np.pi * np.linalg.inv(s.A).T, np.inf
        # At Gamma remove the two rigid translations without fixing rotations.
        gamma = sl.eigh(-s.assemble(kg)[2:, 2:], s.assemble(s.ke)[2:, 2:], eigvals_only=True)[-1]
        location = (axis, 0., 0.)
        if gamma > 0:
            best = 1 / gamma
        for i in range(nk + 1):
            for j in range(-nk + 1, nk + 1):
                x, y = i / (2 * nk), j / (2 * nk)
                if i == 0 and j <= 0:
                    if j < 0:
                        continue
                    x, y = 0.004, 0.0023
                q = x * B[0] + y * B[1]
                geom, elastic = s.assemble(kg, q), s.assemble(s.ke, q)
                if any(np.max(np.abs(M - M.conj().T)) > 1e-11 for M in (geom, elastic)):
                    raise RuntimeError("Bloch matrix is not Hermitian")
                mu = sl.eigh(-geom, elastic, eigvals_only=True,
                             subset_by_index=[3 * s.n - 1, 3 * s.n - 1])[0]
                if mu > 0 and 1/mu < best:
                    best, location = 1/mu, (axis, x, y)
        if witness:
            return best * abs(e[axis]), location
        return best * abs(e[axis])


def moduli(C):
    S = np.linalg.inv(C)
    E, nu = 1 / S[0, 0], -S[0, 1] / S[0, 0]
    return dict(Ex=E, Ey=1 / S[1, 1], nu=nu, G=C[2, 2], iso=C[2, 2] * 2 * (1 + nu) / E)


def damaged(rule, m, T, missing, jitter, seeds):
    """mean and worst E_x/E_x(intact) of an m x m cell with random missing struts and thickness scatter"""
    P, A, S = cell(rule, m)
    base = moduli(Frame(P, A, [(a, b, c, w * T) for a, b, c, w in S]).homogenise()[0])['Ex']
    out = []
    for sd in range(seeds):
        r = np.random.default_rng(1000 + sd)
        S2 = [(a, b, c, w * T * (1 + jitter * r.uniform(-1, 1)) * (1e-9 if r.random() < missing else 1.0)) for a, b, c, w in S]
        out.append(moduli(Frame(P, A, S2).homogenise()[0])['Ex'] / base)
    return float(np.mean(out)), float(np.min(out))
