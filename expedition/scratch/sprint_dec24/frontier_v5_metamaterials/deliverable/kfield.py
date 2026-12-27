"""Linear elastic-brittle fracture toughness of 2D lattices by the boundary-layer (K-field) method.

A square patch of lattice, half-width R, holds a sharp crack ending at the patch centre. The mode I
displacement field of the homogenised isotropic medium is imposed on the outer nodes. Struts are
Euler-Bernoulli beams (one cubic element per strut, exact for linear statics). The strut with the largest
tensile fibre stress is removed, the patch is re-solved (regularised low-rank update), and so on, giving the
applied K needed for every break. Two loads are reported: K_heavy, when the first weight-1
strut breaks, and K_two, the largest load needed through a weight-1 break with midpoint beyond the specified distance. Units: E_s = 1, sigma_f = 1.
"""
import math
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spl

S3 = math.sqrt(3.0)
STEPS = ((1, 0), (0, 1), (-1, 1))


def weight_rule(kind, m, w):
    """thickness weight of the strut leaving lattice point (i,j) along family f; 0 = absent"""
    if kind == 'tri':
        return lambda f, i, j: 1.0
    if kind == 'line':                       # every m-th line of each family thick, the rest w
        return lambda f, i, j: 1.0 if (j, i, i + j)[f] % m == 0 else w
    if kind == 'kagome':                     # w = 0 gives plain kagome
        o = (0, 0, 1)
        return lambda f, i, j: 1.0 if ((j, i, i + j)[f] - o[f]) % 2 == 0 else w
    if kind == 'hex':
        def rule(f, i, j):
            d = STEPS[f]
            return 0.0 if (i - j) % 3 == 0 or (i + d[0] - j - d[1]) % 3 == 0 else 1.0
        return rule
    raise ValueError(kind)


def patch(rule, h, R, centre):
    """all struts of the lattice of spacing h with both ends within R of the crack tip"""
    n = int(R / h * 1.3) + 4
    P, idx, E = [], {}, []
    for j in range(-n, n + 1):
        for i in range(-2 * n, 2 * n + 1):
            x, y = (i + 0.5 * j) * h - centre[0], j * h * S3 / 2 - centre[1]
            if abs(x) <= R and abs(y) <= R:
                idx[(i, j)] = len(P)
                P.append((x, y))
    for (i, j), a in idx.items():
        for f, d in enumerate(STEPS):
            b = idx.get((i + d[0], j + d[1]))
            w = rule(f, i, j)
            if b is not None and w > 0:
                E.append((a, b, w))
    P = np.array(P)
    E = np.array(E)
    used = np.unique(E[:, :2].astype(int))
    new = -np.ones(len(P), int)
    new[used] = np.arange(len(used))
    return P[used], new[E[:, 0].astype(int)], new[E[:, 1].astype(int)], E[:, 2]


def mode_one(x, y, E, nu):
    """plane-stress mode I displacement for unit K, plus the local rotation"""
    mu = E / (2 * (1 + nu))
    kap = (3 - nu) / (1 + nu)

    def disp(x, y):
        r, th = np.hypot(x, y), np.arctan2(y, x)
        c = np.sqrt(r / (2 * np.pi)) / (2 * mu)
        return (c * np.cos(th / 2) * (kap - 1 + 2 * np.sin(th / 2) ** 2),
                c * np.sin(th / 2) * (kap + 1 - 2 * np.cos(th / 2) ** 2))
    u, v = disp(x, y)
    # Half the in-plane curl of the displacement on the appropriate crack face.
    om = -(kap + 1) * np.sin(np.arctan2(y, x)/2) / (4*mu*np.sqrt(2*np.pi*np.hypot(x, y)))
    return np.stack([u, v, om], 1)


class Patch:
    def __init__(self, P, a, b, t, E, nu, rim):
        self.P, self.a, self.b, self.t = P, a, b, t
        d = P[b] - P[a]
        self.L = np.hypot(d[:, 0], d[:, 1])
        c, s, L = d[:, 0] / self.L, d[:, 1] / self.L, self.L
        z, o = np.zeros_like(c), np.ones_like(c)
        # rows: elongation, rotation of end a and end b relative to the chord
        self.B = np.stack([np.stack([-c, -s, z, c, s, z], 1),
                           np.stack([-s / L, c / L, o, s / L, -c / L, z], 1),
                           np.stack([-s / L, c / L, z, s / L, -c / L, o], 1)], 1)
        EI = t ** 3 / 12
        D = np.zeros((len(t), 3, 3))
        D[:, 0, 0] = t / L
        D[:, 1, 1] = D[:, 2, 2] = 4 * EI / L
        D[:, 1, 2] = D[:, 2, 1] = 2 * EI / L
        self.D = D
        self.dof = np.concatenate([3 * a[:, None] + np.arange(3), 3 * b[:, None] + np.arange(3)], 1)
        n = 3 * len(P)
        ke = np.einsum('eki,ekl,elj->eij', self.B, D, self.B)
        K = sp.csc_matrix((ke.ravel(), (np.repeat(self.dof, 6, 1).ravel(), np.tile(self.dof, (1, 6)).ravel())), (n, n))
        R = np.abs(P).max()
        self.outer = np.abs(P).max(1) > R - rim
        fix = np.repeat(self.outer, 3)
        deg = np.bincount(np.concatenate([a, b]), minlength=len(P))
        self.K, self.fix = K, fix
        self.free = np.where(~fix & np.repeat(deg > 0, 3))[0]
        self.pos = -np.ones(n, int)
        self.pos[self.free] = np.arange(len(self.free))
        self.lu = spl.splu(K[self.free][:, self.free].tocsc(), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0.0,
                           options=dict(SymmetricMode=True))
        self.Kfc = K[self.free][:, np.where(fix)[0]]
        self.E, self.nu = E, nu
        self.interior = ~(self.outer[a] | self.outer[b])
        self.u0 = self.field(0.0)

    def field(self, tip):
        """uncracked-increment solution with the K-field centred at (tip, 0)"""
        u = np.zeros(3 * len(self.P))
        Q = self.P[self.outer]
        u[self.fix] = mode_one(Q[:, 0] - tip, Q[:, 1], self.E, self.nu).ravel()
        u[self.free] = self.lu.solve(-(self.Kfc @ u[self.fix]))
        return u

    def stress(self, u):
        """peak tensile fibre stress of every strut"""
        q = np.einsum('eki,ei->ek', self.B, u[self.dof])
        f = np.einsum('ekl,el->ek', self.D, q)
        return f[:, 0] / self.t + 6 * np.maximum(np.abs(f[:, 1]), np.abs(f[:, 2])) / self.t ** 2

    def grow(self, steps, reach, heavy):
        """break struts one by one, moving the K-field with the crack tip; returns [(K, strut, tip x)].
        The tip sits midway between the last broken and the first intact heavy strut on the crack plane.
        Stops once a heavy strut whose midpoint lies beyond `reach` has broken."""
        mid = 0.5 * (self.P[self.a, 0] + self.P[self.b, 0])
        ya, yb = self.P[self.a, 1], self.P[self.b, 1]
        on = np.where((ya * yb < 0) & heavy)[0]
        xs = self.P[self.a[on], 0] + (self.P[self.b[on], 0] - self.P[self.a[on], 0]) * ya[on] / (ya[on] - yb[on])
        on, xs = on[np.argsort(xs)], np.sort(xs)
        tip = 0.0
        gone, u, out = [], self.u0, []
        nf = len(self.free)
        BB, KB = np.zeros((nf, 0)), np.zeros((nf, 0))
        Dinv = np.zeros((0, 0))
        for _ in range(steps):
            s = np.where(self.interior, self.stress(u), -1.0)
            s[gone] = -1.0
            e = int(np.argmax(s))
            if not np.isfinite(s[e]) or s[e] <= 0:
                raise RuntimeError("no tensile interior member")
            out.append((1.0 / s[e], e, tip))
            gone.append(e)
            lost = np.isin(on, gone)
            if lost.any():
                k = np.where(lost)[0].max()
                if k + 1 < len(on):
                    tip = max(tip, 0.5 * (xs[k] + xs[k + 1]))
            if heavy[e] and mid[e] > reach:
                break
            b = np.zeros((nf, 3))
            for r in range(6):
                b[self.pos[self.dof[e, r]]] += self.B[e, :, r]
            BB, KB = np.hstack([BB, b]), np.hstack([KB, self.lu.solve(b)])
            Dinv = np.pad(Dinv, (0, 3))
            Dinv[-3:, -3:] = np.linalg.inv(self.D[e]) / (1 - 1e-9)   # 1e-9 keeps fully detached nodes solvable
            u0 = self.field(tip) if tip > 0 else self.u0
            u = u0.copy()
            u[self.free] += KB @ np.linalg.solve(Dinv - BB.T @ KB, BB.T @ u0[self.free])
        return out


def toughness(rule, h, thick, E, nu, R, centre, reach, steps=120, jitter=0.0, missing=0.0, seed=0, rim_width=1.01):
    """R-curve of a lattice of spacing h whose weight-1 struts have the given thickness.
    jitter: uniform relative thickness scatter; missing: fraction of struts deleted at random."""
    P, a, b, w = patch(rule, h, R, centre)
    ya, yb = P[a, 1], P[b, 1]
    cross = ya * yb < 0
    xc = P[a, 0] + (P[b, 0] - P[a, 0]) * np.where(cross, ya / np.where(cross, ya - yb, 1.0), 0.0)
    keep = ~(cross & (xc < 0))
    rng = np.random.default_rng(seed)
    t = w * thick * (1 + jitter * rng.uniform(-1, 1, len(w)))
    if missing:
        inner = np.maximum(np.abs(P[a]).max(1), np.abs(P[b]).max(1)) < R - 2.1 * h
        keep &= ~((rng.random(len(w)) < missing) & inner)
    M = Patch(P, a[keep], b[keep], t[keep], E, nu, rim_width * h)
    heavy = w[keep] == 1.0
    r = M.grow(steps, reach, heavy)
    K = np.array([x[0] for x in r])
    first = next((i for i, (_, e, _) in enumerate(r) if heavy[e]), None)
    if first is None:
        raise RuntimeError("no heavy break within step limit")
    end = r[-1][1]
    mid = (P[M.a[end]] + P[M.b[end]])/2
    reached = bool(heavy[end] and mid[0] > reach)
    on_plane = bool(P[M.a[end], 1] * P[M.b[end], 1] < 0)
    return dict(K_first=float(K[0]), K_heavy=float(K[:first + 1].max()), K_two=float(K.max()), breaks=len(r),
                complete=reached, nodes=len(P), before_heavy=first, end_on_plane=on_plane)
