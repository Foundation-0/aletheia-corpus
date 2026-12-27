"""Independent check of results.json. Imports nothing from the engine and re-derives every number it tests
from the explicit cell geometry (node coordinates, struts, thicknesses) stored in that file.

Different methods on purpose: density by floating-point scan-line union area; stiffness from a mixed system in which
the macroscopic strain is an unknown; toughness from a doubly periodic array of finite cracks under remote
stress (Westergaard/Koiter collinear-crack formula), plus the energy release rate from the compliance change.
"""
import os
from pathlib import Path
for var in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[var] = '1'
import json
import math
import sys
from fractions import Fraction as Fr
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spl


class Reject(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Reject(why)


# ---------- density: union of strut rectangles, integrated piecewise along scan lines ----------
def union_density(c):
    P, A = np.array(c['nodes']), np.array(c['cell'])
    quads, top = [], A[1][1]
    for a, b, i, j, t in c['struts']:
        p, q = P[a], P[b] + i * A[0] + j * A[1]
        n = np.array([-(q - p)[1], (q - p)[0]]) / np.hypot(*(q - p)) * t / 2
        for k in (-1, 0, 1):
            quads.append(np.array([p + n, q + n, q - n, p - n]) + k * A[1])
    quads = [q for q in quads if q[:, 1].max() > 0 and q[:, 1].min() < top]
    wide = A[0][0]
    p0, p1 = [], []
    for q in quads:
        for s in (-1, 0, 1):
            for k in range(4):
                p0.append(q[k] + [s * wide, 0])
                p1.append(q[(k + 1) % 4] + [s * wide, 0])
    p0, p1 = np.array(p0), np.array(p1)
    d, ys = p1 - p0, [0.0, top] + list(p0[:, 1])
    for k in range(len(p0)):
        den = d[k, 0] * d[:, 1] - d[k, 1] * d[:, 0]
        r = p0 - p0[k]
        with np.errstate(divide='ignore', invalid='ignore'):
            s = (r[:, 0] * d[:, 1] - r[:, 1] * d[:, 0]) / den
            u = (r[:, 0] * d[k, 1] - r[:, 1] * d[k, 0]) / den
        ok = (np.abs(den) > 1e-12) & (s >= 0) & (s <= 1) & (u >= 0) & (u <= 1)
        ys += list(p0[k, 1] + s[ok] * d[k, 1])
    ys = np.unique(np.clip(np.round(ys, 13), 0, top))
    area = 0.0
    for y0, y1 in zip(ys[:-1], ys[1:]):          # union length is linear in y between breakpoints
        if y1 - y0 < 1e-12:
            continue
        y, seg = 0.5 * (y0 + y1), []
        for q in quads:
            xs = [q[k][0] + (y - q[k][1]) * (q[(k + 1) % 4][0] - q[k][0]) / (q[(k + 1) % 4][1] - q[k][1])
                  for k in range(4) if (q[k][1] - y) * (q[(k + 1) % 4][1] - y) < 0]
            if len(xs) == 2:
                lo, w = min(xs) % wide, abs(xs[0] - xs[1])
                seg += [(lo, min(lo + w, wide))] + ([(0.0, lo + w - wide)] if lo + w > wide else [])
        end = tot = 0.0
        for lo, hi in sorted(seg):
            tot += max(0.0, hi - max(lo, end))
            end = max(end, hi)
        area += tot * (y1 - y0)
    return area / (wide * top)


# ---------- periodic rigid-jointed frame with the macroscopic strain as three extra unknowns ----------
class Periodic:
    def __init__(self, X, box, a, b, r, t):
        self.X, self.box, self.a, self.b, self.r, self.t = X, box, a, b, r, t
        self.n, self.V = len(X), box[0] * box[1]
        L = np.hypot(r[:, 0], r[:, 1])
        c, s, m = r[:, 0] / L, r[:, 1] / L, len(t)
        self.L = L
        G = np.zeros((m, 3, 9))                  # stretch, end rotations relative to the chord
        for q, sg in ((0, -1), (3, 1)):
            G[:, 0, q], G[:, 0, q + 1] = sg * c, sg * s
            for k in (1, 2):
                G[:, k, q], G[:, k, q + 1] = sg * s / L, -sg * c / L
        G[:, 1, 2] = G[:, 2, 5] = 1
        ex = np.stack([r[:, 0], 0 * L, r[:, 1] / 2], 1)
        ey = np.stack([0 * L, r[:, 1], r[:, 0] / 2], 1)
        G[:, 0, 6:] = c[:, None] * ex + s[:, None] * ey
        G[:, 1, 6:] = G[:, 2, 6:] = (s[:, None] * ex - c[:, None] * ey) / L[:, None]
        D = np.zeros((m, 3, 3))
        D[:, 0, 0] = t / L
        D[:, 1, 1] = D[:, 2, 2] = t ** 3 / (3 * L)
        D[:, 1, 2] = D[:, 2, 1] = t ** 3 / (6 * L)
        self.G, self.D = G, D
        self.I = np.concatenate([3 * a[:, None] + np.arange(3), 3 * b[:, None] + np.arange(3),
                                 np.tile(3 * self.n + np.arange(3), (m, 1))], 1)

    def solve(self, sigma, alive=None):
        """returns displacements, macroscopic strain, relative equilibrium residual under remote stress sigma"""
        f = np.ones(len(self.t)) if alive is None else np.where(alive, 1.0, 1e-10)
        ke = np.einsum('eki,ekl,elj,e->eij', self.G, self.D, self.G, f)
        N = 3 * self.n + 3
        K = sp.csc_matrix((ke.ravel(), (np.repeat(self.I, 9, 1).ravel(), np.tile(self.I, (1, 9)).ravel())), (N, N))
        rhs = np.zeros(N)
        rhs[-3:] = self.V * np.asarray(sigma, float)
        free = np.arange(2, N)                   # node 0 pinned against translation
        lu = spl.splu(K[free][:, free].tocsc(), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0.0,
                      options=dict(SymmetricMode=True))
        u = np.zeros(N)
        for _ in range(3):
            u[free] += lu.solve(rhs[free] - (K @ u)[free])
        return u, u[-3:], float(np.abs(K @ u - rhs).max() / np.abs(rhs).max())

    def fibre(self, u):
        q = np.einsum('ekl,el->ek', self.D, np.einsum('eki,ei->ek', self.G, u[self.I]))
        return q[:, 0] / self.t + 6 * np.abs(q[:, 1:]).max(1) / self.t ** 2


def tile(c, nx, ny):
    """rectangular periodic block, nx strut lengths by ny rows, cut from the stored cell"""
    P, A, m = np.array(c['nodes']), np.array(c['cell']), c['period']
    h = A[0][0] / m
    box = np.array([nx * h, ny * h * math.sqrt(3) / 2])
    need(nx % m == 0 and ny % (2 * m if m % 2 == 0 else m) == 0 and ny % 2 == 0, 'block does not fit the period')
    key = lambda p: (int(round(p[0] / h * 2)) % (2 * nx), int(round(p[1] / box[1] * ny)) % ny)
    idx, X, a, b, r, t = {}, [], [], [], [], []
    for j in range(ny // m):
        for i in range(nx // m):
            for p, q, ci, cj, th in c['struts']:
                o = i * A[0] + j * A[1]
                p0, p1 = P[p] + o, P[q] + o + ci * A[0] + cj * A[1]
                for z in (p0, p1):
                    if key(z) not in idx:
                        idx[key(z)] = len(X)
                        X.append(np.mod(z, box))
                a.append(idx[key(p0)])
                b.append(idx[key(p1)])
                r.append(p1 - p0)
                t.append(th)
    return Periodic(np.array(X), box, np.array(a), np.array(b), np.array(r), np.array(t))


def stiffness(c, nx=12, ny=12):
    F = tile(c, nx, ny)
    S = np.array([F.solve(np.eye(3)[k])[1] for k in range(3)])
    C = np.linalg.inv(S)
    E, nu = 1 / S[0, 0], -S[0, 1] / S[0, 0]
    return dict(E=E, Ey=1 / S[1, 1], nu=nu, G=1 / S[2, 2], K=0.5 * (C[0, 0] + C[0, 1]), coupling=np.abs(S[:2, 2]).max() / S[0, 0], sym=np.abs(S - S.T).max() / S[0, 0],
                iso=2 * (1 + nu) / S[2, 2] / E)


def hs_check(m, rho):
    """Hashin-Shtrikman upper bounds for a 2D solid with voids, solid E=1, nu=1/3 (E bound is nu-free)"""
    ks, gs = 1 / (2 * (1 - 1 / 3)), 1 / (2 * (1 + 1 / 3))
    kb = rho * ks * gs / (gs + (1 - rho) * ks)
    gb = rho * gs * ks / (ks + (1 - rho) * (ks + 2 * gs))
    need(max(m['E'], m['Ey']) <= rho / (3 - 2 * rho) * (1 + 1e-9), 'Young modulus above Hashin-Shtrikman')
    need(m['K'] <= kb * (1 + 1e-9) and m['G'] <= gb * (1 + 1e-9), 'bulk or shear modulus above Hashin-Shtrikman')


# ---------- toughness from a periodic array of finite cracks ----------
def cracked(c, nx, ny, cells, tip=0, reach=2.0, grow=True):
    """crack `cells` strut lengths long in an nx by ny block; returns K at the first heavy break, K over two
    cells of growth, the equilibrium residual and the block. For kagome types tip 0 puts both crack ends inside a
    triangle (narrow gap between load-bearing struts), tip 1 inside a hexagon (wide gap)."""
    F = tile(c, nx, ny)
    h = F.box[0] / nx
    mid_row = (ny // 4) * 2
    yc = mid_row * h * math.sqrt(3) / 2 + h * math.sqrt(3) / 6
    y0 = F.X[F.a, 1] - yc
    y0 -= F.box[1] * np.round(y0 / F.box[1])
    y1 = y0 + F.r[:, 1]
    on = y0 * y1 < 0
    frac = np.where(on, y0 / np.where(on, y0 - y1, 1.0), 0.5)
    x = np.mod(F.X[F.a, 0] + frac * F.r[:, 0], F.box[0])
    heavy = F.t > 0.999 * F.t.max()
    xs = np.sort(x[on & heavy])
    gaps = 0.5 * (xs[1:] + xs[:-1])
    wide = np.abs(np.diff(xs) - (2 / 3 if tip == 0 else 4 / 3) * h) < 1e-6 * h
    left = gaps[wide][np.argmin(np.abs(gaps[wide] - (F.box[0] - cells * h) / 2))]
    right = gaps[wide][np.argmin(np.abs(gaps[wide] - left - cells * h))]
    alive = ~(on & (x > left) & (x < right))
    out, res, tips = [], 0.0, [left, right]
    W = F.box[0]
    for _ in range(150):
        u, _, rr = F.solve([1, 1, 0], alive)       # equal biaxial load: same K_I, zero T-stress
        res = max(res, rr)
        s = np.where(alive, F.fibre(u), -1.0)
        e = int(np.argmax(s))
        a = 0.5 * (tips[1] - tips[0])
        out.append((math.sqrt(W * math.tan(math.pi * a / W)) / s[e], bool(heavy[e])))
        alive[e] = False
        xm = np.mod(F.X[F.a[e], 0] + 0.5 * F.r[e, 0], W)
        if heavy[e] and (not grow or xm < left - reach * h or xm > right + reach * h):
            break
        if on[e] and heavy[e]:
            k = int(np.searchsorted(xs, x[e]))
            if x[e] >= tips[1] and k + 1 < len(xs):
                tips[1] = gaps[k]
            if x[e] <= tips[0] and k > 0:
                tips[0] = gaps[k - 1]
    K = np.array([o[0] for o in out])
    first = [o[1] for o in out].index(True)
    return dict(K_heavy=K[:first + 1].max(), K_two=K.max(), residual=res, a=(right - left) / 2, W=W)


def release_rate(c, nx, ny, cells):
    """G from the compliance change between two crack lengths, and K^2/E at the mean length"""
    E = stiffness(c)['E']
    F = tile(c, nx, ny)
    h, m = F.box[0] / nx, c['period']
    yc = (ny // 4) * 2 * h * math.sqrt(3) / 2 + h * math.sqrt(3) / 6
    y0 = F.X[F.a, 1] - yc
    y0 -= F.box[1] * np.round(y0 / F.box[1])
    y1 = y0 + F.r[:, 1]
    on = y0 * y1 < 0
    x = np.mod(F.X[F.a, 0] + np.where(on, y0 / np.where(on, y0 - y1, 1.0), 0.0) * F.r[:, 0], F.box[0])
    U, W = [], F.box[0]
    for n in (cells, cells + 2 * m):
        _, eps, _ = F.solve([0, 1, 0], ~(on & (np.abs(x - W / 2) < n * h / 2)))
        U.append(0.5 * F.V * eps[1])             # stored energy at unit remote stress
    G = (U[1] - U[0]) / (2 * m * h)              # two tips, each advancing m cells
    a = (cells + m) * h / 2
    return G / (W * math.tan(math.pi * a / W) / E)


# ---------- exact algebra ----------
DIR = ((1, 0), (0, 1), (-1, 1))


def rank(M):
    M, r = [[Fr(v) for v in row] for row in M], 0
    for c in range(len(M[0])):
        p = next((k for k in range(r, len(M)) if M[k][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for k in range(r + 1, len(M)):
            if M[k][c] != 0:
                q = M[k][c] / M[r][c]
                M[k] = [u - q * v for u, v in zip(M[k], M[r])]
        r += 1
    return r


def exact_cell(kind, m, w):
    """integer lattice coordinates; rank and equilibrium are invariant under the affine map to the plane"""
    off = (0, 0, 1) if kind == 'braced' else (0, 0, 0)
    S = []
    for j in range(m):
        for i in range(m):
            for f, d in enumerate(DIR):
                g = Fr(1) if ((j, i, i + j)[f] - off[f]) % m == 0 else Fr(w)
                if g:
                    S.append(((i, j), ((i + d[0]) % m, (j + d[1]) % m), f, g))
    return S


def exact_algebra(kind, m, w):
    S = exact_cell(kind, m, w)
    J = {v: k for k, v in enumerate(sorted({x for s in S for x in s[:2]}))}
    B = []
    for a, b, f, _ in S:
        row = [0] * (2 * len(J))
        for k in (0, 1):
            row[2 * J[a] + k] -= DIR[f][k]
            row[2 * J[b] + k] += DIR[f][k]
        B.append(row)
    r = rank(B)
    # affine state: every strut of family f carries stress s_f; nodal force must vanish for each family
    for f in range(3):
        F = [Fr(0)] * (2 * len(J))
        for a, b, g, t in S:
            if g == f:
                for k in (0, 1):
                    F[2 * J[a] + k] += t * DIR[f][k]
                    F[2 * J[b] + k] -= t * DIR[f][k]
        need(not any(F), 'affine state out of balance')
    share = [sum(s[3] for s in S if s[2] == f) for f in range(3)]
    tot = sum(share)
    c2 = (Fr(1), Fr(1, 4), Fr(1, 4))             # cos^2 of the three strut directions
    C11 = sum(s * c * c for s, c in zip(share, c2)) / tot
    C22 = sum(s * (1 - c) ** 2 for s, c in zip(share, c2)) / tot
    C12 = sum(s * c * (1 - c) for s, c in zip(share, c2)) / tot
    return dict(nodes=len(J), bars=len(S), rank=r, selfstress=len(S) - r, zero=2 * len(J) - r,
                E=C11 - C12 ** 2 / C22, nu=C12 / C22, C11=C11, C22=C22, C12=C12)


def check_balance(c, u=None):
    F = tile(c, 12, 12)
    s = np.array([0.0, 1.0, 0.0])
    sol = F.solve(s)[0]
    sol = sol if u is None else u(sol)
    f = np.zeros(len(sol))
    np.add.at(f, F.I, np.einsum('eki,ekl,elj,ej->ei', F.G, F.D, F.G, sol[F.I]))
    f[-3:] -= F.V * s
    need(np.abs(f).max() < 1e-10 * F.V, 'forces do not balance')


def check_density(c, claim):
    need(abs(union_density(c) - claim) < 1e-6 * claim, 'relative density does not match the claim')


def check_matched(cs):
    d = [union_density(c) for c in cs]
    need(max(d) - min(d) < 1e-6 * max(d), 'lattices are not at the same relative density')


def check_toughness(claim, mine, tol):
    need(abs(claim / mine - 1) < tol, f'toughness claim {claim:.4f} against {mine:.4f}')


def rejected(name, fn):
    try:
        fn()
    except Reject as e:
        return f'rejected  {name}: {e}'
    raise Reject(f'negative control accepted: {name}')


TODO = [('braced 0.1', 0), ('braced 0.2', 0), ('kagome', 0), ('triangular', 0), ('braced 0.1', 1), ('braced 0.2', 1), ('kagome', 1)]


def verify(data, part, parts):
    cells = {c['key']: c for c in data['cells']}
    main = [c for c in data['cells'] if abs(c['rho'] - 0.1) < 1e-12]
    lines = []
    if part == parts:
        return controls(data)
    if part == 0:
        for kind, m, w, want in (('plain', 1, 1, (3, 2)), ('braced', 2, 0, (3, 3)), ('braced', 2, Fr(1, 10), (6, 2)),
                                 ('braced', 2, Fr(1, 5), (6, 2)), ('plain', 3, Fr(1, 10), (11, 2))):
            q = exact_algebra(kind, m, w)
            need((q['selfstress'], q['zero']) == want, 'Maxwell-Calladine count')
            need(q['E'] == Fr(1, 3) and q['nu'] == Fr(1, 3) and q['C11'] == q['C22'] == Fr(3, 8), 'exact stiffness')
            lines.append(f"exact {kind} m={m} w={w}: nodes {q['nodes']} bars {q['bars']} self-stress {q['selfstress']} "
                         f"zero modes {q['zero']} E/(E_s rho) = {q['E']} nu = {q['nu']}")
        need(len(cells) == len(data['cells']) == 16, 'duplicate or missing cell')
        for c in data['cells']:
            need(c['complete'] and c['small_complete'], 'incomplete patch')
            need(c['K_heavy'] == min(t[0] for t in c['K_tips']) and
                 c['K_two'] == min(t[1] for t in c['K_tips']), 'wrong tip minimum')
            check_density(c, c['rho'])
            m = stiffness(c)
            hs_check(m, c['rho'])
            need(m['coupling'] < 1e-9 and m['sym'] < 1e-9 and abs(m['iso'] - 1) < 1e-6 and abs(m['Ey'] / m['E'] - 1) < 1e-6, 'not isotropic')
            need(abs(m['E'] / c['E'] - 1) < 1e-7, 'stiffness claim')
            need(abs(m['nu'] - c['nu']) < 1e-8 and abs(m['E']*(3-2*c['rho'])/c['rho']-c['E_HS']) < 1e-8,
                 'Poisson ratio or bound ratio')
            check_balance(c)
        for row in data['specimens']:
            need(not row['failed'] and row['max_residual'] <= 1.01e-8, 'unconverged specimen')
        check_matched(main)
        lines.append(f"density, stiffness, isotropy, balance and Hashin-Shtrikman hold for {len(data['cells'])} cells")
        for name in ('triangular', 'braced 0.1', 'kagome'):
            g = [float(release_rate(cells[f'{name}@0.1'], 4 * k, 7 * k, k)) for k in (8, 16)]
            far = 2 * g[1] - g[0]                # error falls as 1/crack length; far = value by two-point extrapolation
            need(abs(far - 1) < 0.02, f'energy release rate of {name}: {g} -> {far}')
            lines.append(f"energy release rate / (K^2/E), {name}: {g[0]:.3f}, {g[1]:.3f} at 8, 16 cells -> {far:.3f} by two-point extrapolation")
    else:
        name, tip = TODO[part - 1]
        c, slow = cells[f'{name}@0.1'], name == 'kagome'
        n0, n1 = (16, 24) if slow else (8, 16)   # crack lengths in cells; block is 4 cracks wide, 6 high
        got = [cracked(c, 4 * n, 7 * n, n, tip, grow=False) for n in (n0, n1)]
        need(max(g['residual'] for g in got) < 1e-10, 'crack solution out of balance')
        k = [float(g['K_heavy'] / c['rho']) for g in got]
        far = (n1 * k[1] - n0 * k[0]) / (n1 - n0)
        k_claim, engine = c['K_heavy'] / c['rho'], c['K_tips'][tip][0] / c['rho']
        text = f"{name:11s} {('triangle tip', 'hexagon tip ')[tip]} K_heavy {k[0]:.3f}, {k[1]:.3f} at {n0}, {n1} cells -> {far:.3f} by two-point extrapolation, engine {engine:.3f}"
        if tip == 0:                             # the weakest tip position, which is the one claimed
            check_toughness(k_claim, far, 0.08 if slow else 0.04)
            lines.append(text + ', within comparison tolerance')
        else:
            need(far > k_claim, 'the other tip position is weaker than the claim')
            lines.append(text + ', above minimum only')
    return lines


def controls(data):
    """each check is first shown to accept the honest input, then given a crafted violation"""
    cells = {c['key']: c for c in data['cells']}
    tri, kag, bk = cells['triangular@0.1'], cells['kagome@0.1'], cells['braced 0.1@0.1']
    heavier = dict(bk, struts=[s[:4] + [s[4] * 1.03] for s in bk['struts']])
    m = stiffness(bk)
    F = tile(tri, 48, 84)
    W, a = F.box[0], F.box[0] / 8
    k_intact = math.sqrt(W * math.tan(math.pi * a / W)) / F.fibre(F.solve([1, 1, 0])[0]).max()
    k8, k16 = (cracked(tri, 4 * n, 7 * n, n, grow=False)['K_heavy'] for n in (8, 16))
    k_true = 2 * k16 - k8                        # triangular toughness, long-crack value

    def nudge(u):
        v = u.copy()
        v[3 * 17] += 1e-6 * np.abs(u).max()
        return v

    def bent_line():
        S = exact_cell('braced', 2, Fr(1, 10))
        J = sorted({x for s in S for x in s[:2]})
        S[0] = S[0][:3] + (S[0][3] * 2,)
        for n in J:
            for k in (0, 1):
                f = sum(t * DIR[g][k] * ((a == n) - (b == n)) for a, b, g, t in S if g == S[0][2])
                need(f == 0, 'thickness changes along a line, so the affine state is not balanced')

    def count():
        q = exact_algebra('braced', 2, 0)
        need(q['zero'] == 2, f"kagome claimed free of mechanisms, but it has {q['zero']} zero modes, not 2")

    check_density(bk, bk['rho'])
    hs_check(m, bk['rho'])
    check_balance(bk)
    check_matched([tri, kag, bk])
    check_toughness(tri['K_heavy'], k_true, 0.04)
    tests = [
        ('stiffness 10% above the bound', lambda: hs_check(dict(m, E=1.1 * bk['rho'] / (3 - 2 * bk['rho'])), bk['rho'])),
        ('stiffness of a rho=0.10 cell quoted at rho=0.09', lambda: hs_check(m, 0.09)),
        ('one displacement nudged by 1e-6', lambda: check_balance(bk, nudge)),
        ('3% extra strut mass hidden', lambda: check_density(heavier, bk['rho'])),
        ('centre-line density passed off as true density', lambda: check_density(bk, bk['rho_centreline'])),
        ('lattices compared at different density', lambda: check_matched([tri, heavier])),
        ('uncracked strength reported as toughness', lambda: check_toughness(k_intact, k_true, 0.04)),
        ('braced toughness reported for the triangular cell', lambda: check_toughness(bk['K_heavy'], k_true, 0.04)),
        ('toughness inflated by 10%', lambda: check_toughness(1.1 * tri['K_heavy'], k_true, 0.04)),
        ('strut thickness changed along one line', bent_line),
        ('kagome claimed to have no mechanism', count),
    ]
    lines = [rejected(n, f) for n, f in tests]
    return lines + [f'negative controls rejected: {len(lines)}/{len(tests)}, after each check accepted the honest input']


def main(path):
    import multiprocessing as mp
    with open(path) as f:
        data = json.load(f)
    with mp.get_context('spawn').Pool(3) as pool:
        for lines in pool.starmap(verify, [(data, k, 1 + len(TODO)) for k in range(2 + len(TODO))], chunksize=1):
            for x in lines:
                print('  ' + x)
    print('INDEPENDENT VERIFICATION PASSED')


if __name__ == '__main__':
    try:
        main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("results.json"))
    except Reject as e:
        print(f'INDEPENDENT VERIFICATION FAILED: {e}')
        sys.exit(1)
